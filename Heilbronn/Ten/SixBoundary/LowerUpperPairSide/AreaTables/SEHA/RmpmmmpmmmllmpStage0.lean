module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmmpmmmLLmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(182493/500000)), ((21139/200000),(69629/200000)), ((639127/1000000),(881577/1000000)), ((76419/100000),(907/1000)), ((1717/12500),(25139/62500)), ((76419/100000),(1)), ((21133/200000),(10807/20000)), ((61341/500000),(774649/1000000)), ((160409/250000),(86617/100000)), ((219779/500000),(667279/1000000)), ((223199/1000000),(74189/125000)), ((19877/50000),(799503/1000000)), ((789353/1000000),(1)), ((119863/1000000),(232591/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,6) false, Bracket.fact (0,2,6) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,6,7) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,7,9) false, Bracket.fact (5,6,7) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (6,7,9) false, Bracket.fact (4,6,7) true,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(499713945777/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(806727171/1000000000)⟩, ⟨areaIndex (2,5,7),false,(653519025433/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(51526023093/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(421406538039/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(76419/100000)⟩, ⟨areaIndex (2,3,4),true,(48473976907/100000000000)⟩, ⟨areaIndex (1,5,9),true,(75779289131/200000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(76419/100000)⟩, ⟨areaIndex (1,3,4),true,(602805347/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(11118276729/50000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (499713945777/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (806727171/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (653519025433/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (51526023093/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (421406538039/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (48473976907/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (75779289131/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (76419/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (602805347/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (11118276729/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,5,9) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 5 7 8 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 6 3 5 7 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 5 9 1 2 3 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,3,6,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (5,7,8,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (1,2,3) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (2,3,6) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (5,7,9) 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 2 3 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (3,8,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨2,0,1,3,6⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (2,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 13, 9],⟨areaIndex (3,5,7),false,(54341/125000)⟩⟩, .regular ⟨.polynomial 1,[40, 23, 38, 34, 6],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 2,[39, 26, 0, 30, 9],⟨areaIndex (2,4,9),true,(130833/1000000)⟩⟩, .regular ⟨.polynomial 3,[37, 27, 36, 30, 9],⟨areaIndex (2,5,9),true,(33051/250000)⟩⟩,
   .regular ⟨.polynomial 4,[35, 29, 34, 31, 3],⟨areaIndex (1,2,3),true,(326961/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 30, 35, 32, 11],⟨areaIndex (3,5,7),true,(204811/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[33, 16, 26, 0, 8],⟨areaIndex (3,5,8),true,(27579/200000)⟩⟩, .regular ⟨.polynomial 6,[34, 15, 3, 0, 8],⟨areaIndex (2,5,8),true,(55347/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 16, 24, 18, 8],⟨areaIndex (3,5,8),true,(83637/500000)⟩⟩, .regular ⟨.polynomial 8,[42, 25, 38, 33, 13],⟨areaIndex (2,5,9),true,(8859/62500)⟩⟩,
   .regular ⟨.polynomial 9,[21, 5, 28, 42, 7, 40, 14],⟨areaIndex (2,4,7),true,(140119/1000000)⟩⟩, .regular ⟨.polynomial 10,[21, 8, 19, 0, 20, 34, 14],⟨areaIndex (7,8,9),true,(99261/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(99261/1000000)⟩, ⟨areaIndex (2,4,7),true,(140119/1000000)⟩, ⟨areaIndex (2,5,9),true,(8859/62500)⟩,
   ⟨areaIndex (3,5,8),true,(83637/500000)⟩, ⟨areaIndex (2,5,8),true,(55347/500000)⟩, ⟨areaIndex (3,5,8),true,(27579/200000)⟩,
   ⟨areaIndex (3,5,7),true,(204811/1000000)⟩, ⟨areaIndex (1,2,3),true,(326961/1000000)⟩, ⟨areaIndex (2,5,9),true,(33051/250000)⟩,
   ⟨areaIndex (2,4,9),true,(130833/1000000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (3,5,7),false,(54341/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 31, 21, 38, 25, 33, 13],⟨areaIndex (2,6,7),true,(130821/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 22, 38, 42, 43, 3, 14],⟨areaIndex (1,2,7),true,(21637/125000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 44, 39],⟨areaIndex (1,2,3),true,(44887/125000)⟩⟩, .regular ⟨.polynomial 14,[40, 2, 30],⟨areaIndex (2,3,6),true,(316821/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[26, 24, 4],⟨areaIndex (5,7,9),true,(285261/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(44887/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[21, 30, 10, 41, 36, 29, 1],⟨areaIndex (7,8,9),true,(127701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[20, 2, 32, 13, 4, 1, 52],⟨areaIndex (1,2,7),true,(27221/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[21, 3, 33, 14, 4, 41, 39],⟨areaIndex (2,6,7),true,(172143/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 51, 46],⟨areaIndex (1,2,3),true,(50471/125000)⟩⟩,
   .regular ⟨.polynomial 18,[47, 1, 37],⟨areaIndex (2,3,6),true,(358143/1000000)⟩⟩, .regular ⟨.polynomial 19,[33, 31, 4],⟨areaIndex (5,7,9),true,(313701/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(313701/1000000)⟩, ⟨areaIndex (2,3,6),true,(358143/1000000)⟩, ⟨areaIndex (1,2,3),true,(50471/125000)⟩,
   ⟨areaIndex (2,6,7),true,(172143/1000000)⟩, ⟨areaIndex (1,2,7),true,(27221/125000)⟩, ⟨areaIndex (7,8,9),true,(127701/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(44887/125000)⟩, ⟨areaIndex (5,7,9),true,(285261/1000000)⟩, ⟨areaIndex (2,3,6),true,(316821/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(44887/125000)⟩, ⟨areaIndex (1,2,7),true,(21637/125000)⟩, ⟨areaIndex (2,6,7),true,(130821/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 3,[6, 48, 57, 51, 30],⟨areaIndex (2,5,9),true,(75263/500000)⟩⟩, .regular ⟨.polynomial 6,[52, 33, 0, 16, 26],⟨areaIndex (2,5,8),true,(119307/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 59, 2, 4, 39, 8, 27],⟨areaIndex (1,2,7),true,(44403/200000)⟩⟩, .regular ⟨.polynomial 11,[21, 46, 3, 4, 40, 48, 28],⟨areaIndex (2,6,7),true,(86799/500000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 58, 53],⟨areaIndex (1,2,3),true,(81603/200000)⟩⟩, .regular ⟨.polynomial 14,[54, 1, 44],⟨areaIndex (2,3,6),true,(179799/500000)⟩⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(81603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[34, 43, 5, 54, 49, 42, 7],⟨areaIndex (7,8,9),true,(66417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[33, 8, 45, 26, 3, 1, 65],⟨areaIndex (1,2,7),true,(25181/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[34, 9, 46, 27, 3, 54, 52],⟨areaIndex (2,6,7),true,(49167/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 64, 59],⟨areaIndex (1,2,3),true,(43781/100000)⟩⟩, .regular ⟨.polynomial 18,[60, 1, 50],⟨areaIndex (2,3,6),true,(95667/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(95667/250000)⟩, ⟨areaIndex (1,2,3),true,(43781/100000)⟩, ⟨areaIndex (2,6,7),true,(49167/250000)⟩,
   ⟨areaIndex (1,2,7),true,(25181/100000)⟩, ⟨areaIndex (7,8,9),true,(66417/500000)⟩, ⟨areaIndex (1,2,5),true,(81603/200000)⟩,
   ⟨areaIndex (2,3,6),true,(179799/500000)⟩, ⟨areaIndex (1,2,3),true,(81603/200000)⟩, ⟨areaIndex (2,6,7),true,(86799/500000)⟩,
   ⟨areaIndex (1,2,7),true,(44403/200000)⟩, ⟨areaIndex (2,5,8),true,(119307/1000000)⟩, ⟨areaIndex (2,5,9),true,(75263/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[46, 44, 4],⟨areaIndex (5,7,9),true,(159417/500000)⟩⟩, .regular ⟨.polynomial 3,[6, 61, 70, 64, 43],⟨areaIndex (2,5,9),true,(78541/500000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 46, 0, 29, 39],⟨areaIndex (2,5,8),true,(120667/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(43781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[43, 52, 1, 63, 58, 51, 3],⟨areaIndex (7,8,9),true,(133761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[42, 4, 54, 35, 6, 1, 74],⟨areaIndex (1,2,7),true,(10761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[43, 5, 55, 36, 6, 63, 61],⟨areaIndex (2,6,7),true,(103741/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 73, 68],⟨areaIndex (1,2,3),true,(18201/40000)⟩⟩,
   .regular ⟨.polynomial 18,[69, 1, 59],⟨areaIndex (2,3,6),true,(196741/500000)⟩⟩, .regular ⟨.polynomial 19,[55, 53, 4],⟨areaIndex (5,7,9),true,(319761/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 70, 79, 73, 52],⟨areaIndex (2,5,9),true,(80537/500000)⟩⟩, .regular ⟨.polynomial 6,[74, 55, 0, 38, 48],⟨areaIndex (2,5,8),true,(60747/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(60747/500000)⟩, ⟨areaIndex (2,5,9),true,(80537/500000)⟩, ⟨areaIndex (5,7,9),true,(319761/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(196741/500000)⟩, ⟨areaIndex (1,2,3),true,(18201/40000)⟩, ⟨areaIndex (2,6,7),true,(103741/500000)⟩,
   ⟨areaIndex (1,2,7),true,(10761/40000)⟩, ⟨areaIndex (7,8,9),true,(133761/1000000)⟩, ⟨areaIndex (1,2,5),true,(43781/100000)⟩,
   ⟨areaIndex (2,5,8),true,(120667/1000000)⟩, ⟨areaIndex (2,5,9),true,(78541/500000)⟩, ⟨areaIndex (5,7,9),true,(159417/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(18201/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[52, 61, 1, 72, 67, 60, 3],⟨areaIndex (7,8,9),true,(16741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[51, 4, 63, 44, 6, 1, 83],⟨areaIndex (1,2,7),true,(278229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[52, 5, 64, 45, 6, 72, 70],⟨areaIndex (2,6,7),true,(212101/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 82, 77],⟨areaIndex (1,2,3),true,(464229/1000000)⟩⟩, .regular ⟨.polynomial 18,[78, 1, 68],⟨areaIndex (2,3,6),true,(398101/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[64, 62, 4],⟨areaIndex (5,7,9),true,(39991/125000)⟩⟩, .regular ⟨.polynomial 3,[6, 79, 88, 82, 61],⟨areaIndex (2,5,9),true,(163381/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[83, 64, 0, 47, 57],⟨areaIndex (2,5,8),true,(121973/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(464229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[61, 70, 1, 81, 76, 69, 3],⟨areaIndex (7,8,9),true,(66979/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[60, 4, 72, 53, 6, 1, 92],⟨areaIndex (1,2,7),true,(56603/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(56603/200000)⟩, ⟨areaIndex (7,8,9),true,(66979/500000)⟩, ⟨areaIndex (1,2,5),true,(464229/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(121973/1000000)⟩, ⟨areaIndex (2,5,9),true,(163381/1000000)⟩, ⟨areaIndex (5,7,9),true,(39991/125000)⟩,
   ⟨areaIndex (2,3,6),true,(398101/1000000)⟩, ⟨areaIndex (1,2,3),true,(464229/1000000)⟩, ⟨areaIndex (2,6,7),true,(212101/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(278229/1000000)⟩, ⟨areaIndex (7,8,9),true,(16741/125000)⟩, ⟨areaIndex (1,2,5),true,(18201/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[61, 5, 73, 54, 6, 81, 79],⟨areaIndex (2,6,7),true,(42799/200000)⟩⟩, .regular ⟨.polynomial 17,[1, 91, 86],⟨areaIndex (1,2,3),true,(93803/200000)⟩⟩,
   .regular ⟨.polynomial 18,[87, 1, 77],⟨areaIndex (2,3,6),true,(79999/200000)⟩⟩, .regular ⟨.polynomial 19,[73, 71, 4],⟨areaIndex (5,7,9),true,(159979/500000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 88, 97, 91, 70],⟨areaIndex (2,5,9),true,(32923/200000)⟩⟩, .regular ⟨.polynomial 6,[92, 73, 0, 56, 66],⟨areaIndex (2,5,8),true,(122229/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(93803/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[70, 79, 1, 90, 85, 78, 3],⟨areaIndex (7,8,9),true,(133963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[69, 4, 81, 62, 6, 1, 101],⟨areaIndex (1,2,7),true,(285479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[70, 5, 82, 63, 6, 90, 88],⟨areaIndex (2,6,7),true,(107379/500000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 100, 95],⟨areaIndex (1,2,3),true,(471479/1000000)⟩⟩, .regular ⟨.polynomial 18,[96, 1, 86],⟨areaIndex (2,3,6),true,(200379/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,6),true,(200379/500000)⟩, ⟨areaIndex (1,2,3),true,(471479/1000000)⟩, ⟨areaIndex (2,6,7),true,(107379/500000)⟩,
   ⟨areaIndex (1,2,7),true,(285479/1000000)⟩, ⟨areaIndex (7,8,9),true,(133963/1000000)⟩, ⟨areaIndex (1,2,5),true,(93803/200000)⟩,
   ⟨areaIndex (2,5,8),true,(122229/1000000)⟩, ⟨areaIndex (2,5,9),true,(32923/200000)⟩, ⟨areaIndex (5,7,9),true,(159979/500000)⟩,
   ⟨areaIndex (2,3,6),true,(79999/200000)⟩, ⟨areaIndex (1,2,3),true,(93803/200000)⟩, ⟨areaIndex (2,6,7),true,(42799/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[82, 80, 4],⟨areaIndex (5,7,9),true,(319963/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 97, 106, 100, 79],⟨areaIndex (2,5,9),true,(20657/125000)⟩⟩,
   .regular ⟨.polynomial 6,[101, 82, 0, 65, 75],⟨areaIndex (2,5,8),true,(122361/1000000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(471479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[79, 88, 1, 99, 94, 87, 3],⟨areaIndex (7,8,9),true,(33491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[78, 4, 90, 71, 6, 1, 110],⟨areaIndex (1,2,7),true,(286743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[79, 5, 91, 72, 6, 99, 97],⟨areaIndex (2,6,7),true,(107531/500000)⟩⟩, .regular ⟨.polynomial 17,[1, 109, 104],⟨areaIndex (1,2,3),true,(472743/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[105, 1, 95],⟨areaIndex (2,3,6),true,(200531/500000)⟩⟩, .regular ⟨.polynomial 19,[91, 89, 4],⟨areaIndex (5,7,9),true,(79991/250000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 106, 115, 109, 88],⟨areaIndex (2,5,9),true,(82793/500000)⟩⟩, .regular ⟨.polynomial 6,[110, 91, 0, 74, 84],⟨areaIndex (2,5,8),true,(12243/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12243/100000)⟩, ⟨areaIndex (2,5,9),true,(82793/500000)⟩, ⟨areaIndex (5,7,9),true,(79991/250000)⟩,
   ⟨areaIndex (2,3,6),true,(200531/500000)⟩, ⟨areaIndex (1,2,3),true,(472743/1000000)⟩, ⟨areaIndex (2,6,7),true,(107531/500000)⟩,
   ⟨areaIndex (1,2,7),true,(286743/1000000)⟩, ⟨areaIndex (7,8,9),true,(33491/250000)⟩, ⟨areaIndex (1,2,5),true,(471479/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(122361/1000000)⟩, ⟨areaIndex (2,5,9),true,(20657/125000)⟩, ⟨areaIndex (5,7,9),true,(319963/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 16,[4],⟨areaIndex (1,2,5),true,(472743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[88, 97, 1, 108, 103, 96, 3],⟨areaIndex (7,8,9),true,(26793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[87, 4, 99, 80, 6, 1, 119],⟨areaIndex (1,2,7),true,(28739/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[88, 5, 100, 81, 6, 108, 106],⟨areaIndex (2,6,7),true,(215183/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 118, 113],⟨areaIndex (1,2,3),true,(47339/100000)⟩⟩, .regular ⟨.polynomial 18,[114, 1, 104],⟨areaIndex (2,3,6),true,(401183/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[104, 103, 4],⟨areaIndex (3,8,9),true,(63993/200000)⟩⟩, .regular ⟨.polynomial 19,[101, 99, 5],⟨areaIndex (5,7,9),true,(63993/200000)⟩⟩,
   .regular ⟨.polynomial 16,[3],⟨areaIndex (1,2,5),true,(47339/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[94, 1, 106, 87, 4, 0, 126],⟨areaIndex (1,2,7),true,(143861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,6, true⟩,[95, 2, 107, 88, 4, 115, 113],⟨areaIndex (2,6,7),true,(215231/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 125, 120],⟨areaIndex (1,2,3),true,(236861/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(236861/500000)⟩, ⟨areaIndex (2,6,7),true,(215231/1000000)⟩, ⟨areaIndex (1,2,7),true,(143861/500000)⟩,
   ⟨areaIndex (1,2,5),true,(47339/100000)⟩, ⟨areaIndex (5,7,9),true,(63993/200000)⟩, ⟨areaIndex (3,8,9),true,(63993/200000)⟩,
   ⟨areaIndex (2,3,6),true,(401183/1000000)⟩, ⟨areaIndex (1,2,3),true,(47339/100000)⟩, ⟨areaIndex (2,6,7),true,(215183/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28739/100000)⟩, ⟨areaIndex (7,8,9),true,(26793/200000)⟩, ⟨areaIndex (1,2,5),true,(472743/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[121, 1, 111],⟨areaIndex (2,3,6),true,(401231/1000000)⟩⟩, .regular ⟨.polynomial 22,[136, 0, 133, 1, 104],⟨areaIndex (1,2,6),true,(48273/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 122, 131, 125, 104],⟨areaIndex (2,5,9),true,(82921/500000)⟩⟩, .regular ⟨.polynomial 6,[126, 107, 0, 90, 100],⟨areaIndex (2,5,8),true,(122483/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[123, 0, 112],⟨areaIndex (2,4,5),true,(308483/1000000)⟩⟩, .regular ⟨.polynomial 24,[0],⟨areaIndex (2,3,4),false,(691517/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(691517/1000000)⟩, ⟨areaIndex (2,4,5),true,(308483/1000000)⟩, ⟨areaIndex (2,5,8),true,(122483/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(82921/500000)⟩, ⟨areaIndex (1,2,6),true,(48273/500000)⟩, ⟨areaIndex (2,3,6),true,(401231/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(48273/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(691517/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(401231/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(63993/200000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(63993/200000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmpmmmllmpStage0
