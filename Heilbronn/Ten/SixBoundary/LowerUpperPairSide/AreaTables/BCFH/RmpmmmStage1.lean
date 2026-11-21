module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(328353/1000000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(806977/1000000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((176887/500000),(763437/1000000)), ((119863/1000000),(489523/1000000)), ((123113/1000000),(763429/1000000)), ((699061/1000000),(907/1000)), ((365581/500000),(1)), ((119863/1000000),(636977/1000000))]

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
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(313059464357/500000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(942158667/1250000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(144727401567/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(28150994519/125000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (313059464357/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (942158667/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (144727401567/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (28150994519/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,4,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 0 4 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,2,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation21 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 3 8 0 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 29, 15],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 27, 15],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 16, 9],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 13, 11],⟨areaIndex (4,5,8),false,(207939/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 32, 36, 34, 9],⟨areaIndex (0,2,5),true,(19421/200000)⟩⟩, .regular ⟨.polynomial 5,[35, 17, 34, 19, 3],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 18, 24, 19, 3],⟨areaIndex (2,3,7),true,(100381/1000000)⟩⟩, .regular ⟨.polynomial 7,[29, 0, 28, 26, 10],⟨areaIndex (3,5,7),true,(37437/200000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 16, 30, 18, 8],⟨areaIndex (1,3,8),true,(196243/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 17, 28, 19, 9],⟨areaIndex (2,3,8),true,(85517/500000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 6, 38, 24, 26],⟨areaIndex (0,4,8),false,(1573/6250)⟩⟩, .regular ⟨.polynomial 11,[41, 17, 37, 5, 10],⟨areaIndex (2,4,8),true,(106857/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(106857/1000000)⟩, ⟨areaIndex (0,4,8),false,(1573/6250)⟩, ⟨areaIndex (2,3,8),true,(85517/500000)⟩,
   ⟨areaIndex (1,3,8),true,(196243/1000000)⟩, ⟨areaIndex (3,5,7),true,(37437/200000)⟩, ⟨areaIndex (2,3,7),true,(100381/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,5),true,(19421/200000)⟩, ⟨areaIndex (4,5,8),false,(207939/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 23, 40, 31, 13],⟨areaIndex (0,3,5),true,(47333/500000)⟩⟩, .regular ⟨.polynomial 13,[32, 20, 29, 21, 13],⟨areaIndex (2,5,8),true,(153457/500000)⟩⟩,
   .regular ⟨.polynomial 14,[27, 5, 26, 36, 0, 35, 17],⟨areaIndex (5,7,8),true,(41189/250000)⟩⟩, .regular ⟨.polynomial 15,[45, 23, 3, 2, 41, 34, 15],⟨areaIndex (0,2,8),true,(332593/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[43, 24, 22, 3, 42, 8, 16],⟨areaIndex (0,7,8),true,(33101/250000)⟩⟩, .regular ⟨.polynomial 17,[21, 43, 5],⟨areaIndex (0,2,8),false,(17043/25000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 30, 3],⟨areaIndex (2,5,8),true,(87689/250000)⟩⟩, .regular ⟨.polynomial 19,[30],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 20,[36],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[25, 9, 47, 5, 16, 22],⟨areaIndex (2,5,8),false,(13399/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, false⟩,[4, 34, 5, 51, 26, 11],⟨areaIndex (0,4,7),false,(675383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[5, 35, 6, 52, 53, 11],⟨areaIndex (2,4,7),true,(27313/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(27313/250000)⟩, ⟨areaIndex (0,4,7),false,(675383/1000000)⟩, ⟨areaIndex (2,5,8),false,(13399/20000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,5,8),true,(87689/250000)⟩,
   ⟨areaIndex (0,2,8),false,(17043/25000)⟩, ⟨areaIndex (0,7,8),true,(33101/250000)⟩, ⟨areaIndex (0,2,8),true,(332593/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(41189/250000)⟩, ⟨areaIndex (2,5,8),true,(153457/500000)⟩, ⟨areaIndex (0,3,5),true,(47333/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[1, 30, 7, 50, 54, 0],⟨areaIndex (2,4,8),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[3, 10, 37, 38, 29, 53, 14],⟨areaIndex (0,4,7),false,(13177/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[4, 11, 38, 39, 45, 16],⟨areaIndex (2,3,7),true,(107873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 12, 39, 40, 43, 2],⟨areaIndex (2,4,7),true,(27923/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 13, 40, 41, 29, 24],⟨areaIndex (4,5,7),false,(83211/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[29, 36, 37, 39, 8, 9],⟨areaIndex (2,3,8),false,(452817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[30, 37, 38, 40, 10, 31],⟨areaIndex (2,5,8),false,(635549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 16, 37, 38, 51, 50, 4],⟨areaIndex (2,3,8),true,(180083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[3, 17, 38, 39, 48, 4],⟨areaIndex (2,4,8),true,(112559/1000000)⟩⟩, .regular ⟨.polynomial 6,[52, 45, 1, 46, 2],⟨areaIndex (2,3,7),true,(28759/250000)⟩⟩,
   .regular ⟨.polynomial 21,[50, 46, 1, 47, 3],⟨areaIndex (2,4,7),true,(118023/1000000)⟩⟩, .regular ⟨.polynomial 22,[54, 44, 52, 46, 14],⟨areaIndex (3,5,9),true,(268989/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(268989/1000000)⟩, ⟨areaIndex (2,4,7),true,(118023/1000000)⟩, ⟨areaIndex (2,3,7),true,(28759/250000)⟩,
   ⟨areaIndex (2,4,8),true,(112559/1000000)⟩, ⟨areaIndex (2,3,8),true,(180083/1000000)⟩, ⟨areaIndex (2,5,8),false,(635549/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(452817/1000000)⟩, ⟨areaIndex (4,5,7),false,(83211/125000)⟩, ⟨areaIndex (2,4,7),true,(27923/250000)⟩,
   ⟨areaIndex (2,3,7),true,(107873/1000000)⟩, ⟨areaIndex (0,4,7),false,(13177/20000)⟩, ⟨areaIndex (2,4,8),true,(110607/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 10,[40, 32, 64, 3, 52],⟨areaIndex (0,4,8),false,(249059/1000000)⟩⟩, .regular ⟨.polynomial 11,[67, 43, 63, 2, 11],⟨areaIndex (2,4,8),true,(114621/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 29, 50, 60, 19, 59, 41],⟨areaIndex (5,7,8),true,(42817/250000)⟩⟩, .regular ⟨.polynomial 18,[52, 51, 0],⟨areaIndex (2,5,8),true,(89317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[41, 47, 0, 2, 57, 49, 4],⟨areaIndex (3,8,9),true,(115881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[10, 2, 53, 54, 45, 69, 4],⟨areaIndex (0,4,7),false,(646411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 3, 54, 55, 58, 4],⟨areaIndex (2,4,7),true,(4733/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[12, 4, 55, 56, 23, 51],⟨areaIndex (3,5,7),false,(7756/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[13, 5, 56, 57, 61, 8, 3],⟨areaIndex (3,7,9),true,(1221/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[14, 6, 57, 58, 46, 41],⟨areaIndex (4,5,7),false,(654003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 7, 52, 53, 66, 65, 12],⟨areaIndex (2,3,8),true,(185747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[1, 8, 53, 54, 63, 4],⟨areaIndex (2,4,8),true,(115513/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(115513/1000000)⟩, ⟨areaIndex (2,3,8),true,(185747/1000000)⟩, ⟨areaIndex (4,5,7),false,(654003/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1221/10000)⟩, ⟨areaIndex (3,5,7),false,(7756/15625)⟩, ⟨areaIndex (2,4,7),true,(4733/40000)⟩,
   ⟨areaIndex (0,4,7),false,(646411/1000000)⟩, ⟨areaIndex (3,8,9),true,(115881/1000000)⟩, ⟨areaIndex (2,5,8),true,(89317/250000)⟩,
   ⟨areaIndex (5,7,8),true,(42817/250000)⟩, ⟨areaIndex (2,4,8),true,(114621/1000000)⟩, ⟨areaIndex (0,4,8),false,(249059/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[2, 9, 54, 55, 57, 12, 3],⟨areaIndex (3,8,9),true,(122163/1000000)⟩⟩, .regular ⟨.polynomial 6,[68, 61, 2, 62, 18],⟨areaIndex (2,3,7),true,(23173/200000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 62, 2, 63, 19],⟨areaIndex (2,4,7),true,(14807/125000)⟩⟩, .regular ⟨.polynomial 10,[55, 47, 79, 3, 67],⟨areaIndex (0,4,8),false,(248663/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[82, 58, 78, 1, 10],⟨areaIndex (2,4,8),true,(116889/1000000)⟩⟩, .regular ⟨.polynomial 14,[66, 44, 65, 75, 13, 74, 56],⟨areaIndex (5,7,8),true,(34447/200000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 66, 0],⟨areaIndex (2,5,8),true,(71647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[24, 1, 67, 68, 59, 83, 3],⟨areaIndex (0,4,7),false,(646353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[25, 2, 68, 69, 72, 3],⟨areaIndex (2,4,7),true,(118657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[26, 3, 69, 70, 74, 21, 8],⟨areaIndex (3,7,9),true,(123019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[12, 4, 64, 65, 78, 77, 8],⟨areaIndex (2,3,8),true,(37249/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[13, 5, 65, 66, 68, 23, 1],⟨areaIndex (3,8,9),true,(61147/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61147/500000)⟩, ⟨areaIndex (2,3,8),true,(37249/200000)⟩, ⟨areaIndex (3,7,9),true,(123019/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(118657/1000000)⟩, ⟨areaIndex (0,4,7),false,(646353/1000000)⟩, ⟨areaIndex (2,5,8),true,(71647/200000)⟩,
   ⟨areaIndex (5,7,8),true,(34447/200000)⟩, ⟨areaIndex (2,4,8),true,(116889/1000000)⟩, ⟨areaIndex (0,4,8),false,(248663/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(14807/125000)⟩, ⟨areaIndex (2,3,7),true,(23173/200000)⟩, ⟨areaIndex (3,8,9),true,(122163/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[79, 72, 1, 73, 29],⟨areaIndex (2,3,7),true,(57969/500000)⟩⟩, .regular ⟨.polynomial 10,[65, 57, 89, 8, 77],⟨areaIndex (0,4,8),false,(124239/500000)⟩⟩,
   .regular ⟨.polynomial 11,[92, 68, 88, 5, 6],⟨areaIndex (2,4,8),true,(1827/15625)⟩⟩, .regular ⟨.polynomial 14,[76, 54, 75, 85, 8, 84, 66],⟨areaIndex (5,7,8),true,(172379/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[89, 85, 3],⟨areaIndex (1,2,3),true,(150969/500000)⟩⟩, .regular ⟨.polynomial 18,[78, 77, 1],⟨areaIndex (2,5,8),true,(358379/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (1,2,5),true,(150969/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[36, 3, 79, 80, 71, 95, 5],⟨areaIndex (0,4,7),false,(323163/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[37, 4, 80, 81, 84, 5],⟨areaIndex (2,4,7),true,(118663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[38, 5, 81, 82, 86, 33, 9],⟨areaIndex (3,7,9),true,(123039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 6, 76, 77, 90, 89, 9],⟨areaIndex (2,3,8),true,(186289/1000000)⟩⟩, .regular ⟨.polynomial 25,[93, 1, 92, 35, 27],⟨areaIndex (1,3,9),true,(200621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(200621/1000000)⟩, ⟨areaIndex (2,3,8),true,(186289/1000000)⟩, ⟨areaIndex (3,7,9),true,(123039/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(118663/1000000)⟩, ⟨areaIndex (0,4,7),false,(323163/500000)⟩, ⟨areaIndex (1,2,5),true,(150969/500000)⟩,
   ⟨areaIndex (2,5,8),true,(358379/1000000)⟩, ⟨areaIndex (1,2,3),true,(150969/500000)⟩, ⟨areaIndex (5,7,8),true,(172379/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(1827/15625)⟩, ⟨areaIndex (0,4,8),false,(124239/500000)⟩, ⟨areaIndex (2,3,7),true,(57969/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 11,[102, 78, 98, 3, 4],⟨areaIndex (2,4,8),true,(58467/500000)⟩⟩, .regular ⟨.polynomial 26,[105, 89, 101, 6, 75],⟨areaIndex (0,2,5),true,(13133/125000)⟩⟩,
   .regular ⟨.polynomial 14,[87, 65, 86, 96, 8, 95, 77],⟨areaIndex (5,7,8),true,(431/2500)⟩⟩, .regular ⟨.polynomial 27,[105, 83, 103, 4, 1, 85, 76],⟨areaIndex (0,3,8),true,(103947/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 102, 86],⟨areaIndex (0,3,4),true,(289947/1000000)⟩⟩, .regular ⟨.polynomial 18,[90, 89, 2],⟨areaIndex (2,5,8),true,(224/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[47, 3, 90, 91, 94, 5],⟨areaIndex (2,4,7),true,(14833/125000)⟩⟩, .regular ⟨.polynomial 29,[110, 88, 2, 96, 58],⟨areaIndex (0,3,9),true,(209083/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[93, 71, 92, 102, 2, 101, 83],⟨areaIndex (5,7,8),true,(43101/250000)⟩⟩, .regular ⟨.polynomial 18,[94, 93, 0],⟨areaIndex (2,5,8),true,(89601/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(89601/250000)⟩, ⟨areaIndex (5,7,8),true,(43101/250000)⟩, ⟨areaIndex (0,3,9),true,(209083/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(14833/125000)⟩, ⟨areaIndex (2,5,8),true,(224/625)⟩, ⟨areaIndex (0,3,4),true,(289947/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(103947/1000000)⟩, ⟨areaIndex (5,7,8),true,(431/2500)⟩, ⟨areaIndex (0,2,5),true,(13133/125000)⟩,
   ⟨areaIndex (2,4,8),true,(58467/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(209083/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(200621/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,8),false,(452817/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(14833/125000)⟩,
   ⟨areaIndex (2,5,8),true,(89601/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmStage1
