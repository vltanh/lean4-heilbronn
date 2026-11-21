module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(121179/200000)), ((21139/200000),(40639/125000)), ((18229/31250),(437873/500000)), ((606061/1000000),(401551/500000)), ((18229/31250),(437873/500000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((177991/500000),(373757/500000)), ((120771/1000000),(236187/500000)), ((94389/500000),(17069/25000)), ((699061/1000000),(907/1000)), ((744681/1000000),(1)), ((119863/1000000),(315633/500000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,8),false,(338670166927/500000000000)⟩, ⟨areaIndex (2,4,5),false,(437873/500000)⟩,
   ⟨areaIndex (1,4,5),false,(437873/500000)⟩, ⟨areaIndex (1,2,3),false,(309214749101/500000000000)⟩, ⟨areaIndex (0,4,5),false,(385388228601/500000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(5095560341/25000000000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(62127/500000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(58168183333/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(19561830897/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(18229/31250)⟩, ⟨areaIndex (0,2,3),true,(3152155523/7812500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (338670166927/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (437873/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (437873/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (309214749101/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (385388228601/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (5095560341/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (62127/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (58168183333/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (19561830897/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (18229/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (3152155523/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 5 7 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,4,5) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (1,2,3) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[16, 11, 15, 12, 1],⟨areaIndex (2,3,7),true,(55599/500000)⟩⟩, .regular ⟨.polynomial 1,[22, 8, 21, 10, 1],⟨areaIndex (1,3,8),true,(39601/200000)⟩⟩,
   .regular ⟨.polynomial 2,[29, 8, 27, 15, 7],⟨areaIndex (2,4,8),true,(154119/1000000)⟩⟩, .regular ⟨.polynomial 3,[32, 16, 29, 27, 6],⟨areaIndex (0,2,5),true,(30889/250000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 14, 30, 20, 6],⟨areaIndex (0,3,5),true,(46489/200000)⟩⟩, .regular ⟨.polynomial 5,[0, 11, 31, 12, 5],⟨areaIndex (0,5,8),true,(6037/50000)⟩⟩,
   .regular ⟨.polynomial 6,[22, 12, 19, 13, 6],⟨areaIndex (2,5,8),true,(153457/500000)⟩⟩, .regular ⟨.polynomial 7,[19, 5, 18, 27, 0, 26, 11],⟨areaIndex (5,7,8),true,(16707/100000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 2, 14],⟨areaIndex (0,4,5),true,(15337/50000)⟩⟩, .regular ⟨.polynomial 9,[32, 28, 8],⟨areaIndex (1,2,3),true,(148599/500000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 21, 2],⟨areaIndex (2,5,8),true,(35307/100000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(148599/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(148599/500000)⟩, ⟨areaIndex (2,5,8),true,(35307/100000)⟩, ⟨areaIndex (1,2,3),true,(148599/500000)⟩,
   ⟨areaIndex (0,4,5),true,(15337/50000)⟩, ⟨areaIndex (5,7,8),true,(16707/100000)⟩, ⟨areaIndex (2,5,8),true,(153457/500000)⟩,
   ⟨areaIndex (0,5,8),true,(6037/50000)⟩, ⟨areaIndex (0,3,5),true,(46489/200000)⟩, ⟨areaIndex (0,2,5),true,(30889/250000)⟩,
   ⟨areaIndex (2,4,8),true,(154119/1000000)⟩, ⟨areaIndex (1,3,8),true,(39601/200000)⟩, ⟨areaIndex (2,3,7),true,(55599/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3],⟨areaIndex (0,2,5),true,(15337/50000)⟩⟩, .regular ⟨.polynomial 13,[23],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[19, 20, 8, 39, 44, 35, 34],⟨areaIndex (1,3,8),true,(29167/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[20, 21, 9, 40, 43, 32, 31],⟨areaIndex (2,3,8),true,(216077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[21, 22, 10, 41, 3, 18],⟨areaIndex (2,5,8),false,(125481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[21, 16, 36, 40, 35, 14, 26],⟨areaIndex (4,7,8),true,(102191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[20, 24, 7, 15, 5, 9],⟨areaIndex (0,5,8),true,(156241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 11, 30, 31, 35, 3],⟨areaIndex (2,3,7),true,(24373/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 12, 31, 32, 37, 30, 29],⟨areaIndex (3,4,7),true,(128893/1000000)⟩⟩, .regular ⟨.polynomial 14,[32, 3],⟨areaIndex (2,4,5),true,(702041/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 3, 28],⟨areaIndex (0,4,5),true,(342241/1000000)⟩⟩, .regular ⟨.polynomial 16,[46, 42, 3],⟨areaIndex (1,2,3),true,(61573/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(61573/200000)⟩, ⟨areaIndex (0,4,5),true,(342241/1000000)⟩, ⟨areaIndex (2,4,5),true,(702041/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128893/1000000)⟩, ⟨areaIndex (2,3,7),true,(24373/200000)⟩, ⟨areaIndex (0,5,8),true,(156241/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(102191/1000000)⟩, ⟨areaIndex (2,5,8),false,(125481/200000)⟩, ⟨areaIndex (2,3,8),true,(216077/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(29167/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(15337/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 17,[2, 35, 21, 36, 7],⟨areaIndex (2,4,7),true,(31727/250000)⟩⟩, .regular ⟨.polynomial 2,[52, 31, 50, 3, 30],⟨areaIndex (2,4,8),true,(155089/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[13, 32, 3, 15, 28],⟨areaIndex (0,5,8),true,(170553/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 12, 38, 47, 16, 46, 31],⟨areaIndex (5,7,8),true,(44831/250000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 40, 7, 16, 47, 6, 14],⟨areaIndex (1,4,7),true,(2714/15625)⟩⟩, .regular ⟨.polynomial 8,[54, 2, 35],⟨areaIndex (0,4,5),true,(356553/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 1, 5],⟨areaIndex (1,2,4),true,(98401/250000)⟩⟩, .regular ⟨.polynomial 10,[43, 42, 3],⟨areaIndex (2,5,8),true,(91331/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8],⟨areaIndex (1,2,5),true,(61573/200000)⟩⟩, .regular ⟨.polynomial 12,[3],⟨areaIndex (0,2,5),true,(356553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[39, 40, 7, 59, 64, 55, 54],⟨areaIndex (1,3,8),true,(47461/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[40, 41, 8, 60, 1, 37],⟨areaIndex (2,5,8),false,(124279/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(124279/200000)⟩, ⟨areaIndex (1,3,8),true,(47461/200000)⟩, ⟨areaIndex (0,2,5),true,(356553/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(61573/200000)⟩, ⟨areaIndex (2,5,8),true,(91331/250000)⟩, ⟨areaIndex (1,2,4),true,(98401/250000)⟩,
   ⟨areaIndex (0,4,5),true,(356553/1000000)⟩, ⟨areaIndex (1,4,7),true,(2714/15625)⟩, ⟨areaIndex (5,7,8),true,(44831/250000)⟩,
   ⟨areaIndex (0,5,8),true,(170553/1000000)⟩, ⟨areaIndex (2,4,8),true,(155089/1000000)⟩, ⟨areaIndex (2,4,7),true,(31727/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[40, 16, 55, 59, 54, 10, 45],⟨areaIndex (4,7,8),true,(102337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[39, 43, 5, 11, 3, 7],⟨areaIndex (0,5,8),true,(93301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 10, 49, 50, 54, 22],⟨areaIndex (2,3,7),true,(123043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 11, 50, 51, 56, 49, 48],⟨areaIndex (3,4,7),true,(2029/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[40, 46, 47, 49, 16, 9, 7],⟨areaIndex (1,2,8),true,(164053/500000)⟩⟩, .regular ⟨.polynomial 14,[52, 4],⟨areaIndex (2,4,5),true,(702187/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 4, 48],⟨areaIndex (0,4,5),true,(186301/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 54, 2, 55, 7],⟨areaIndex (1,2,7),true,(95181/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 55, 18, 56, 8],⟨areaIndex (2,4,7),true,(64151/500000)⟩⟩, .regular ⟨.polynomial 2,[72, 51, 70, 3, 50],⟨areaIndex (2,4,8),true,(155107/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 52, 3, 14, 48],⟨areaIndex (0,5,8),true,(193297/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 12, 58, 67, 15, 66, 51],⟨areaIndex (5,7,8),true,(181763/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(181763/1000000)⟩, ⟨areaIndex (0,5,8),true,(193297/1000000)⟩, ⟨areaIndex (2,4,8),true,(155107/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(64151/500000)⟩, ⟨areaIndex (1,2,7),true,(95181/1000000)⟩, ⟨areaIndex (0,4,5),true,(186301/500000)⟩,
   ⟨areaIndex (2,4,5),true,(702187/1000000)⟩, ⟨areaIndex (1,2,8),true,(164053/500000)⟩, ⟨areaIndex (3,4,7),true,(2029/15625)⟩,
   ⟨areaIndex (2,3,7),true,(123043/1000000)⟩, ⟨areaIndex (0,5,8),true,(93301/500000)⟩, ⟨areaIndex (4,7,8),true,(102337/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[69, 60, 8, 15, 67, 6, 34],⟨areaIndex (1,4,7),true,(176033/1000000)⟩⟩, .regular ⟨.polynomial 8,[74, 2, 55],⟨areaIndex (0,4,5),true,(379297/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 69, 11],⟨areaIndex (1,2,3),true,(38903/125000)⟩⟩, .regular ⟨.polynomial 20,[7, 2, 6],⟨areaIndex (1,2,4),true,(99879/250000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 63, 4],⟨areaIndex (2,5,8),true,(367763/1000000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(38903/125000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(379297/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,3,4),false,(297813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[61, 62, 9, 81, 86, 77, 76],⟨areaIndex (1,3,8),true,(119559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[62, 63, 10, 82, 2, 59],⟨areaIndex (2,5,8),false,(618651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[62, 19, 77, 14, 76, 12, 67],⟨areaIndex (4,7,8),true,(102339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[61, 65, 6, 13, 4, 9],⟨areaIndex (0,5,8),true,(99781/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(99781/500000)⟩, ⟨areaIndex (4,7,8),true,(102339/1000000)⟩, ⟨areaIndex (2,5,8),false,(618651/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(119559/500000)⟩, ⟨areaIndex (2,3,4),false,(297813/1000000)⟩, ⟨areaIndex (0,2,5),true,(379297/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(38903/125000)⟩, ⟨areaIndex (2,5,8),true,(367763/1000000)⟩, ⟨areaIndex (1,2,4),true,(99879/250000)⟩,
   ⟨areaIndex (1,2,3),true,(38903/125000)⟩, ⟨areaIndex (0,4,5),true,(379297/1000000)⟩, ⟨areaIndex (1,4,7),true,(176033/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 12, 71, 72, 76, 44],⟨areaIndex (2,3,7),true,(123589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[3, 13, 72, 73, 19, 15],⟨areaIndex (2,4,7),true,(64437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[4, 14, 73, 74, 79, 72, 71],⟨areaIndex (3,4,7),true,(130143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[63, 69, 70, 72, 12, 11, 9],⟨areaIndex (1,2,8),true,(332067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[64, 70, 71, 73, 8, 50],⟨areaIndex (2,3,8),false,(112721/250000)⟩⟩, .regular ⟨.polynomial 14,[76, 6],⟨areaIndex (2,4,5),true,(702189/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[91, 6, 72],⟨areaIndex (0,4,5),true,(192781/500000)⟩⟩, .regular ⟨.polynomial 21,[13, 78, 3, 79, 9],⟨areaIndex (1,2,7),true,(1511/15625)⟩⟩,
   .regular ⟨.polynomial 18,[13, 74, 1, 15, 70],⟨areaIndex (0,5,8),true,(202193/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 12, 80, 89, 16, 88, 73],⟨areaIndex (5,7,8),true,(182403/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[91, 82, 7, 16, 89, 4, 56],⟨areaIndex (1,4,7),true,(88381/500000)⟩⟩, .regular ⟨.polynomial 8,[96, 2, 77],⟨areaIndex (0,4,5),true,(388193/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(388193/1000000)⟩, ⟨areaIndex (1,4,7),true,(88381/500000)⟩, ⟨areaIndex (5,7,8),true,(182403/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(202193/1000000)⟩, ⟨areaIndex (1,2,7),true,(1511/15625)⟩, ⟨areaIndex (0,4,5),true,(192781/500000)⟩,
   ⟨areaIndex (2,4,5),true,(702189/1000000)⟩, ⟨areaIndex (2,3,8),false,(112721/250000)⟩, ⟨areaIndex (1,2,8),true,(332067/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(130143/1000000)⟩, ⟨areaIndex (2,4,7),true,(64437/500000)⟩, ⟨areaIndex (2,3,7),true,(123589/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[4, 91, 11],⟨areaIndex (1,2,3),true,(313293/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 2, 11],⟨areaIndex (1,2,4),true,(20117/50000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 85, 4],⟨areaIndex (2,5,8),true,(368403/1000000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(313293/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(388193/1000000)⟩⟩, .regular ⟨.polynomial 22,[11],⟨areaIndex (2,3,4),false,(297811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[83, 84, 9, 103, 108, 99, 98],⟨areaIndex (1,3,8),true,(119913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[84, 85, 10, 104, 2, 81],⟨areaIndex (2,5,8),false,(617577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[82, 86, 5, 34, 3, 8],⟨areaIndex (0,5,8),true,(102263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 11, 92, 93, 97, 65],⟨areaIndex (2,3,7),true,(30951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 12, 93, 94, 16, 36],⟨areaIndex (2,4,7),true,(64549/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 13, 94, 95, 100, 93, 92],⟨areaIndex (3,4,7),true,(407/3125)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(407/3125)⟩, ⟨areaIndex (2,4,7),true,(64549/500000)⟩, ⟨areaIndex (2,3,7),true,(30951/250000)⟩,
   ⟨areaIndex (0,5,8),true,(102263/500000)⟩, ⟨areaIndex (2,5,8),false,(617577/1000000)⟩, ⟨areaIndex (1,3,8),true,(119913/500000)⟩,
   ⟨areaIndex (2,3,4),false,(297811/1000000)⟩, ⟨areaIndex (0,2,5),true,(388193/1000000)⟩, ⟨areaIndex (1,2,5),true,(313293/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(368403/1000000)⟩, ⟨areaIndex (1,2,4),true,(20117/50000)⟩, ⟨areaIndex (1,2,3),true,(313293/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[84, 90, 91, 93, 11, 10, 8],⟨areaIndex (1,2,8),true,(167157/500000)⟩⟩, .regular ⟨.polynomial 15,[110, 4, 91],⟨areaIndex (0,4,5),true,(195263/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 97, 1, 98, 6],⟨areaIndex (1,2,7),true,(48761/500000)⟩⟩, .regular ⟨.polynomial 23,[103, 95, 101, 97, 9],⟨areaIndex (3,5,9),true,(55277/200000)⟩⟩,
   .regular ⟨.polynomial 18,[11, 94, 2, 13, 90],⟨areaIndex (0,5,8),true,(51377/250000)⟩⟩, .regular ⟨.polynomial 7,[101, 10, 100, 109, 14, 108, 93],⟨areaIndex (5,7,8),true,(91303/500000)⟩⟩,
   .regular ⟨.polynomial 19,[111, 102, 6, 14, 109, 24, 76],⟨areaIndex (1,4,7),true,(88589/500000)⟩⟩, .regular ⟨.polynomial 8,[116, 2, 97],⟨areaIndex (0,4,5),true,(97877/250000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 111, 10],⟨areaIndex (1,2,3),true,(157163/500000)⟩⟩, .regular ⟨.polynomial 20,[6, 2, 10],⟨areaIndex (1,2,4),true,(201899/500000)⟩⟩,
   .regular ⟨.polynomial 10,[106, 105, 4],⟨areaIndex (2,5,8),true,(184303/500000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(157163/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(157163/500000)⟩, ⟨areaIndex (2,5,8),true,(184303/500000)⟩, ⟨areaIndex (1,2,4),true,(201899/500000)⟩,
   ⟨areaIndex (1,2,3),true,(157163/500000)⟩, ⟨areaIndex (0,4,5),true,(97877/250000)⟩, ⟨areaIndex (1,4,7),true,(88589/500000)⟩,
   ⟨areaIndex (5,7,8),true,(91303/500000)⟩, ⟨areaIndex (0,5,8),true,(51377/250000)⟩, ⟨areaIndex (3,5,9),true,(55277/200000)⟩,
   ⟨areaIndex (1,2,7),true,(48761/500000)⟩, ⟨areaIndex (0,4,5),true,(195263/500000)⟩, ⟨areaIndex (1,2,8),true,(167157/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(97877/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[102, 103, 8, 122, 127, 118, 117],⟨areaIndex (1,3,8),true,(240091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[103, 104, 9, 123, 1, 100],⟨areaIndex (2,5,8),false,(617177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[101, 105, 4, 53, 2, 7],⟨areaIndex (0,5,8),true,(206363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 10, 111, 112, 116, 84],⟨areaIndex (2,3,7),true,(30971/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 112, 113, 35, 55],⟨areaIndex (2,4,7),true,(64591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 12, 113, 114, 119, 112, 111],⟨areaIndex (3,4,7),true,(65137/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[103, 109, 110, 112, 10, 9, 7],⟨areaIndex (1,2,8),true,(41931/125000)⟩⟩,
   .regular ⟨.polynomial 15,[129, 4, 110],⟨areaIndex (0,4,5),true,(392363/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 116, 1, 117, 6],⟨areaIndex (1,2,7),true,(97911/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 112, 1, 11, 108],⟨areaIndex (0,5,8),true,(206723/1000000)⟩⟩, .regular ⟨.polynomial 7,[119, 9, 118, 127, 12, 126, 111],⟨areaIndex (5,7,8),true,(45669/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(45669/250000)⟩, ⟨areaIndex (0,5,8),true,(206723/1000000)⟩, ⟨areaIndex (1,2,7),true,(97911/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(392363/1000000)⟩, ⟨areaIndex (1,2,8),true,(41931/125000)⟩, ⟨areaIndex (3,4,7),true,(65137/500000)⟩,
   ⟨areaIndex (2,4,7),true,(64591/500000)⟩, ⟨areaIndex (2,3,7),true,(30971/250000)⟩, ⟨areaIndex (0,5,8),true,(206363/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(617177/1000000)⟩, ⟨areaIndex (1,3,8),true,(240091/1000000)⟩, ⟨areaIndex (0,2,5),true,(97877/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 19,[129, 120, 5, 12, 127, 42, 94],⟨areaIndex (1,4,7),true,(177379/1000000)⟩⟩, .regular ⟨.polynomial 8,[134, 2, 115],⟨areaIndex (0,4,5),true,(392723/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 129, 9],⟨areaIndex (1,2,3),true,(62959/200000)⟩⟩, .regular ⟨.polynomial 20,[5, 2, 9],⟨areaIndex (1,2,4),true,(50559/125000)⟩⟩,
   .regular ⟨.polynomial 10,[124, 123, 4],⟨areaIndex (2,5,8),true,(92169/250000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(62959/200000)⟩⟩,
   .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(392723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[120, 121, 8, 140, 145, 136, 135],⟨areaIndex (1,3,8),true,(240187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[121, 122, 9, 141, 1, 118],⟨areaIndex (2,5,8),false,(617031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[119, 123, 4, 71, 2, 7],⟨areaIndex (0,5,8),true,(41407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 10, 129, 130, 134, 102],⟨areaIndex (2,3,7),true,(61957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 130, 131, 53, 73],⟨areaIndex (2,4,7),true,(129213/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(129213/1000000)⟩, ⟨areaIndex (2,3,7),true,(61957/500000)⟩, ⟨areaIndex (0,5,8),true,(41407/200000)⟩,
   ⟨areaIndex (2,5,8),false,(617031/1000000)⟩, ⟨areaIndex (1,3,8),true,(240187/1000000)⟩, ⟨areaIndex (0,2,5),true,(392723/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(62959/200000)⟩, ⟨areaIndex (2,5,8),true,(92169/250000)⟩, ⟨areaIndex (1,2,4),true,(50559/125000)⟩,
   ⟨areaIndex (1,2,3),true,(62959/200000)⟩, ⟨areaIndex (0,4,5),true,(392723/1000000)⟩, ⟨areaIndex (1,4,7),true,(177379/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 12, 131, 132, 137, 130, 129],⟨areaIndex (3,4,7),true,(130287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[121, 127, 128, 130, 10, 9, 7],⟨areaIndex (1,2,8),true,(67193/200000)⟩⟩,
   .regular ⟨.polynomial 15,[147, 4, 128],⟨areaIndex (0,4,5),true,(78607/200000)⟩⟩, .regular ⟨.polynomial 21,[9, 134, 1, 135, 6],⟨areaIndex (1,2,7),true,(98083/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 130, 1, 11, 126],⟨areaIndex (0,5,8),true,(207167/1000000)⟩⟩, .regular ⟨.polynomial 7,[137, 9, 136, 145, 12, 144, 129],⟨areaIndex (5,7,8),true,(182701/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[147, 138, 5, 12, 145, 60, 112],⟨areaIndex (1,4,7),true,(177469/1000000)⟩⟩, .regular ⟨.polynomial 8,[152, 2, 133],⟨areaIndex (0,4,5),true,(393167/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 147, 9],⟨areaIndex (1,2,3),true,(314997/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 2, 9],⟨areaIndex (1,2,4),true,(80953/200000)⟩⟩,
   .regular ⟨.polynomial 10,[142, 141, 4],⟨areaIndex (2,5,8),true,(368701/1000000)⟩⟩, .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(314997/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(314997/1000000)⟩, ⟨areaIndex (2,5,8),true,(368701/1000000)⟩, ⟨areaIndex (1,2,4),true,(80953/200000)⟩,
   ⟨areaIndex (1,2,3),true,(314997/1000000)⟩, ⟨areaIndex (0,4,5),true,(393167/1000000)⟩, ⟨areaIndex (1,4,7),true,(177469/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(182701/1000000)⟩, ⟨areaIndex (0,5,8),true,(207167/1000000)⟩, ⟨areaIndex (1,2,7),true,(98083/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(78607/200000)⟩, ⟨areaIndex (1,2,8),true,(67193/200000)⟩, ⟨areaIndex (3,4,7),true,(130287/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(393167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[138, 139, 8, 158, 163, 154, 153],⟨areaIndex (1,3,8),true,(240223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[139, 140, 9, 159, 1, 136],⟨areaIndex (2,5,8),false,(616977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[137, 141, 4, 89, 2, 7],⟨areaIndex (0,5,8),true,(207281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 10, 147, 148, 152, 120],⟨areaIndex (2,3,7),true,(30981/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 148, 149, 71, 91],⟨areaIndex (2,4,7),true,(16153/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 12, 149, 150, 155, 148, 147],⟨areaIndex (3,4,7),true,(130291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[139, 145, 146, 148, 10, 9, 7],⟨areaIndex (1,2,8),true,(336189/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[165, 4, 146],⟨areaIndex (0,4,5),true,(393281/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 152, 1, 153, 6],⟨areaIndex (1,2,7),true,(24539/250000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 152, 1, 158, 144],⟨areaIndex (0,3,5),true,(397427/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 149, 2, 12, 145],⟨areaIndex (0,5,8),true,(207329/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(207329/1000000)⟩, ⟨areaIndex (0,3,5),true,(397427/1000000)⟩, ⟨areaIndex (1,2,7),true,(24539/250000)⟩,
   ⟨areaIndex (0,4,5),true,(393281/1000000)⟩, ⟨areaIndex (1,2,8),true,(336189/1000000)⟩, ⟨areaIndex (3,4,7),true,(130291/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(16153/125000)⟩, ⟨areaIndex (2,3,7),true,(30981/250000)⟩, ⟨areaIndex (0,5,8),true,(207281/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(616977/1000000)⟩, ⟨areaIndex (1,3,8),true,(240223/1000000)⟩, ⟨areaIndex (0,2,5),true,(393167/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 7,[156, 10, 155, 164, 13, 163, 148],⟨areaIndex (5,7,8),true,(18271/100000)⟩⟩, .regular ⟨.polynomial 19,[166, 157, 6, 13, 164, 79, 131],⟨areaIndex (1,4,7),true,(44377/250000)⟩⟩,
   .regular ⟨.polynomial 8,[171, 2, 152],⟨areaIndex (0,4,5),true,(393329/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 166, 10],⟨areaIndex (1,2,3),true,(7877/25000)⟩⟩,
   .regular ⟨.polynomial 20,[6, 2, 10],⟨areaIndex (1,2,4),true,(50611/125000)⟩⟩, .regular ⟨.polynomial 10,[161, 160, 4],⟨areaIndex (2,5,8),true,(36871/100000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(7877/25000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(393329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[157, 158, 8, 177, 182, 173, 172],⟨areaIndex (1,3,8),true,(60059/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[158, 159, 9, 178, 1, 155],⟨areaIndex (2,5,8),false,(308479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[156, 160, 4, 108, 2, 7],⟨areaIndex (0,5,8),true,(20737/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[1, 10, 166, 167, 171, 139],⟨areaIndex (2,3,7),true,(15491/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(15491/125000)⟩, ⟨areaIndex (0,5,8),true,(20737/100000)⟩, ⟨areaIndex (2,5,8),false,(308479/500000)⟩,
   ⟨areaIndex (1,3,8),true,(60059/250000)⟩, ⟨areaIndex (0,2,5),true,(393329/1000000)⟩, ⟨areaIndex (1,2,5),true,(7877/25000)⟩,
   ⟨areaIndex (2,5,8),true,(36871/100000)⟩, ⟨areaIndex (1,2,4),true,(50611/125000)⟩, ⟨areaIndex (1,2,3),true,(7877/25000)⟩,
   ⟨areaIndex (0,4,5),true,(393329/1000000)⟩, ⟨areaIndex (1,4,7),true,(44377/250000)⟩, ⟨areaIndex (5,7,8),true,(18271/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 11, 167, 168, 90, 110],⟨areaIndex (2,4,7),true,(32307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[3, 12, 168, 169, 174, 167, 166],⟨areaIndex (3,4,7),true,(130293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[158, 164, 165, 167, 10, 9, 7],⟨areaIndex (1,2,8),true,(336281/1000000)⟩⟩, .regular ⟨.polynomial 15,[184, 4, 165],⟨areaIndex (0,4,5),true,(39337/100000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 171, 1, 172, 6],⟨areaIndex (1,2,7),true,(19637/200000)⟩⟩, .regular ⟨.polynomial 24,[189, 73, 18, 175, 147],⟨areaIndex (0,3,9),true,(205929/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 172, 2, 178, 164],⟨areaIndex (0,3,5),true,(397541/1000000)⟩⟩, .regular ⟨.polynomial 18,[11, 169, 3, 13, 165],⟨areaIndex (0,5,8),true,(207387/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[176, 11, 175, 184, 14, 183, 168],⟨areaIndex (5,7,8),true,(182713/1000000)⟩⟩, .regular ⟨.polynomial 19,[186, 177, 7, 14, 184, 99, 151],⟨areaIndex (1,4,7),true,(44381/250000)⟩⟩,
   .regular ⟨.polynomial 8,[191, 2, 172],⟨areaIndex (0,4,5),true,(393387/1000000)⟩⟩, .regular ⟨.polynomial 9,[6, 186, 11],⟨areaIndex (1,2,3),true,(315113/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(315113/1000000)⟩, ⟨areaIndex (0,4,5),true,(393387/1000000)⟩, ⟨areaIndex (1,4,7),true,(44381/250000)⟩,
   ⟨areaIndex (5,7,8),true,(182713/1000000)⟩, ⟨areaIndex (0,5,8),true,(207387/1000000)⟩, ⟨areaIndex (0,3,5),true,(397541/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(205929/1000000)⟩, ⟨areaIndex (1,2,7),true,(19637/200000)⟩, ⟨areaIndex (0,4,5),true,(39337/100000)⟩,
   ⟨areaIndex (1,2,8),true,(336281/1000000)⟩, ⟨areaIndex (3,4,7),true,(130293/1000000)⟩, ⟨areaIndex (2,4,7),true,(32307/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 20,[7, 2, 11],⟨areaIndex (1,2,4),true,(404937/1000000)⟩⟩, .regular ⟨.polynomial 10,[181, 180, 4],⟨areaIndex (2,5,8),true,(368713/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[2],⟨areaIndex (1,2,5),true,(315113/1000000)⟩⟩, .regular ⟨.polynomial 12,[4],⟨areaIndex (0,2,5),true,(393387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[177, 178, 8, 197, 202, 193, 192],⟨areaIndex (1,3,8),true,(3003/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[178, 179, 9, 198, 1, 175],⟨areaIndex (2,5,8),false,(616951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[179, 180, 10, 199, 12, 182, 86],⟨areaIndex (3,8,9),true,(8047/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[177, 181, 5, 129, 3, 8],⟨areaIndex (0,5,8),true,(103701/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[2, 11, 187, 188, 192, 160],⟨areaIndex (2,3,7),true,(12393/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[3, 12, 188, 189, 163, 184],⟨areaIndex (3,5,7),false,(489613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 13, 189, 190, 192, 90, 3],⟨areaIndex (3,7,9),true,(7877/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[179, 185, 186, 188, 11, 10, 8],⟨areaIndex (1,2,8),true,(168159/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(168159/500000)⟩, ⟨areaIndex (3,7,9),true,(7877/62500)⟩, ⟨areaIndex (3,5,7),false,(489613/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12393/100000)⟩, ⟨areaIndex (0,5,8),true,(103701/500000)⟩, ⟨areaIndex (3,8,9),true,(8047/62500)⟩,
   ⟨areaIndex (2,5,8),false,(616951/1000000)⟩, ⟨areaIndex (1,3,8),true,(3003/12500)⟩, ⟨areaIndex (0,2,5),true,(393387/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(315113/1000000)⟩, ⟨areaIndex (2,5,8),true,(368713/1000000)⟩, ⟨areaIndex (1,2,4),true,(404937/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 15,[205, 4, 186],⟨areaIndex (0,4,5),true,(196701/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 192, 1, 193, 7],⟨areaIndex (1,2,7),true,(98197/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 94, 19, 196, 168],⟨areaIndex (0,3,9),true,(25743/125000)⟩⟩, .regular ⟨.polynomial 25,[203, 4, 202, 95, 5],⟨areaIndex (1,3,9),true,(41701/200000)⟩⟩,
   .regular ⟨.polynomial 18,[12, 190, 3, 14, 186],⟨areaIndex (0,5,8),true,(12963/62500)⟩⟩, .regular ⟨.polynomial 7,[197, 12, 196, 205, 15, 204, 189],⟨areaIndex (5,7,8),true,(91357/500000)⟩⟩,
   .regular ⟨.polynomial 8,[211, 1, 192],⟨areaIndex (0,4,5),true,(6147/15625)⟩⟩, .regular ⟨.polynomial 9,[5, 206, 10],⟨areaIndex (1,2,3),true,(315127/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[200, 199, 2],⟨areaIndex (2,5,8),true,(184357/500000)⟩⟩, .regular ⟨.polynomial 11,[1],⟨areaIndex (1,2,5),true,(315127/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[3],⟨areaIndex (0,2,5),true,(6147/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[196, 197, 6, 216, 0, 193],⟨areaIndex (2,5,8),false,(154237/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(154237/250000)⟩, ⟨areaIndex (0,2,5),true,(6147/15625)⟩, ⟨areaIndex (1,2,5),true,(315127/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(184357/500000)⟩, ⟨areaIndex (1,2,3),true,(315127/1000000)⟩, ⟨areaIndex (0,4,5),true,(6147/15625)⟩,
   ⟨areaIndex (5,7,8),true,(91357/500000)⟩, ⟨areaIndex (0,5,8),true,(12963/62500)⟩, ⟨areaIndex (1,3,9),true,(41701/200000)⟩,
   ⟨areaIndex (0,3,9),true,(25743/125000)⟩, ⟨areaIndex (1,2,7),true,(98197/1000000)⟩, ⟨areaIndex (0,4,5),true,(196701/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[194, 198, 3, 146, 1, 5],⟨areaIndex (0,5,8),true,(103707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 7, 204, 205, 3, 13],⟨areaIndex (1,2,7),true,(491/5000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(491/5000)⟩, ⟨areaIndex (0,5,8),true,(103707/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(6147/15625)⟩,
   ⟨areaIndex (0,3,9),true,(25743/125000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(103707/500000)⟩,
   ⟨areaIndex (1,2,7),true,(491/5000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(41701/200000)⟩, ⟨areaIndex (2,3,4),false,(297811/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,8),false,(112721/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmppmmStage1
