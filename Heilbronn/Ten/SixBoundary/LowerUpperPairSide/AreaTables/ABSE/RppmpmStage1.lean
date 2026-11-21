module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rppmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((96917/250000),(168467/200000)), ((75939/500000),(589857/1000000)), ((93/250),(440339/500000)), ((88717/200000),(907/1000)), ((75939/500000),(440339/500000)), ((545333/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((75939/500000),(40127/62500)), ((127601/1000000),(141839/200000)), ((299903/1000000),(907/1000)), ((13013/100000),(768033/1000000)), ((112577/200000),(1)), ((127601/1000000),(289019/500000))]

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
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(105378767/125000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,9),false,(330512719339/500000000000)⟩,
   ⟨areaIndex (1,3,7),false,(137623663577/200000000000)⟩, ⟨areaIndex (1,3,5),false,(492937673/500000000)⟩, ⟨areaIndex (0,3,9),false,(779399/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(89928404287/100000000000)⟩, ⟨areaIndex (0,1,9),false,(401097050117/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (105378767/125000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (330512719339/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,7) true false
      [((1),[9]), ((-1),[1, 9]), ((-1),[3, 8]), ((1),[1, 3])] (137623663577/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492937673/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (779399/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (89928404287/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (401097050117/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,1,5,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 1 2 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 0 2 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 5 0 3 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 9 0 1 3 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,1,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,2,7,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[(3,7,9),(1,3,7)]), ((-1023/1000),[(3,7,9)]), ((-1023/1000),[(1,3,9)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 7) (sg := false) (by decide) (by decide +kernel)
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

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation16 : Relation := .fan (0,2,9) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,3,9) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 2 3 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 9 0 1 3 5

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,5,9) 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 1 3 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 9 1 3 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[36, 27, 34, 31, 6],⟨areaIndex (0,3,7),true,(130387/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 17, 37, 25, 7],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 24, 1, 25, 11],⟨areaIndex (3,5,7),true,(132241/1000000)⟩⟩, .regular ⟨.polynomial 3,[41, 16, 2, 24, 6],⟨areaIndex (0,3,8),true,(13927/125000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 17, 25, 1, 7],⟨areaIndex (3,5,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 44, 20, 43, 22, 42, 6],⟨areaIndex (0,1,7),true,(10647/100000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 28, 21, 44, 35, 4, 10],⟨areaIndex (0,2,7),true,(101733/1000000)⟩⟩, .regular ⟨.polynomial 7,[19, 42, 34, 25, 38, 22, 7],⟨areaIndex (0,3,7),true,(34529/250000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 41, 0, 32, 2, 24, 17],⟨areaIndex (2,7,9),true,(114241/1000000)⟩⟩, .regular ⟨.polynomial 9,[18, 3, 1],⟨areaIndex (1,3,7),false,(635893/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 6, 31],⟨areaIndex (0,1,8),false,(676063/1000000)⟩⟩, .regular ⟨.polynomial 11,[4, 38, 2],⟨areaIndex (0,2,9),true,(154487/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(154487/500000)⟩, ⟨areaIndex (0,1,8),false,(676063/1000000)⟩, ⟨areaIndex (1,3,7),false,(635893/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(114241/1000000)⟩, ⟨areaIndex (0,3,7),true,(34529/250000)⟩, ⟨areaIndex (0,2,7),true,(101733/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10647/100000)⟩, ⟨areaIndex (3,5,8),true,(111667/1000000)⟩, ⟨areaIndex (0,3,8),true,(13927/125000)⟩,
   ⟨areaIndex (3,5,7),true,(132241/1000000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),true,(130387/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [24, 2] ⟨areaIndex (1,3,9),true,(52787/500000)⟩, .regular ⟨.polynomial 13,[11],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 14,[28],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 15,[34],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[25, 38, 8, 10, 4, 40, 32],⟨areaIndex (2,7,9),true,(40359/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,5, false⟩,[6, 37, 45, 11, 49, 40, 12],⟨areaIndex (3,5,7),true,(89307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,1,3, true⟩,[24, 1, 45, 11, 27, 16, 5],⟨areaIndex (1,3,7),false,(150953/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[0, 32, 39, 40, 57, 11],⟨areaIndex (0,3,8),true,(128163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[5, 2, 35, 37, 59, 58, 57],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩, .regular ⟨.polynomial 16,[14, 48, 4],⟨areaIndex (0,2,9),true,(356169/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 48, 33],⟨areaIndex (0,3,9),true,(314163/1000000)⟩⟩, .regular ⟨.polynomial 18,[58, 37, 53, 41, 7],⟨areaIndex (0,3,5),true,(101513/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(101513/1000000)⟩, ⟨areaIndex (0,3,9),true,(314163/1000000)⟩, ⟨areaIndex (0,2,9),true,(356169/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (0,3,8),true,(128163/1000000)⟩, ⟨areaIndex (1,3,7),false,(150953/250000)⟩,
   ⟨areaIndex (3,5,7),true,(89307/500000)⟩, ⟨areaIndex (2,7,9),true,(40359/250000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,3,9),true,(52787/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 19,[40, 3, 1, 49, 2, 46, 31],⟨areaIndex (1,7,9),true,(7949/50000)⟩⟩, .regular ⟨.polynomial 7,[37, 60, 52, 43, 2, 40, 25],⟨areaIndex (0,3,7),true,(28399/200000)⟩⟩,
   .regular ⟨.polynomial 20,[49, 53, 2, 1, 63, 38, 35],⟨areaIndex (5,7,9),true,(121101/1000000)⟩⟩, .regular ⟨.polynomial 9,[36, 6, 1],⟨areaIndex (1,3,7),false,(29193/50000)⟩⟩,
   .support 12 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [40, 0] ⟨areaIndex (1,3,9),true,(23953/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[38, 51, 3, 8, 7, 53, 45],⟨areaIndex (2,7,9),true,(176391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, false⟩,[38, 5, 57, 9, 35, 32],⟨areaIndex (3,7,9),false,(307723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 44, 51, 52, 69, 5],⟨areaIndex (0,3,8),true,(133161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[1, 42, 43, 45, 30, 57, 56],⟨areaIndex (1,2,8),true,(94883/1000000)⟩⟩, .regular ⟨.polynomial 16,[26, 60, 3],⟨areaIndex (0,2,9),true,(92781/250000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 60, 45],⟨areaIndex (0,3,9),true,(319161/1000000)⟩⟩, .regular ⟨.polynomial 21,[50, 5, 8],⟨areaIndex (2,5,9),true,(97623/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(97623/250000)⟩, ⟨areaIndex (0,3,9),true,(319161/1000000)⟩, ⟨areaIndex (0,2,9),true,(92781/250000)⟩,
   ⟨areaIndex (1,2,8),true,(94883/1000000)⟩, ⟨areaIndex (0,3,8),true,(133161/1000000)⟩, ⟨areaIndex (3,7,9),false,(307723/500000)⟩,
   ⟨areaIndex (2,7,9),true,(176391/1000000)⟩, ⟨areaIndex (1,3,9),true,(23953/200000)⟩, ⟨areaIndex (1,3,7),false,(29193/50000)⟩,
   ⟨areaIndex (5,7,9),true,(121101/1000000)⟩, ⟨areaIndex (0,3,7),true,(28399/200000)⟩, ⟨areaIndex (1,7,9),true,(7949/50000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[48, 71, 63, 54, 1, 51, 36],⟨areaIndex (0,3,7),true,(71273/500000)⟩⟩, .regular ⟨.polynomial 22,[59, 1, 49, 23, 8, 52, 22],⟨areaIndex (1,7,9),true,(164839/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 65, 14, 0, 75, 50, 47],⟨areaIndex (5,7,9),true,(121777/1000000)⟩⟩, .regular ⟨.polynomial 9,[48, 18, 2],⟨areaIndex (1,3,7),false,(583309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[19, 67, 2],⟨areaIndex (0,1,9),true,(412463/1000000)⟩⟩, .support 12 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [53, 1] ⟨areaIndex (1,3,9),true,(23983/200000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[51, 64, 5, 21, 8, 66, 58],⟨areaIndex (2,7,9),true,(18113/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[3, 56, 63, 64, 81, 6],⟨areaIndex (0,3,8),true,(66687/500000)⟩⟩,
   .regular ⟨.polynomial 16,[37, 71, 1],⟨areaIndex (0,2,9),true,(375863/1000000)⟩⟩, .regular ⟨.polynomial 17,[1, 71, 56],⟨areaIndex (0,3,9),true,(159687/500000)⟩⟩,
   .regular ⟨.polynomial 21,[61, 3, 7],⟨areaIndex (2,5,9),true,(395907/1000000)⟩⟩, .regular ⟨.polynomial 24,[69, 73, 60, 6, 68, 74, 52],⟨areaIndex (1,7,8),true,(23401/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(23401/250000)⟩, ⟨areaIndex (2,5,9),true,(395907/1000000)⟩, ⟨areaIndex (0,3,9),true,(159687/500000)⟩,
   ⟨areaIndex (0,2,9),true,(375863/1000000)⟩, ⟨areaIndex (0,3,8),true,(66687/500000)⟩, ⟨areaIndex (2,7,9),true,(18113/100000)⟩,
   ⟨areaIndex (1,3,9),true,(23983/200000)⟩, ⟨areaIndex (0,1,9),true,(412463/1000000)⟩, ⟨areaIndex (1,3,7),false,(583309/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(121777/1000000)⟩, ⟨areaIndex (1,7,9),true,(164839/1000000)⟩, ⟨areaIndex (0,3,7),true,(71273/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 7,[60, 83, 75, 66, 2, 63, 48],⟨areaIndex (0,3,7),true,(142569/1000000)⟩⟩, .regular ⟨.polynomial 22,[71, 2, 61, 35, 7, 64, 34],⟨areaIndex (1,7,9),true,(4163/25000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 77, 26, 0, 87, 62, 59],⟨areaIndex (5,7,9),true,(121971/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 30, 2],⟨areaIndex (1,3,7),false,(291643/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 79, 2],⟨areaIndex (0,1,9),true,(6471/15625)⟩⟩, .regular ⟨.polynomial 25,[74, 5, 66],⟨areaIndex (1,3,7),true,(69901/250000)⟩⟩,
   .support 12 ⟨areaIndex (3,7,9), areaIndex (1,3,7), areaIndex (1,3,9), (1023/1000)⟩ [66, 2] ⟨areaIndex (1,3,9),true,(59961/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[64, 1, 6, 34, 10, 79, 71],⟨areaIndex (2,7,9),true,(7313/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[4, 69, 8, 77, 94, 7],⟨areaIndex (0,3,8),true,(133383/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 83, 68],⟨areaIndex (0,3,9),true,(319383/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[73, 2, 7],⟨areaIndex (2,5,9),true,(99449/250000)⟩⟩, .regular ⟨.polynomial 24,[5, 85, 72, 6, 80, 86, 64],⟨areaIndex (1,7,8),true,(23469/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(23469/250000)⟩, ⟨areaIndex (2,5,9),true,(99449/250000)⟩, ⟨areaIndex (0,3,9),true,(319383/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(133383/1000000)⟩, ⟨areaIndex (2,7,9),true,(7313/40000)⟩, ⟨areaIndex (1,3,9),true,(59961/500000)⟩,
   ⟨areaIndex (1,3,7),true,(69901/250000)⟩, ⟨areaIndex (0,1,9),true,(6471/15625)⟩, ⟨areaIndex (1,3,7),false,(291643/500000)⟩,
   ⟨areaIndex (5,7,9),true,(121971/1000000)⟩, ⟨areaIndex (1,7,9),true,(4163/25000)⟩, ⟨areaIndex (0,3,7),true,(142569/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 6,[95, 6, 75, 98, 89, 58, 64],⟨areaIndex (0,2,7),true,(10179/100000)⟩⟩, .regular ⟨.polynomial 7,[73, 96, 88, 79, 3, 76, 61],⟨areaIndex (0,3,7),true,(14257/100000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 3, 74, 48, 7, 77, 47],⟨areaIndex (1,7,9),true,(167367/1000000)⟩⟩, .regular ⟨.polynomial 20,[86, 90, 39, 0, 100, 75, 72],⟨areaIndex (5,7,9),true,(30517/250000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 43, 2],⟨areaIndex (1,3,7),false,(116657/200000)⟩⟩, .regular ⟨.polynomial 23,[44, 92, 2],⟨areaIndex (0,1,9),true,(414991/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[5, 93, 10],⟨areaIndex (0,2,9),true,(75523/200000)⟩⟩, .regular ⟨.polynomial 25,[88, 7, 80],⟨areaIndex (1,3,7),true,(69969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[77, 0, 6, 47, 1, 92, 84],⟨areaIndex (2,7,9),true,(18347/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,7), 8,0,3, true⟩,[4, 82, 9, 90, 107, 7],⟨areaIndex (0,3,8),true,(16673/125000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 96, 81],⟨areaIndex (0,3,9),true,(39923/125000)⟩⟩, .regular ⟨.polynomial 21,[86, 2, 7],⟨areaIndex (2,5,9),true,(199269/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(199269/500000)⟩, ⟨areaIndex (0,3,9),true,(39923/125000)⟩, ⟨areaIndex (0,3,8),true,(16673/125000)⟩,
   ⟨areaIndex (2,7,9),true,(18347/100000)⟩, ⟨areaIndex (1,3,7),true,(69969/250000)⟩, ⟨areaIndex (0,2,9),true,(75523/200000)⟩,
   ⟨areaIndex (0,1,9),true,(414991/1000000)⟩, ⟨areaIndex (1,3,7),false,(116657/200000)⟩, ⟨areaIndex (5,7,9),true,(30517/250000)⟩,
   ⟨areaIndex (1,7,9),true,(167367/1000000)⟩, ⟨areaIndex (0,3,7),true,(14257/100000)⟩, ⟨areaIndex (0,2,7),true,(10179/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[4, 98, 85, 6, 93, 99, 77],⟨areaIndex (1,7,8),true,(9401/100000)⟩⟩, .regular ⟨.polynomial 6,[108, 5, 88, 111, 102, 71, 77],⟨areaIndex (0,2,7),true,(12727/125000)⟩⟩,
   .regular ⟨.polynomial 7,[86, 109, 101, 92, 3, 89, 74],⟨areaIndex (0,3,7),true,(142571/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 3, 87, 61, 20, 90, 60],⟨areaIndex (1,7,9),true,(33543/200000)⟩⟩,
   .regular ⟨.polynomial 20,[99, 103, 52, 0, 113, 88, 85],⟨areaIndex (5,7,9),true,(30527/250000)⟩⟩, .regular ⟨.polynomial 23,[56, 104, 1],⟨areaIndex (0,1,9),true,(415339/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 105, 9],⟨areaIndex (0,2,9),true,(189143/500000)⟩⟩, .regular ⟨.polynomial 25,[100, 6, 92],⟨areaIndex (1,3,7),true,(28001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[89, 0, 5, 59, 1, 104, 96],⟨areaIndex (2,7,9),true,(91863/500000)⟩⟩, .regular ⟨.polynomial 21,[96, 0, 4],⟨areaIndex (2,5,9),true,(199417/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 108, 95, 4, 103, 109, 87],⟨areaIndex (1,7,8),true,(94067/1000000)⟩⟩, .regular ⟨.polynomial 6,[118, 3, 98, 121, 112, 81, 87],⟨areaIndex (0,2,7),true,(101829/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(101829/1000000)⟩, ⟨areaIndex (1,7,8),true,(94067/1000000)⟩, ⟨areaIndex (2,5,9),true,(199417/500000)⟩,
   ⟨areaIndex (2,7,9),true,(91863/500000)⟩, ⟨areaIndex (1,3,7),true,(28001/100000)⟩, ⟨areaIndex (0,2,9),true,(189143/500000)⟩,
   ⟨areaIndex (0,1,9),true,(415339/1000000)⟩, ⟨areaIndex (5,7,9),true,(30527/250000)⟩, ⟨areaIndex (1,7,9),true,(33543/200000)⟩,
   ⟨areaIndex (0,3,7),true,(142571/1000000)⟩, ⟨areaIndex (0,2,7),true,(12727/125000)⟩, ⟨areaIndex (1,7,8),true,(9401/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[4, 2, 96, 70, 29, 99, 69],⟨areaIndex (1,7,9),true,(33573/200000)⟩⟩, .regular ⟨.polynomial 20,[108, 112, 61, 0, 122, 97, 94],⟨areaIndex (5,7,9),true,(61063/500000)⟩⟩,
   .regular ⟨.polynomial 23,[65, 113, 1],⟨areaIndex (0,1,9),true,(415489/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 114, 6],⟨areaIndex (0,2,9),true,(75711/200000)⟩⟩,
   .regular ⟨.polynomial 25,[109, 5, 101],⟨areaIndex (1,3,7),true,(280067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[98, 0, 14, 68, 1, 113, 105],⟨areaIndex (2,7,9),true,(18383/100000)⟩⟩,
   .regular ⟨.polynomial 21,[105, 0, 4],⟨areaIndex (2,5,9),true,(99739/250000)⟩⟩, .regular ⟨.polynomial 24,[2, 117, 104, 4, 112, 118, 96],⟨areaIndex (1,7,8),true,(23523/250000)⟩⟩,
   .regular ⟨.polynomial 6,[127, 3, 107, 130, 121, 90, 96],⟨areaIndex (0,2,7),true,(50917/500000)⟩⟩, .regular ⟨.polynomial 22,[4, 2, 105, 79, 38, 108, 78],⟨areaIndex (1,7,9),true,(20991/125000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 121, 70, 0, 131, 106, 103],⟨areaIndex (5,7,9),true,(122133/1000000)⟩⟩, .regular ⟨.polynomial 23,[74, 122, 1],⟨areaIndex (0,1,9),true,(6493/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(6493/15625)⟩, ⟨areaIndex (5,7,9),true,(122133/1000000)⟩, ⟨areaIndex (1,7,9),true,(20991/125000)⟩,
   ⟨areaIndex (0,2,7),true,(50917/500000)⟩, ⟨areaIndex (1,7,8),true,(23523/250000)⟩, ⟨areaIndex (2,5,9),true,(99739/250000)⟩,
   ⟨areaIndex (2,7,9),true,(18383/100000)⟩, ⟨areaIndex (1,3,7),true,(280067/1000000)⟩, ⟨areaIndex (0,2,9),true,(75711/200000)⟩,
   ⟨areaIndex (0,1,9),true,(415489/1000000)⟩, ⟨areaIndex (5,7,9),true,(61063/500000)⟩, ⟨areaIndex (1,7,9),true,(33573/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[3, 123, 6],⟨areaIndex (0,2,9),true,(47333/125000)⟩⟩, .regular ⟨.polynomial 25,[118, 5, 110],⟨areaIndex (1,3,7),true,(70023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[107, 0, 23, 77, 1, 122, 114],⟨areaIndex (2,7,9),true,(183873/1000000)⟩⟩, .regular ⟨.polynomial 21,[114, 0, 4],⟨areaIndex (2,5,9),true,(199503/500000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 126, 113, 4, 121, 127, 105],⟨areaIndex (1,7,8),true,(94103/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 1, 113, 87, 46, 116, 86],⟨areaIndex (1,7,9),true,(83977/500000)⟩⟩,
   .regular ⟨.polynomial 23,[81, 129, 0],⟨areaIndex (0,1,9),true,(207789/500000)⟩⟩, .regular ⟨.polynomial 25,[124, 2, 116],⟨areaIndex (1,3,7),true,(280103/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 130, 117, 1, 125, 131, 109],⟨areaIndex (1,7,8),true,(94107/1000000)⟩⟩, .regular ⟨.polynomial 26,[84, 133, 0],⟨areaIndex (0,1,8),true,(341731/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(341731/1000000)⟩, ⟨areaIndex (1,7,8),true,(94107/1000000)⟩, ⟨areaIndex (1,3,7),true,(280103/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(207789/500000)⟩, ⟨areaIndex (1,7,9),true,(83977/500000)⟩, ⟨areaIndex (1,7,8),true,(94103/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(199503/500000)⟩, ⟨areaIndex (2,7,9),true,(183873/1000000)⟩, ⟨areaIndex (1,3,7),true,(70023/250000)⟩,
   ⟨areaIndex (0,2,9),true,(47333/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(341731/1000000)⟩, ⟨areaIndex (0,3,8),true,(16673/125000)⟩, ⟨areaIndex (1,2,8),true,(94883/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RppmpmStage1
