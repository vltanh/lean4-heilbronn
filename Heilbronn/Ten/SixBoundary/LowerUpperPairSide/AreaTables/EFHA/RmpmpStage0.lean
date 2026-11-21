module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage EF_HA/rmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(69567/100000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,5,8) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(279/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩]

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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,3,4,5,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 4 2 3 5 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 3 4 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 8 0 1 3 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 3 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 4 7 0 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,4,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (0,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 4 3 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 8 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,5,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (0,3,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,5) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,5,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨3,0,5,7,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨4,0,2,3,7⟩

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 4 3 5 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 23, 10],⟨areaIndex (0,3,8),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 0,[6, 26, 24],⟨areaIndex (3,5,8),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[29, 25, 28, 26, 6],⟨areaIndex (0,3,8),true,(116623/1000000)⟩⟩, .regular ⟨.polynomial 2,[32, 13, 0, 20, 8],⟨areaIndex (2,3,8),true,(20609/125000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 13, 0, 15, 2],⟨areaIndex (2,3,7),true,(115071/1000000)⟩⟩, .regular ⟨.polynomial 4,[35, 22, 31, 26, 8],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 16, 32, 21, 7],⟨areaIndex (0,5,8),true,(10453/100000)⟩⟩, .regular ⟨.polynomial 6,[28, 17, 25, 22, 8],⟨areaIndex (1,5,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[32, 18, 1, 20, 7],⟨areaIndex (4,5,8),true,(13557/125000)⟩⟩, .regular ⟨.polynomial 8,[26, 33, 19, 37, 24, 36, 13],⟨areaIndex (2,3,8),true,(46021/250000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 25, 22, 4, 34, 27, 10],⟨areaIndex (0,3,8),true,(71951/500000)⟩⟩, .regular ⟨.polynomial 10,[42, 26, 37, 30, 41, 1, 14],⟨areaIndex (0,2,8),true,(96669/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(96669/1000000)⟩, ⟨areaIndex (0,3,8),true,(71951/500000)⟩, ⟨areaIndex (2,3,8),true,(46021/250000)⟩,
   ⟨areaIndex (4,5,8),true,(13557/125000)⟩, ⟨areaIndex (1,5,8),true,(93731/1000000)⟩, ⟨areaIndex (0,5,8),true,(10453/100000)⟩,
   ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (2,3,7),true,(115071/1000000)⟩, ⟨areaIndex (2,3,8),true,(20609/125000)⟩,
   ⟨areaIndex (0,3,8),true,(116623/1000000)⟩, ⟨areaIndex (3,5,8),false,(694137/1000000)⟩, ⟨areaIndex (0,3,8),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40, 22, 36, 29, 0, 26, 17],⟨areaIndex (2,4,8),true,(71509/500000)⟩⟩, .regular ⟨.polynomial 12,[42, 21, 39, 29, 7, 26, 14],⟨areaIndex (0,4,7),true,(101571/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[45, 5, 32, 38, 44, 26, 19],⟨areaIndex (1,4,8),true,(121439/1000000)⟩⟩, .regular ⟨.polynomial 14,[44, 21, 32, 37, 9, 24, 20],⟨areaIndex (2,7,8),true,(111411/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[40, 9, 7],⟨areaIndex (0,4,5),true,(152993/500000)⟩⟩, .regular ⟨.polynomial 16,[12, 33, 30],⟨areaIndex (2,3,4),true,(301071/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 33, 9],⟨areaIndex (2,4,5),true,(172237/500000)⟩⟩, .regular ⟨.polynomial 18,[34, 3, 25],⟨areaIndex (2,5,7),true,(297411/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(152993/500000)⟩⟩, .regular ⟨.polynomial 20,[35],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(698929/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(327763/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(327763/500000)⟩, ⟨areaIndex (2,4,5),false,(698929/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(152993/500000)⟩, ⟨areaIndex (2,5,7),true,(297411/1000000)⟩, ⟨areaIndex (2,4,5),true,(172237/500000)⟩,
   ⟨areaIndex (2,3,4),true,(301071/1000000)⟩, ⟨areaIndex (0,4,5),true,(152993/500000)⟩, ⟨areaIndex (2,7,8),true,(111411/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(121439/1000000)⟩, ⟨areaIndex (0,4,7),true,(101571/1000000)⟩, ⟨areaIndex (2,4,8),true,(71509/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[28, 15, 17, 48, 53, 6, 41],⟨areaIndex (2,3,8),true,(295199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[27, 16, 17, 10, 45, 41, 5],⟨areaIndex (2,7,8),true,(60579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[2, 39, 42, 21, 14, 15, 50],⟨areaIndex (0,7,8),true,(50371/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[5, 37, 42, 2, 6, 53],⟨areaIndex (0,5,8),true,(165283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[6, 38, 43, 3, 6],⟨areaIndex (3,5,8),false,(518801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[7, 39, 44, 4, 10, 43],⟨areaIndex (4,5,8),true,(57749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,8), 7,0,3, false⟩,[1, 36, 39, 41, 56, 19],⟨areaIndex (0,3,7),true,(150201/1000000)⟩⟩, .regular ⟨.polynomial 22,[4, 40],⟨areaIndex (0,3,5),true,(43787/62500)⟩⟩,
   .regular ⟨.polynomial 23,[6, 41],⟨areaIndex (2,3,5),true,(45063/62500)⟩⟩, .regular ⟨.polynomial 24,[2, 19, 46],⟨areaIndex (0,3,4),true,(86193/250000)⟩⟩,
   .regular ⟨.polynomial 0,[39, 6, 44],⟨areaIndex (0,3,8),false,(217927/500000)⟩⟩, .regular ⟨.polynomial 25,[22, 50, 5],⟨areaIndex (2,4,5),true,(87879/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(87879/250000)⟩, ⟨areaIndex (0,3,8),false,(217927/500000)⟩, ⟨areaIndex (0,3,4),true,(86193/250000)⟩,
   ⟨areaIndex (2,3,5),true,(45063/62500)⟩, ⟨areaIndex (0,3,5),true,(43787/62500)⟩, ⟨areaIndex (0,3,7),true,(150201/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(57749/500000)⟩, ⟨areaIndex (3,5,8),false,(518801/1000000)⟩, ⟨areaIndex (0,5,8),true,(165283/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(50371/500000)⟩, ⟨areaIndex (2,7,8),true,(60579/500000)⟩, ⟨areaIndex (2,3,8),true,(295199/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 3,[3, 45, 11, 47, 7],⟨areaIndex (2,3,7),true,(45541/250000)⟩⟩, .regular ⟨.polynomial 5,[16, 47, 5, 52, 15],⟨areaIndex (0,5,8),true,(165959/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[62, 48, 0, 50, 3],⟨areaIndex (4,5,8),true,(33153/200000)⟩⟩, .regular ⟨.polynomial 26,[50, 26, 48, 3, 49, 55, 15],⟨areaIndex (5,7,8),true,(109741/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[5, 17, 6, 55, 64, 7, 52],⟨areaIndex (0,2,5),false,(23019/31250)⟩⟩, .regular ⟨.polynomial 9,[7, 56, 53, 20, 65, 8, 18],⟨areaIndex (0,3,8),true,(263957/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[71, 50, 10, 58, 21, 55, 20],⟨areaIndex (0,4,7),true,(63397/500000)⟩⟩, .regular ⟨.polynomial 27,[72, 4, 10, 67, 22, 55, 48],⟨areaIndex (2,4,8),true,(108251/500000)⟩⟩,
   .regular ⟨.polynomial 14,[73, 4, 11, 17, 23, 53, 49],⟨areaIndex (2,7,8),true,(143539/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 7, 55],⟨areaIndex (0,3,5),true,(177229/250000)⟩⟩,
   .regular ⟨.polynomial 15,[70, 8, 7],⟨areaIndex (0,4,5),true,(106181/250000)⟩⟩, .regular ⟨.polynomial 16,[10, 63, 60],⟨areaIndex (2,3,4),true,(92041/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(92041/250000)⟩, ⟨areaIndex (0,4,5),true,(106181/250000)⟩, ⟨areaIndex (0,3,5),true,(177229/250000)⟩,
   ⟨areaIndex (2,7,8),true,(143539/1000000)⟩, ⟨areaIndex (2,4,8),true,(108251/500000)⟩, ⟨areaIndex (0,4,7),true,(63397/500000)⟩,
   ⟨areaIndex (0,3,8),true,(263957/1000000)⟩, ⟨areaIndex (0,2,5),false,(23019/31250)⟩, ⟨areaIndex (5,7,8),true,(109741/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(33153/200000)⟩, ⟨areaIndex (0,5,8),true,(165959/1000000)⟩, ⟨areaIndex (2,3,7),true,(45541/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 17,[4, 63, 9],⟨areaIndex (2,4,5),true,(475267/1000000)⟩⟩, .regular ⟨.polynomial 29,[60, 58, 9],⟨areaIndex (3,5,8),true,(295741/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (0,2,5),true,(106181/250000)⟩⟩, .regular ⟨.polynomial 19,[10],⟨areaIndex (0,4,5),false,(23019/31250)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (3,4,5),false,(17437/62500)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,4,5),false,(157959/250000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(524733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[3, 16, 17, 79, 84, 7, 22],⟨areaIndex (2,3,8),true,(40391/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 69, 72, 19, 5, 10, 9],⟨areaIndex (0,5,7),true,(118773/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[35, 7, 72, 1, 6, 11],⟨areaIndex (0,5,8),true,(26397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[4, 19, 73, 14, 3, 5],⟨areaIndex (3,4,8),false,(181647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,5, true⟩,[5, 20, 74, 15, 37, 73],⟨areaIndex (3,5,8),false,(224511/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(224511/500000)⟩, ⟨areaIndex (3,4,8),false,(181647/500000)⟩, ⟨areaIndex (0,5,8),true,(26397/125000)⟩,
   ⟨areaIndex (0,5,7),true,(118773/250000)⟩, ⟨areaIndex (2,3,8),true,(40391/125000)⟩, ⟨areaIndex (2,3,4),false,(524733/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(157959/250000)⟩, ⟨areaIndex (3,4,5),false,(17437/62500)⟩, ⟨areaIndex (0,4,5),false,(23019/31250)⟩,
   ⟨areaIndex (0,2,5),true,(106181/250000)⟩, ⟨areaIndex (3,5,8),true,(295741/1000000)⟩, ⟨areaIndex (2,4,5),true,(475267/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,8), 7,5,8, false⟩,[1, 67, 69, 73, 10, 21],⟨areaIndex (5,7,8),true,(118141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,8), 7,0,3, false⟩,[1, 0, 70, 72, 15, 19],⟨areaIndex (0,3,7),true,(100749/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 71],⟨areaIndex (2,3,5),true,(743389/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 20, 76],⟨areaIndex (0,3,4),true,(105323/250000)⟩⟩,
   .regular ⟨.polynomial 30,[69, 7, 75],⟨areaIndex (0,3,7),false,(62409/200000)⟩⟩, .regular ⟨.polynomial 0,[23, 7, 15],⟨areaIndex (0,3,5),true,(385437/500000)⟩⟩,
   .regular ⟨.polynomial 0,[71, 8, 16],⟨areaIndex (0,3,8),false,(18661/50000)⟩⟩, .regular ⟨.polynomial 0,[72, 25, 9],⟨areaIndex (3,5,8),false,(101251/250000)⟩⟩,
   .regular ⟨.polynomial 31,[92, 10, 29],⟨areaIndex (0,4,5),true,(469941/1000000)⟩⟩, .regular ⟨.polynomial 32,[1, 80, 78],⟨areaIndex (5,7,8),false,(54751/250000)⟩⟩,
   .regular ⟨.polynomial 33,[99, 1, 19, 6, 75],⟨areaIndex (0,2,4),true,(163057/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 80, 29, 82, 6],⟨areaIndex (3,5,8),true,(154207/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(154207/500000)⟩, ⟨areaIndex (0,2,4),true,(163057/500000)⟩, ⟨areaIndex (5,7,8),false,(54751/250000)⟩,
   ⟨areaIndex (0,4,5),true,(469941/1000000)⟩, ⟨areaIndex (3,5,8),false,(101251/250000)⟩, ⟨areaIndex (0,3,8),false,(18661/50000)⟩,
   ⟨areaIndex (0,3,5),true,(385437/500000)⟩, ⟨areaIndex (0,3,7),false,(62409/200000)⟩, ⟨areaIndex (0,3,4),true,(105323/250000)⟩,
   ⟨areaIndex (2,3,5),true,(743389/1000000)⟩, ⟨areaIndex (0,3,7),true,(100749/500000)⟩, ⟨areaIndex (5,7,8),true,(118141/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 35,[1, 85, 8, 88, 17],⟨areaIndex (0,4,7),true,(26493/200000)⟩⟩, .regular ⟨.polynomial 36,[84, 97, 82, 4, 1, 0, 3],⟨areaIndex (0,3,4),true,(425597/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 20, 86, 23, 98, 11, 89],⟨areaIndex (0,3,4),false,(64759/125000)⟩⟩, .regular ⟨.polynomial 9,[8, 21, 1, 90, 87, 24, 12],⟨areaIndex (0,4,8),false,(104569/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 91, 88, 25, 100, 13, 22],⟨areaIndex (0,3,8),true,(44951/125000)⟩⟩, .regular ⟨.polynomial 37,[0, 1, 89],⟨areaIndex (0,3,4),true,(534039/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(534039/1000000)⟩, ⟨areaIndex (0,3,8),true,(44951/125000)⟩, ⟨areaIndex (0,4,8),false,(104569/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(64759/125000)⟩, ⟨areaIndex (0,3,4),true,(425597/1000000)⟩, ⟨areaIndex (0,4,7),true,(26493/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,3,4)) (low := (534039/1000000))
    (high := (64759/125000)) hb7
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmpmpStage0
