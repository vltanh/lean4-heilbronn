module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(252503/1000000)), ((21139/200000),(102653/200000)), ((133063/200000),(881577/1000000)), ((540067/1000000),(907/1000)), ((133063/200000),(881577/1000000)), ((5421/6250),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((368493/1000000),(788577/1000000)), ((73541/200000),(41787/62500)), ((242879/1000000),(602577/1000000)), ((71857/125000),(884413/1000000)), ((10151/12500),(1)), ((119863/1000000),(629127/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (0,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(111483345843/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(66937/200000)⟩,
   ⟨areaIndex (0,8,9),false,(15291/20000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,5,9),true,(6241413407/12500000000)⟩, ⟨areaIndex (0,5,8),true,(149335853303/1000000000000)⟩, ⟨areaIndex (0,5,7),true,(226570500501/1000000000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(81814716991/200000000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(68948490583/250000000000)⟩, ⟨areaIndex (0,2,5),true,(81814716991/200000000000)⟩, ⟨areaIndex (0,2,4),true,(133063/200000)⟩,
   ⟨areaIndex (0,2,3),true,(19971551213/50000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (111483345843/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (66937/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (15291/20000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (6241413407/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (149335853303/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (226570500501/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (81814716991/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (68948490583/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (81814716991/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (133063/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (19971551213/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 0 3 2 5 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 7 8 0 2 4 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,3,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (0,3,4) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,3,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 5 8 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 0 2 3 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (2,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,7,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,3,5) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,5,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (4,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,2,5,7)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,4,5,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def terms28 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .six 2 8 0 3 5 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,4,5,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 7],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 28, 14],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[7, 29, 25],⟨areaIndex (3,5,7),false,(560567/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 25, 15],⟨areaIndex (0,3,8),false,(318901/500000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 18, 33, 23, 6],⟨areaIndex (0,3,9),true,(188517/1000000)⟩⟩, .regular ⟨.polynomial 4,[38, 18, 32, 25, 10],⟨areaIndex (2,3,7),true,(199949/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 13, 29, 18, 3],⟨areaIndex (0,5,8),true,(6109/40000)⟩⟩, .regular ⟨.polynomial 6,[34, 17, 32, 20, 5],⟨areaIndex (3,4,7),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 7,[38, 15, 1, 25, 7],⟨areaIndex (2,5,8),true,(142183/1000000)⟩⟩, .regular ⟨.polynomial 8,[16, 42, 26, 37, 0, 36, 5],⟨areaIndex (2,5,7),true,(22521/125000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 17, 36, 27, 41, 18, 11],⟨areaIndex (0,7,8),true,(78247/500000)⟩⟩, .regular ⟨.polynomial 10,[38, 36, 3],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(144063/500000)⟩, ⟨areaIndex (0,7,8),true,(78247/500000)⟩, ⟨areaIndex (2,5,7),true,(22521/125000)⟩,
   ⟨areaIndex (2,5,8),true,(142183/1000000)⟩, ⟨areaIndex (3,4,7),true,(51063/500000)⟩, ⟨areaIndex (0,5,8),true,(6109/40000)⟩,
   ⟨areaIndex (2,3,7),true,(199949/1000000)⟩, ⟨areaIndex (0,3,9),true,(188517/1000000)⟩, ⟨areaIndex (0,3,8),false,(318901/500000)⟩,
   ⟨areaIndex (3,5,7),false,(560567/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 29, 23],⟨areaIndex (2,3,8),true,(385949/1000000)⟩⟩, .regular ⟨.polynomial 12,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 12,[34],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 13,[33],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,9, false⟩,[21, 29, 39, 43, 11, 37],⟨areaIndex (0,7,9),true,(101289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,4, false⟩,[22, 30, 40, 44, 49, 1, 35],⟨areaIndex (2,4,7),true,(6723/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[23, 31, 41, 45, 49, 4],⟨areaIndex (2,5,7),false,(98493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[22, 25, 2, 8, 7, 34, 33],⟨areaIndex (3,4,7),true,(23347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,5, true⟩,[6, 33, 10, 14, 51, 48],⟨areaIndex (0,5,7),true,(263691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[7, 33, 12, 8, 54, 26],⟨areaIndex (0,3,8),false,(152741/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[23, 32, 12, 4, 54, 53],⟨areaIndex (0,2,7),true,(46471/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[24, 33, 13, 5, 7, 8],⟨areaIndex (3,4,7),false,(243463/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(243463/1000000)⟩, ⟨areaIndex (0,2,7),true,(46471/250000)⟩, ⟨areaIndex (0,3,8),false,(152741/250000)⟩,
   ⟨areaIndex (0,5,7),true,(263691/1000000)⟩, ⟨areaIndex (3,4,7),true,(23347/200000)⟩, ⟨areaIndex (2,5,7),false,(98493/250000)⟩,
   ⟨areaIndex (2,4,7),true,(6723/62500)⟩, ⟨areaIndex (0,7,9),true,(101289/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(385949/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[24, 31, 32, 33, 56, 55, 1],⟨areaIndex (0,2,8),true,(303109/1000000)⟩⟩, .regular ⟨.polynomial 0,[14, 32],⟨areaIndex (0,3,5),true,(94543/125000)⟩⟩,
   .regular ⟨.polynomial 14,[53, 51, 6],⟨areaIndex (0,3,4),true,(60547/200000)⟩⟩, .regular ⟨.polynomial 1,[32, 54, 6],⟨areaIndex (3,5,7),false,(261723/500000)⟩⟩,
   .regular ⟨.polynomial 15,[59, 41, 2, 18, 14],⟨areaIndex (0,5,7),true,(11043/40000)⟩⟩, .regular ⟨.polynomial 5,[3, 36, 0, 41, 1],⟨areaIndex (0,5,8),true,(45857/250000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 37, 47, 43, 11],⟨areaIndex (3,7,8),true,(113059/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 38, 1, 48, 30],⟨areaIndex (2,5,8),true,(80717/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 65, 49, 6, 0, 59, 10],⟨areaIndex (2,5,7),true,(200503/1000000)⟩⟩, .regular ⟨.polynomial 17,[6, 40, 58, 45, 60, 42, 9],⟨areaIndex (0,5,8),true,(186691/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 41, 8, 51, 65, 3, 20],⟨areaIndex (0,7,8),true,(339/2000)⟩⟩, .regular ⟨.polynomial 19,[21, 3, 47],⟨areaIndex (2,3,8),false,(326283/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(326283/500000)⟩, ⟨areaIndex (0,7,8),true,(339/2000)⟩, ⟨areaIndex (0,5,8),true,(186691/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(200503/1000000)⟩, ⟨areaIndex (2,5,8),true,(80717/500000)⟩, ⟨areaIndex (3,7,8),true,(113059/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(45857/250000)⟩, ⟨areaIndex (0,5,7),true,(11043/40000)⟩, ⟨areaIndex (3,5,7),false,(261723/500000)⟩,
   ⟨areaIndex (0,3,4),true,(60547/200000)⟩, ⟨areaIndex (0,3,5),true,(94543/125000)⟩, ⟨areaIndex (0,2,8),true,(303109/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[48, 5, 43],⟨areaIndex (3,5,7),true,(299059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[42, 0, 8, 64, 70, 57],⟨areaIndex (2,3,7),true,(209053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,4, false⟩,[43, 1, 9, 65, 70, 22, 56],⟨areaIndex (2,4,7),true,(25941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[44, 2, 10, 66, 70, 25],⟨areaIndex (2,5,7),false,(363977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[45, 3, 11, 67, 44, 25],⟨areaIndex (4,5,7),false,(21861/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[27, 4, 8, 3, 27],⟨areaIndex (3,5,7),false,(124361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[6, 11, 59, 4, 73, 16, 8],⟨areaIndex (0,5,7),true,(306403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[44, 53, 10, 4, 75, 74],⟨areaIndex (0,2,7),true,(211503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 51, 13, 56, 18, 1],⟨areaIndex (0,5,8),true,(99343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 52, 53, 54, 77, 76, 1],⟨areaIndex (0,2,8),true,(161173/500000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 53],⟨areaIndex (0,3,5),true,(15387/20000)⟩⟩, .regular ⟨.polynomial 1,[52, 74, 4],⟨areaIndex (3,5,7),false,(240367/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(240367/500000)⟩, ⟨areaIndex (0,3,5),true,(15387/20000)⟩, ⟨areaIndex (0,2,8),true,(161173/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99343/500000)⟩, ⟨areaIndex (0,2,7),true,(211503/1000000)⟩, ⟨areaIndex (0,5,7),true,(306403/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(124361/250000)⟩, ⟨areaIndex (4,5,7),false,(21861/40000)⟩, ⟨areaIndex (2,5,7),false,(363977/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(25941/200000)⟩, ⟨areaIndex (2,3,7),true,(209053/1000000)⟩, ⟨areaIndex (3,5,7),true,(299059/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 2,[53, 3, 60],⟨areaIndex (0,3,8),false,(588451/1000000)⟩⟩, .regular ⟨.polynomial 21,[11, 16, 12],⟨areaIndex (2,3,5),true,(141723/200000)⟩⟩,
   .regular ⟨.polynomial 4,[83, 13, 77, 0, 55],⟨areaIndex (2,3,7),true,(210597/1000000)⟩⟩, .regular ⟨.polynomial 5,[4, 58, 8, 63, 3],⟨areaIndex (0,5,8),true,(52027/250000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 59, 69, 15, 12],⟨areaIndex (3,7,8),true,(65111/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 60, 70, 63, 13],⟨areaIndex (4,7,8),true,(26107/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 61, 2, 71, 53],⟨areaIndex (2,5,8),true,(88003/500000)⟩⟩, .regular ⟨.polynomial 8,[62, 88, 72, 8, 0, 82, 6],⟨areaIndex (2,5,7),true,(53133/250000)⟩⟩,
   .regular ⟨.polynomial 18,[89, 63, 9, 73, 87, 3, 42],⟨areaIndex (0,7,8),true,(89287/500000)⟩⟩, .regular ⟨.polynomial 23,[6, 1, 20],⟨areaIndex (2,3,5),true,(180547/250000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 3, 70],⟨areaIndex (2,3,8),false,(318997/500000)⟩⟩, .regular ⟨.polynomial 20,[71, 6, 66],⟨areaIndex (3,5,7),true,(158111/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(158111/500000)⟩, ⟨areaIndex (2,3,8),false,(318997/500000)⟩, ⟨areaIndex (2,3,5),true,(180547/250000)⟩,
   ⟨areaIndex (0,7,8),true,(89287/500000)⟩, ⟨areaIndex (2,5,7),true,(53133/250000)⟩, ⟨areaIndex (2,5,8),true,(88003/500000)⟩,
   ⟨areaIndex (4,7,8),true,(26107/250000)⟩, ⟨areaIndex (3,7,8),true,(65111/500000)⟩, ⟨areaIndex (0,5,8),true,(52027/250000)⟩,
   ⟨areaIndex (2,3,7),true,(210597/1000000)⟩, ⟨areaIndex (2,3,5),true,(141723/200000)⟩, ⟨areaIndex (0,3,8),false,(588451/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 24,[69, 6, 67],⟨areaIndex (4,5,7),true,(72607/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[66, 1, 18, 88, 66],⟨areaIndex (0,5,7),false,(94183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[67, 2, 19, 89, 95, 4],⟨areaIndex (2,3,7),true,(10991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,4, false⟩,[68, 3, 20, 90, 95, 47, 81],⟨areaIndex (2,4,7),true,(74323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[69, 4, 21, 91, 95, 50],⟨areaIndex (2,5,7),false,(169157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[51, 5, 9, 2, 51],⟨areaIndex (2,3,7),false,(189123/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[52, 6, 10, 3, 52],⟨areaIndex (3,5,7),false,(59331/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[8, 14, 84, 4, 98, 20, 15],⟨areaIndex (0,5,7),true,(330939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[69, 7, 12, 4, 100, 99],⟨areaIndex (0,2,7),true,(22937/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[70, 8, 13, 5, 70],⟨areaIndex (4,5,7),false,(520399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[3, 77, 17, 82, 23, 2],⟨areaIndex (0,5,8),true,(6737/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[4, 78, 18, 83, 98, 9],⟨areaIndex (0,7,8),false,(67039/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(67039/250000)⟩, ⟨areaIndex (0,5,8),true,(6737/31250)⟩, ⟨areaIndex (4,5,7),false,(520399/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(22937/100000)⟩, ⟨areaIndex (0,5,7),true,(330939/1000000)⟩, ⟨areaIndex (3,5,7),false,(59331/125000)⟩,
   ⟨areaIndex (2,3,7),false,(189123/500000)⟩, ⟨areaIndex (2,5,7),false,(169157/500000)⟩, ⟨areaIndex (2,4,7),true,(74323/500000)⟩,
   ⟨areaIndex (2,3,7),true,(10991/50000)⟩, ⟨areaIndex (0,5,7),false,(94183/200000)⟩, ⟨areaIndex (4,5,7),true,(72607/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 79, 18, 81, 104, 103, 3],⟨areaIndex (0,2,8),true,(171669/500000)⟩⟩, .regular ⟨.polynomial 0,[16, 80],⟨areaIndex (0,3,5),true,(97303/125000)⟩⟩,
   .regular ⟨.polynomial 1,[79, 101, 6],⟨areaIndex (3,5,7),false,(228099/500000)⟩⟩, .regular ⟨.polynomial 2,[80, 4, 87],⟨areaIndex (0,3,8),false,(571553/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 20, 16],⟨areaIndex (2,3,5),true,(374287/500000)⟩⟩, .regular ⟨.polynomial 4,[110, 17, 104, 0, 82],⟨areaIndex (2,3,7),true,(13913/62500)⟩⟩,
   .regular ⟨.polynomial 5,[4, 85, 10, 90, 3],⟨areaIndex (0,5,8),true,(226153/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 13, 106, 23, 19],⟨areaIndex (0,2,7),false,(62597/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 87, 97, 20, 15],⟨areaIndex (3,7,8),true,(3703/25000)⟩⟩, .regular ⟨.polynomial 22,[17, 88, 98, 20, 16],⟨areaIndex (4,7,8),true,(60349/500000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 89, 3, 99, 10],⟨areaIndex (2,5,8),true,(98753/500000)⟩⟩, .regular ⟨.polynomial 8,[90, 116, 100, 9, 0, 110, 7],⟨areaIndex (2,5,7),true,(223791/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(223791/1000000)⟩, ⟨areaIndex (2,5,8),true,(98753/500000)⟩, ⟨areaIndex (4,7,8),true,(60349/500000)⟩,
   ⟨areaIndex (3,7,8),true,(3703/25000)⟩, ⟨areaIndex (0,2,7),false,(62597/125000)⟩, ⟨areaIndex (0,5,8),true,(226153/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13913/62500)⟩, ⟨areaIndex (2,3,5),true,(374287/500000)⟩, ⟨areaIndex (0,3,8),false,(571553/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(228099/500000)⟩, ⟨areaIndex (0,3,5),true,(97303/125000)⟩, ⟨areaIndex (0,2,8),true,(171669/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 18,[117, 91, 10, 101, 115, 3, 70],⟨areaIndex (0,7,8),true,(187577/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 23, 1],⟨areaIndex (0,2,5),false,(7479/10000)⟩⟩,
   .regular ⟨.polynomial 27,[110, 7, 95],⟨areaIndex (0,4,5),true,(412153/1000000)⟩⟩, .regular ⟨.polynomial 23,[9, 3, 27],⟨areaIndex (2,3,5),true,(762621/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 5, 100],⟨areaIndex (2,3,8),false,(308247/500000)⟩⟩, .regular ⟨.polynomial 20,[101, 8, 96],⟨areaIndex (3,5,7),true,(8353/25000)⟩⟩,
   .regular ⟨.polynomial 24,[99, 8, 97],⟨areaIndex (4,5,7),true,(153349/500000)⟩⟩, .regular ⟨.polynomial 28,[4],⟨areaIndex (0,2,5),true,(412153/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6],⟨areaIndex (0,4,5),false,(7479/10000)⟩⟩, .regular ⟨.polynomial 12,[5],⟨areaIndex (3,4,5),false,(237379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[99, 4, 26, 121, 99],⟨areaIndex (0,5,7),false,(453017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[100, 5, 27, 122, 128, 7],⟨areaIndex (2,3,7),true,(46443/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(46443/200000)⟩, ⟨areaIndex (0,5,7),false,(453017/1000000)⟩, ⟨areaIndex (3,4,5),false,(237379/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(7479/10000)⟩, ⟨areaIndex (0,2,5),true,(412153/1000000)⟩, ⟨areaIndex (4,5,7),true,(153349/500000)⟩,
   ⟨areaIndex (3,5,7),true,(8353/25000)⟩, ⟨areaIndex (2,3,8),false,(308247/500000)⟩, ⟨areaIndex (2,3,5),true,(762621/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(412153/1000000)⟩, ⟨areaIndex (0,2,5),false,(7479/10000)⟩, ⟨areaIndex (0,7,8),true,(187577/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,2,4, false⟩,[101, 6, 28, 123, 128, 80, 114],⟨areaIndex (2,4,7),true,(84199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[102, 7, 29, 124, 5, 83],⟨areaIndex (2,5,7),false,(155191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,4,5, true⟩,[103, 8, 30, 125, 5, 4],⟨areaIndex (4,5,7),false,(476913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[85, 9, 15, 3, 85],⟨areaIndex (2,3,7),false,(349089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[86, 10, 16, 4, 84, 6],⟨areaIndex (3,4,7),false,(21293/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[87, 11, 17, 5, 87],⟨areaIndex (3,5,7),false,(225497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[13, 21, 119, 6, 10, 28, 23],⟨areaIndex (0,5,7),true,(354153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[104, 12, 19, 6, 135, 11],⟨areaIndex (0,2,7),true,(247621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,5, true⟩,[2, 111, 23, 116, 30, 1],⟨areaIndex (0,5,8),true,(4671/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, true⟩,[3, 112, 24, 117, 132, 10],⟨areaIndex (0,7,8),false,(123503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, true⟩,[4, 113, 25, 118, 92, 6],⟨areaIndex (2,3,8),false,(604919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[8, 114, 25, 116, 139, 15, 3],⟨areaIndex (0,2,8),true,(370713/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(370713/1000000)⟩, ⟨areaIndex (2,3,8),false,(604919/1000000)⟩, ⟨areaIndex (0,7,8),false,(123503/500000)⟩,
   ⟨areaIndex (0,5,8),true,(4671/20000)⟩, ⟨areaIndex (0,2,7),true,(247621/1000000)⟩, ⟨areaIndex (0,5,7),true,(354153/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(225497/500000)⟩, ⟨areaIndex (3,4,7),false,(21293/100000)⟩, ⟨areaIndex (2,3,7),false,(349089/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(476913/1000000)⟩, ⟨areaIndex (2,5,7),false,(155191/500000)⟩, ⟨areaIndex (2,4,7),true,(84199/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 0,[23, 115],⟨areaIndex (0,3,5),true,(787427/1000000)⟩⟩, .regular ⟨.polynomial 1,[114, 136, 6],⟨areaIndex (3,5,7),false,(54123/125000)⟩⟩,
   .regular ⟨.polynomial 2,[115, 5, 122],⟨areaIndex (0,3,8),false,(553587/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 27, 21],⟨areaIndex (2,3,5),true,(395063/500000)⟩⟩,
   .regular ⟨.polynomial 4,[145, 22, 139, 0, 117],⟨areaIndex (2,3,7),true,(117561/500000)⟩⟩, .regular ⟨.polynomial 5,[4, 120, 10, 125, 3],⟨areaIndex (0,5,8),true,(122599/500000)⟩⟩,
   .regular ⟨.polynomial 6,[19, 13, 141, 23, 24],⟨areaIndex (0,4,7),false,(40667/200000)⟩⟩, .regular ⟨.polynomial 16,[2, 122, 132, 25, 17],⟨areaIndex (3,7,8),true,(85281/500000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 123, 2, 133, 10],⟨areaIndex (2,5,8),true,(28987/125000)⟩⟩, .regular ⟨.polynomial 8,[124, 150, 134, 8, 0, 144, 6],⟨areaIndex (2,5,7),true,(238343/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 135, 28, 10, 145, 1, 11],⟨areaIndex (0,5,7),true,(361469/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 0, 28],⟨areaIndex (0,4,5),true,(7263/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(7263/15625)⟩, ⟨areaIndex (0,5,7),true,(361469/1000000)⟩, ⟨areaIndex (2,5,7),true,(238343/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28987/125000)⟩, ⟨areaIndex (3,7,8),true,(85281/500000)⟩, ⟨areaIndex (0,4,7),false,(40667/200000)⟩,
   ⟨areaIndex (0,5,8),true,(122599/500000)⟩, ⟨areaIndex (2,3,7),true,(117561/500000)⟩, ⟨areaIndex (2,3,5),true,(395063/500000)⟩,
   ⟨areaIndex (0,3,8),false,(553587/1000000)⟩, ⟨areaIndex (3,5,7),false,(54123/125000)⟩, ⟨areaIndex (0,3,5),true,(787427/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[7, 2, 30],⟨areaIndex (2,3,5),true,(161517/200000)⟩⟩, .regular ⟨.polynomial 20,[133, 5, 128],⟨areaIndex (3,5,7),true,(178281/500000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (0,2,5),true,(7263/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,3, false⟩,[128, 1, 4, 150, 156, 2],⟨areaIndex (2,3,7),true,(247151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,5, false⟩,[129, 2, 5, 151, 1, 110],⟨areaIndex (2,5,7),false,(63851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[111, 3, 7, 1, 111],⟨areaIndex (3,5,7),false,(210753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, true⟩,[0, 133, 10, 138, 2, 1],⟨areaIndex (2,7,8),false,(8817/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(8817/100000)⟩, ⟨areaIndex (3,5,7),false,(210753/500000)⟩, ⟨areaIndex (2,5,7),false,(63851/250000)⟩,
   ⟨areaIndex (2,3,7),true,(247151/1000000)⟩, ⟨areaIndex (0,2,5),true,(7263/15625)⟩, ⟨areaIndex (3,5,7),true,(178281/500000)⟩,
   ⟨areaIndex (2,3,5),true,(161517/200000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  exact false_of_endpoints (l := 144) (u := 0)
    (index := areaIndex (2,7,8)) (low := (93/1000))
    (high := (8817/100000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpppStage1
