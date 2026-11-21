module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(164204754911/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (164204754911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 8 2 3 5 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .affine (0,2,3,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,3,5) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (2,3,4) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (2,4,5) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 10],⟨areaIndex (1,5,8),false,(402087/500000)⟩⟩, .regular ⟨.polynomial 1,[36, 11, 31, 23, 3],⟨areaIndex (1,3,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 13, 24, 17, 2],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 23, 14, 26, 18, 1, 2],⟨areaIndex (2,3,7),true,(124413/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 35, 0],⟨areaIndex (0,2,3),true,(310413/1000000)⟩⟩, .regular ⟨.polynomial 5,[18],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 5,[25],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 6,[25],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[11, 22, 34, 41, 37, 26, 16],⟨areaIndex (4,5,7),true,(28517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[11, 19, 36, 39, 43, 10],⟨areaIndex (1,5,8),false,(385553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,3, false⟩,[12, 20, 37, 40, 5, 29],⟨areaIndex (2,3,8),true,(849/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[1, 17, 31, 8, 36, 30, 0],⟨areaIndex (2,3,7),true,(167079/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167079/1000000)⟩, ⟨areaIndex (2,3,8),true,(849/8000)⟩, ⟨areaIndex (1,5,8),false,(385553/500000)⟩,
   ⟨areaIndex (4,5,7),true,(28517/250000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,3),true,(310413/1000000)⟩, ⟨areaIndex (2,3,7),true,(124413/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (1,3,8),true,(51403/500000)⟩, ⟨areaIndex (1,5,8),false,(402087/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[4, 24, 28, 1, 17, 16],⟨areaIndex (0,2,8),false,(39039/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 24, 28, 1, 37, 35],⟨areaIndex (1,5,7),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[8, 25, 29, 2, 6, 7],⟨areaIndex (3,4,7),false,(913/1600)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[9, 26, 30, 3, 9],⟨areaIndex (3,5,7),false,(646921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 23, 25, 28, 48, 45, 44],⟨areaIndex (0,5,8),true,(61657/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 23, 26, 27, 36, 5],⟨areaIndex (2,3,8),true,(61893/500000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 1, 28],⟨areaIndex (0,3,5),true,(154657/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 35, 31],⟨areaIndex (2,3,4),true,(154893/500000)⟩⟩,
   .regular ⟨.polynomial 9,[37, 35, 11],⟨areaIndex (2,4,5),true,(75017/250000)⟩⟩, .regular ⟨.polynomial 6,[1],⟨areaIndex (2,4,5),false,(345107/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,4),false,(174983/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[10, 37, 49, 56, 52, 2, 31],⟨areaIndex (4,5,7),true,(3677/31250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(3677/31250)⟩, ⟨areaIndex (2,3,4),false,(174983/250000)⟩, ⟨areaIndex (2,4,5),false,(345107/500000)⟩,
   ⟨areaIndex (2,4,5),true,(75017/250000)⟩, ⟨areaIndex (2,3,4),true,(154893/500000)⟩, ⟨areaIndex (0,3,5),true,(154657/500000)⟩,
   ⟨areaIndex (2,3,8),true,(61893/500000)⟩, ⟨areaIndex (0,5,8),true,(61657/500000)⟩, ⟨areaIndex (3,5,7),false,(646921/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(913/1600)⟩, ⟨areaIndex (1,5,7),true,(99767/1000000)⟩, ⟨areaIndex (0,2,8),false,(39039/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[14, 30, 44, 10, 49, 43, 6],⟨areaIndex (2,3,7),true,(169467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[2, 37, 41, 7, 30, 29],⟨areaIndex (0,2,8),false,(776769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[20, 37, 41, 1, 20],⟨areaIndex (3,5,7),false,(644533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 3, 42, 44, 4, 20],⟨areaIndex (3,4,7),false,(17267/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 35, 37, 40, 9, 57, 56],⟨areaIndex (0,5,8),true,(2022/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 35, 38, 39, 48, 4],⟨areaIndex (2,3,8),true,(12459/100000)⟩⟩,
   .regular ⟨.polynomial 7,[60, 1, 40],⟨areaIndex (0,3,5),true,(19713/62500)⟩⟩, .regular ⟨.polynomial 8,[1, 47, 43],⟨areaIndex (2,3,4),true,(31059/100000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 47, 8],⟨areaIndex (2,4,5),true,(18979/62500)⟩⟩, .regular ⟨.polynomial 6,[1],⟨areaIndex (2,4,5),false,(68941/100000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,4),false,(43521/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 49, 61, 68, 64, 2, 43],⟨areaIndex (4,5,7),true,(59111/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(59111/500000)⟩, ⟨areaIndex (2,3,4),false,(43521/62500)⟩, ⟨areaIndex (2,4,5),false,(68941/100000)⟩,
   ⟨areaIndex (2,4,5),true,(18979/62500)⟩, ⟨areaIndex (2,3,4),true,(31059/100000)⟩, ⟨areaIndex (0,3,5),true,(19713/62500)⟩,
   ⟨areaIndex (2,3,8),true,(12459/100000)⟩, ⟨areaIndex (0,5,8),true,(2022/15625)⟩, ⟨areaIndex (3,4,7),false,(17267/31250)⟩,
   ⟨areaIndex (3,5,7),false,(644533/1000000)⟩, ⟨areaIndex (0,2,8),false,(776769/1000000)⟩, ⟨areaIndex (2,3,7),true,(169467/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[26, 42, 56, 22, 61, 55, 6],⟨areaIndex (2,3,7),true,(169571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[2, 49, 53, 7, 42, 41],⟨areaIndex (0,2,8),false,(194029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[32, 49, 53, 1, 32],⟨areaIndex (3,5,7),false,(644429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 3, 54, 56, 4, 32],⟨areaIndex (3,4,7),false,(549747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 47, 49, 52, 9, 69, 68],⟨areaIndex (0,5,8),true,(2041/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 47, 50, 51, 60, 4],⟨areaIndex (2,3,8),true,(997/8000)⟩⟩,
   .regular ⟨.polynomial 7,[72, 1, 52],⟨areaIndex (0,3,5),true,(19789/62500)⟩⟩, .regular ⟨.polynomial 8,[1, 59, 55],⟨areaIndex (2,3,4),true,(497/1600)⟩⟩,
   .regular ⟨.polynomial 9,[61, 59, 8],⟨areaIndex (2,4,5),true,(152111/500000)⟩⟩, .regular ⟨.polynomial 6,[1],⟨areaIndex (2,4,5),false,(1103/1600)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,4),false,(347889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 61, 73, 80, 76, 2, 55],⟨areaIndex (4,5,7),true,(11831/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(11831/100000)⟩, ⟨areaIndex (2,3,4),false,(347889/500000)⟩, ⟨areaIndex (2,4,5),false,(1103/1600)⟩,
   ⟨areaIndex (2,4,5),true,(152111/500000)⟩, ⟨areaIndex (2,3,4),true,(497/1600)⟩, ⟨areaIndex (0,3,5),true,(19789/62500)⟩,
   ⟨areaIndex (2,3,8),true,(997/8000)⟩, ⟨areaIndex (0,5,8),true,(2041/15625)⟩, ⟨areaIndex (3,4,7),false,(549747/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(644429/1000000)⟩, ⟨areaIndex (0,2,8),false,(194029/250000)⟩, ⟨areaIndex (2,3,7),true,(169571/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[38, 54, 68, 34, 73, 67, 6],⟨areaIndex (2,3,7),true,(6783/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[2, 61, 65, 7, 54, 53],⟨areaIndex (0,2,8),false,(48501/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[44, 61, 65, 1, 44],⟨areaIndex (3,5,7),false,(25777/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[5, 3, 66, 68, 4, 44],⟨areaIndex (3,4,7),false,(137333/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 59, 61, 64, 9, 81, 80],⟨areaIndex (0,5,8),true,(65429/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 59, 62, 63, 72, 4],⟨areaIndex (2,3,8),true,(62313/500000)⟩⟩,
   .regular ⟨.polynomial 7,[84, 1, 64],⟨areaIndex (0,3,5),true,(158429/500000)⟩⟩, .regular ⟨.polynomial 8,[1, 71, 67],⟨areaIndex (2,3,4),true,(155313/500000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 71, 8],⟨areaIndex (2,4,5),true,(30431/100000)⟩⟩, .regular ⟨.polynomial 6,[1],⟨areaIndex (2,4,5),false,(344687/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1],⟨areaIndex (2,3,4),false,(69569/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[9, 73, 85, 92, 88, 2, 67],⟨areaIndex (4,5,7),true,(29581/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(29581/250000)⟩, ⟨areaIndex (2,3,4),false,(69569/100000)⟩, ⟨areaIndex (2,4,5),false,(344687/500000)⟩,
   ⟨areaIndex (2,4,5),true,(30431/100000)⟩, ⟨areaIndex (2,3,4),true,(155313/500000)⟩, ⟨areaIndex (0,3,5),true,(158429/500000)⟩,
   ⟨areaIndex (2,3,8),true,(62313/500000)⟩, ⟨areaIndex (0,5,8),true,(65429/500000)⟩, ⟨areaIndex (3,4,7),false,(137333/250000)⟩,
   ⟨areaIndex (3,5,7),false,(25777/40000)⟩, ⟨areaIndex (0,2,8),false,(48501/62500)⟩, ⟨areaIndex (2,3,7),true,(6783/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[1, 72, 76, 6, 65, 64],⟨areaIndex (0,2,8),false,(776001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[3, 1, 76, 78, 2, 54],⟨areaIndex (3,4,7),false,(549267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 69, 71, 74, 7, 91, 90],⟨areaIndex (0,5,8),true,(65451/500000)⟩⟩, .regular ⟨.polynomial 7,[93, 0, 73],⟨areaIndex (0,3,5),true,(158451/500000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 79, 4],⟨areaIndex (2,4,5),true,(76081/250000)⟩⟩, .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(173919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[5, 80, 92, 99, 95, 1, 74],⟨areaIndex (4,5,7),true,(59163/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 0, 82, 84, 1, 60],⟨areaIndex (3,4,7),false,(549257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 75, 77, 80, 4, 97, 96],⟨areaIndex (0,5,8),true,(130911/1000000)⟩⟩, .regular ⟨.polynomial 7,[99, 0, 79],⟨areaIndex (0,3,5),true,(316911/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[87, 85, 3],⟨areaIndex (2,4,5),true,(152163/500000)⟩⟩, .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(347837/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(347837/500000)⟩, ⟨areaIndex (2,4,5),true,(152163/500000)⟩, ⟨areaIndex (0,3,5),true,(316911/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(130911/1000000)⟩, ⟨areaIndex (3,4,7),false,(549257/1000000)⟩, ⟨areaIndex (4,5,7),true,(59163/500000)⟩,
   ⟨areaIndex (2,3,4),false,(173919/250000)⟩, ⟨areaIndex (2,4,5),true,(76081/250000)⟩, ⟨areaIndex (0,3,5),true,(158451/500000)⟩,
   ⟨areaIndex (0,5,8),true,(65451/500000)⟩, ⟨areaIndex (3,4,7),false,(549267/1000000)⟩, ⟨areaIndex (0,2,8),false,(776001/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 5, 87, 89, 0, 65],⟨areaIndex (3,4,7),false,(68657/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[0, 80, 82, 85, 3, 102, 101],⟨areaIndex (0,5,8),true,(4091/31250)⟩⟩,
   .regular ⟨.polynomial 7,[104, 0, 84],⟨areaIndex (0,3,5),true,(19807/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19807/62500)⟩, ⟨areaIndex (0,5,8),true,(4091/31250)⟩, ⟨areaIndex (3,4,7),false,(68657/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19807/62500)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(4091/31250)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmppmpStage0
