module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmmppmmpmH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(575501/1000000)), ((21139/200000),(285287/1000000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((458097/1000000),(375633/500000)), ((7851/12500),(1)), ((21133/200000),(53509/125000)), ((119863/1000000),(774649/1000000)), ((291007/500000),(865793/1000000)), ((212863/1000000),(157809/250000)), ((72603/200000),(354327/500000)), ((29143/62500),(21831/25000)), ((420967/500000),(1)), ((119863/1000000),(52619/100000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (1,3,6) true,
   Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (6,7,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,7) true, Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false, Bracket.fact (1,5,6) false, Bracket.fact (1,4,6) true,
   Bracket.fact (1,6,7) false, Bracket.fact (1,6,8) false, Bracket.fact (3,6,7) true,
   Bracket.fact (4,6,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(376863076361/500000000000)⟩, ⟨areaIndex (2,5,9),false,(18579827119/25000000000)⟩, ⟨areaIndex (2,4,9),false,(50214702433/100000000000)⟩,
   ⟨areaIndex (1,4,9),false,(426032519537/500000000000)⟩, ⟨areaIndex (1,2,9),false,(20413067479/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(458097/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(7481503531/62500000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(493715437593/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (376863076361/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (18579827119/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (50214702433/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (426032519537/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (20413067479/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (458097/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,8) true true
      [((-1),[2, 11]), ((1),[1, 11])] (7481503531/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (493715437593/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨9,1,2,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 5 7 9

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 7 8 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 5 9 1 2 4 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 5 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,5,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,7,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (1,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,3,4) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[31, 29, 21],⟨areaIndex (1,2,4),true,(38213/125000)⟩⟩, .regular ⟨.polynomial 1,[4, 30, 11],⟨areaIndex (1,8,9),false,(333033/500000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 24, 19],⟨areaIndex (4,7,9),false,(79037/250000)⟩⟩, .regular ⟨.polynomial 3,[32, 23, 31, 24, 8],⟨areaIndex (4,8,9),true,(116627/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 13, 37, 15, 1],⟨areaIndex (0,5,9),true,(286223/1000000)⟩⟩, .regular ⟨.polynomial 5,[35, 13, 31, 21, 3],⟨areaIndex (2,5,9),true,(151843/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 42, 39, 29, 1, 28, 8],⟨areaIndex (0,5,7),true,(22929/100000)⟩⟩, .regular ⟨.polynomial 7,[14, 43, 39, 29, 40, 28, 9],⟨areaIndex (0,7,8),true,(80167/500000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 16, 29, 34, 37, 2, 8],⟨areaIndex (1,2,8),true,(160821/1000000)⟩⟩, .regular ⟨.polynomial 9,[34, 18, 31, 21, 33, 20, 10],⟨areaIndex (3,4,7),true,(52369/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 43, 19],⟨areaIndex (0,5,9),true,(41529/100000)⟩⟩, .regular ⟨.polynomial 11,[3, 44, 18],⟨areaIndex (0,8,9),true,(173167/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(173167/500000)⟩, ⟨areaIndex (0,5,9),true,(41529/100000)⟩, ⟨areaIndex (3,4,7),true,(52369/500000)⟩,
   ⟨areaIndex (1,2,8),true,(160821/1000000)⟩, ⟨areaIndex (0,7,8),true,(80167/500000)⟩, ⟨areaIndex (0,5,7),true,(22929/100000)⟩,
   ⟨areaIndex (2,5,9),true,(151843/500000)⟩, ⟨areaIndex (0,5,9),true,(286223/1000000)⟩, ⟨areaIndex (4,8,9),true,(116627/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(79037/250000)⟩, ⟨areaIndex (1,8,9),false,(333033/500000)⟩, ⟨areaIndex (1,2,4),true,(38213/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 41, 33],⟨areaIndex (1,2,4),true,(346821/1000000)⟩⟩, .regular ⟨.polynomial 13,[37, 35, 3],⟨areaIndex (2,3,4),true,(145369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[20, 10, 2, 49, 51, 1, 44],⟨areaIndex (1,2,8),true,(96439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,2,9, true⟩,[20, 36, 44, 0, 19, 17],⟨areaIndex (2,8,9),false,(86141/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 23, 33, 34, 2, 31, 30],⟨areaIndex (3,4,7),true,(8481/62500)⟩⟩, .regular ⟨.polynomial 14,[41, 39, 0],⟨areaIndex (2,3,4),true,(10053/31250)⟩⟩,
   .regular ⟨.polynomial 6,[27, 54, 51, 41, 7, 40, 20],⟨areaIndex (0,5,7),true,(253193/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 55, 7, 41, 52, 40, 21],⟨areaIndex (0,7,8),true,(34561/200000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 53, 29],⟨areaIndex (0,5,9),true,(439193/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 54, 28],⟨areaIndex (0,8,9),true,(71761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 29, 39, 40, 4, 37, 36],⟨areaIndex (3,4,7),true,(142381/1000000)⟩⟩, .regular ⟨.polynomial 14,[47, 45, 0],⟨areaIndex (2,3,4),true,(328381/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(328381/1000000)⟩, ⟨areaIndex (3,4,7),true,(142381/1000000)⟩, ⟨areaIndex (0,8,9),true,(71761/200000)⟩,
   ⟨areaIndex (0,5,9),true,(439193/1000000)⟩, ⟨areaIndex (0,7,8),true,(34561/200000)⟩, ⟨areaIndex (0,5,7),true,(253193/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(10053/31250)⟩, ⟨areaIndex (3,4,7),true,(8481/62500)⟩, ⟨areaIndex (2,8,9),false,(86141/200000)⟩,
   ⟨areaIndex (1,2,8),true,(96439/500000)⟩, ⟨areaIndex (2,3,4),true,(145369/500000)⟩, ⟨areaIndex (1,2,4),true,(346821/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 6,[33, 60, 57, 47, 3, 46, 26],⟨areaIndex (0,5,7),true,(12881/50000)⟩⟩, .regular ⟨.polynomial 7,[32, 61, 3, 47, 58, 46, 27],⟨areaIndex (0,7,8),true,(87557/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 59, 35],⟨areaIndex (0,5,9),true,(22181/50000)⟩⟩, .regular ⟨.polynomial 11,[1, 60, 34],⟨areaIndex (0,8,9),true,(180557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[12, 35, 45, 46, 4, 43, 42],⟨areaIndex (3,4,7),true,(8989/62500)⟩⟩, .regular ⟨.polynomial 14,[53, 51, 0],⟨areaIndex (2,3,4),true,(10307/31250)⟩⟩,
   .regular ⟨.polynomial 6,[39, 66, 63, 53, 3, 52, 32],⟨areaIndex (0,5,7),true,(6461/25000)⟩⟩, .regular ⟨.polynomial 7,[38, 67, 3, 53, 64, 52, 33],⟨areaIndex (0,7,8),true,(87771/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 65, 41],⟨areaIndex (0,5,9),true,(11111/25000)⟩⟩, .regular ⟨.polynomial 11,[1, 66, 40],⟨areaIndex (0,8,9),true,(180771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[18, 41, 51, 52, 4, 49, 48],⟨areaIndex (3,4,7),true,(18017/125000)⟩⟩, .regular ⟨.polynomial 14,[59, 57, 0],⟨areaIndex (2,3,4),true,(41267/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(41267/125000)⟩, ⟨areaIndex (3,4,7),true,(18017/125000)⟩, ⟨areaIndex (0,8,9),true,(180771/500000)⟩,
   ⟨areaIndex (0,5,9),true,(11111/25000)⟩, ⟨areaIndex (0,7,8),true,(87771/500000)⟩, ⟨areaIndex (0,5,7),true,(6461/25000)⟩,
   ⟨areaIndex (2,3,4),true,(10307/31250)⟩, ⟨areaIndex (3,4,7),true,(8989/62500)⟩, ⟨areaIndex (0,8,9),true,(180557/500000)⟩,
   ⟨areaIndex (0,5,9),true,(22181/50000)⟩, ⟨areaIndex (0,7,8),true,(87557/500000)⟩, ⟨areaIndex (0,5,7),true,(12881/50000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 6,[45, 72, 69, 59, 3, 58, 38],⟨areaIndex (0,5,7),true,(8081/31250)⟩⟩, .regular ⟨.polynomial 7,[44, 73, 3, 59, 70, 58, 39],⟨areaIndex (0,7,8),true,(175621/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 71, 47],⟨areaIndex (0,5,9),true,(27787/62500)⟩⟩, .regular ⟨.polynomial 11,[1, 72, 46],⟨areaIndex (0,8,9),true,(361621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[24, 47, 57, 58, 4, 55, 54],⟨areaIndex (3,4,7),true,(144203/1000000)⟩⟩, .regular ⟨.polynomial 14,[65, 63, 0],⟨areaIndex (2,3,4),true,(330203/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 78, 75, 65, 3, 64, 44],⟨areaIndex (0,5,7),true,(12931/50000)⟩⟩, .regular ⟨.polynomial 7,[50, 79, 3, 65, 76, 64, 45],⟨areaIndex (0,7,8),true,(43909/250000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 77, 53],⟨areaIndex (0,5,9),true,(22231/50000)⟩⟩, .regular ⟨.polynomial 11,[1, 78, 52],⟨areaIndex (0,8,9),true,(90409/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[30, 53, 63, 64, 4, 61, 60],⟨areaIndex (3,4,7),true,(72109/500000)⟩⟩, .regular ⟨.polynomial 14,[71, 69, 0],⟨areaIndex (2,3,4),true,(165109/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(165109/500000)⟩, ⟨areaIndex (3,4,7),true,(72109/500000)⟩, ⟨areaIndex (0,8,9),true,(90409/250000)⟩,
   ⟨areaIndex (0,5,9),true,(22231/50000)⟩, ⟨areaIndex (0,7,8),true,(43909/250000)⟩, ⟨areaIndex (0,5,7),true,(12931/50000)⟩,
   ⟨areaIndex (2,3,4),true,(330203/1000000)⟩, ⟨areaIndex (3,4,7),true,(144203/1000000)⟩, ⟨areaIndex (0,8,9),true,(361621/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(27787/62500)⟩, ⟨areaIndex (0,7,8),true,(175621/1000000)⟩, ⟨areaIndex (0,5,7),true,(8081/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[57, 84, 81, 71, 3, 70, 50],⟨areaIndex (0,5,7),true,(2069/8000)⟩⟩, .regular ⟨.polynomial 7,[56, 85, 3, 71, 82, 70, 51],⟨areaIndex (0,7,8),true,(175639/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 83, 59],⟨areaIndex (0,5,9),true,(3557/8000)⟩⟩, .regular ⟨.polynomial 11,[1, 84, 58],⟨areaIndex (0,8,9),true,(361639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[36, 59, 69, 70, 4, 67, 66],⟨areaIndex (3,4,7),true,(144221/1000000)⟩⟩, .regular ⟨.polynomial 14,[77, 75, 0],⟨areaIndex (2,3,4),true,(330221/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 90, 87, 77, 3, 76, 56],⟨areaIndex (0,5,7),true,(129313/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 88, 64],⟨areaIndex (0,5,9),true,(222313/500000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (2,4,5),false,(669779/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(669779/1000000)⟩, ⟨areaIndex (0,5,9),true,(222313/500000)⟩, ⟨areaIndex (0,5,7),true,(129313/500000)⟩,
   ⟨areaIndex (2,3,4),true,(330221/1000000)⟩, ⟨areaIndex (3,4,7),true,(144221/1000000)⟩, ⟨areaIndex (0,8,9),true,(361639/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(3557/8000)⟩, ⟨areaIndex (0,7,8),true,(175639/1000000)⟩, ⟨areaIndex (0,5,7),true,(2069/8000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(222313/500000)⟩, ⟨areaIndex (0,8,9),true,(361639/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,6),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(669779/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmmppmmpmhStage1
