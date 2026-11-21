module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2533/20000),(33057/50000)), ((53243/500000),(201211/500000)), ((113537/250000),(42007/50000)), ((303299/500000),(907/1000)), ((53243/500000),(836501/1000000)), ((121231/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((412207/1000000),(419937/500000)), ((88141/500000),(320187/500000)), ((53243/500000),(24873/40000)), ((27071/100000),(210933/250000)), ((813611/1000000),(1)), ((32621/100000),(5893/8000))]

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
  [⟨areaIndex (2,5,9),false,(1760777541/2000000000)⟩, ⟨areaIndex (2,5,7),false,(84568821419/125000000000)⟩, ⟨areaIndex (2,3,5),false,(239441059/250000000)⟩,
   ⟨areaIndex (1,3,5),false,(495048401/500000000)⟩, ⟨areaIndex (1,2,3),false,(332712089/500000000)⟩, ⟨areaIndex (0,3,5),false,(17467/20000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303101086649/500000000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(22219717841/125000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1760777541/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (84568821419/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239441059/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495048401/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (332712089/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (17467/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303101086649/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (22219717841/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 2 3 5 7 8 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .affine (2,7,8,9)

def clause6 : Clause := [(relation6.index facts false).getD []]

def terms7 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (1,2,3) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,3,4) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,8,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 8 1 2 3 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .fan (0,5,7) 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 16, 10],⟨areaIndex (2,3,8),false,(154353/200000)⟩⟩, .regular ⟨.polynomial 1,[22, 16, 20, 18, 3],⟨areaIndex (2,7,9),true,(94479/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[27, 23, 26, 24, 6],⟨areaIndex (3,5,7),true,(45429/250000)⟩⟩, .regular ⟨.polynomial 3,[25, 11, 19, 0, 4],⟨areaIndex (3,5,8),true,(120377/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[20, 11, 19, 12, 5],⟨areaIndex (5,8,9),true,(54091/500000)⟩⟩, .regular ⟨.polynomial 5,[13, 24, 11, 27, 0, 26, 4],⟨areaIndex (5,7,9),true,(3371/31250)⟩⟩,
   .regular ⟨.polynomial 6,[20, 4, 12],⟨areaIndex (2,8,9),true,(280479/1000000)⟩⟩, .regular ⟨.polynomial 7,[34],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 8,[21],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[13, 30, 33, 35, 1, 0],⟨areaIndex (2,5,7),false,(307241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[1, 7, 27, 31, 37, 2],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[2, 8, 28, 32, 30, 26],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (2,5,7),false,(307241/500000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(280479/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3371/31250)⟩, ⟨areaIndex (5,8,9),true,(54091/500000)⟩, ⟨areaIndex (3,5,8),true,(120377/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(45429/250000)⟩, ⟨areaIndex (2,7,9),true,(94479/1000000)⟩, ⟨areaIndex (2,3,8),false,(154353/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[3, 8, 28, 32, 45, 44, 43],⟨areaIndex (0,1,8),true,(10169/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[3, 21, 27, 29, 36, 26, 25],⟨areaIndex (3,4,8),true,(2423/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[4, 22, 28, 30, 36, 11],⟨areaIndex (3,5,8),true,(16567/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 23, 29, 31, 30, 9],⟨areaIndex (5,8,9),true,(1517/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[16, 0, 9, 32, 7, 35],⟨areaIndex (2,3,8),false,(676337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[17, 1, 10, 33, 17],⟨areaIndex (2,8,9),false,(666029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 24, 6, 32, 41, 4, 29],⟨areaIndex (3,4,7),true,(30797/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 25, 7, 33, 41, 4, 28],⟨areaIndex (3,5,7),true,(91421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[2, 26, 8, 34, 35, 4],⟨areaIndex (5,7,9),true,(28771/250000)⟩⟩, .regular ⟨.polynomial 9,[10, 45, 42],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 40, 3],⟨areaIndex (2,3,4),true,(77297/250000)⟩⟩, .regular ⟨.polynomial 11,[37, 11, 29],⟨areaIndex (2,8,9),true,(285767/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(285767/1000000)⟩, ⟨areaIndex (2,3,4),true,(77297/250000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(28771/250000)⟩, ⟨areaIndex (3,5,7),true,(91421/500000)⟩, ⟨areaIndex (3,4,7),true,(30797/250000)⟩,
   ⟨areaIndex (2,8,9),false,(666029/1000000)⟩, ⟨areaIndex (2,3,8),false,(676337/1000000)⟩, ⟨areaIndex (5,8,9),true,(1517/12500)⟩,
   ⟨areaIndex (3,5,8),true,(16567/125000)⟩, ⟨areaIndex (3,4,8),true,(2423/20000)⟩, ⟨areaIndex (0,1,8),true,(10169/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 12,[2, 41, 16, 45, 15],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩, .regular ⟨.polynomial 4,[41, 4, 40, 33, 15],⟨areaIndex (5,8,9),true,(30613/250000)⟩⟩,
   .regular ⟨.polynomial 5,[34, 45, 32, 48, 0, 47, 9],⟨areaIndex (5,7,9),true,(62527/500000)⟩⟩, .regular ⟨.polynomial 13,[2, 51, 48],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[33, 50, 53, 4, 0, 20],⟨areaIndex (2,5,7),false,(305283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[21, 10, 47, 51, 2, 1],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 39, 45, 47, 8, 44, 12],⟨areaIndex (3,4,8),true,(130527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 40, 46, 48, 54, 12],⟨areaIndex (3,5,8),true,(66779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 41, 47, 49, 48, 6],⟨areaIndex (5,8,9),true,(31189/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[34, 0, 10, 50, 25, 53],⟨areaIndex (2,3,8),false,(336419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[35, 1, 11, 51, 35],⟨areaIndex (2,8,9),false,(662633/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(662633/1000000)⟩, ⟨areaIndex (2,3,8),false,(336419/500000)⟩, ⟨areaIndex (5,8,9),true,(31189/250000)⟩,
   ⟨areaIndex (3,5,8),true,(66779/500000)⟩, ⟨areaIndex (3,4,8),true,(130527/1000000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩,
   ⟨areaIndex (2,5,7),false,(305283/500000)⟩, ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(62527/500000)⟩, ⟨areaIndex (5,8,9),true,(30613/250000)⟩, ⟨areaIndex (1,2,7),true,(121021/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 42, 24, 50, 13, 4, 47],⟨areaIndex (3,4,7),true,(128991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 43, 25, 51, 59, 4, 46],⟨areaIndex (3,5,7),true,(5733/31250)⟩⟩,
   .regular ⟨.polynomial 9,[7, 62, 59],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩, .regular ⟨.polynomial 10,[60, 57, 2],⟨areaIndex (2,3,4),true,(314991/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 57, 11, 61, 31],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩, .regular ⟨.polynomial 5,[49, 60, 47, 63, 7, 62, 6],⟨areaIndex (5,7,9),true,(126023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[1, 66, 63],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[48, 65, 68, 3, 0, 35],⟨areaIndex (2,5,7),false,(60967/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[36, 7, 62, 66, 2, 1],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 54, 60, 62, 6, 59, 9],⟨areaIndex (3,4,8),true,(2068/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 55, 61, 63, 69, 9],⟨areaIndex (3,5,8),true,(16731/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(16731/125000)⟩, ⟨areaIndex (3,4,8),true,(2068/15625)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(60967/100000)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (1,2,3),true,(31343/100000)⟩,
   ⟨areaIndex (5,7,9),true,(126023/1000000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩, ⟨areaIndex (2,3,4),true,(314991/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(155961/500000)⟩, ⟨areaIndex (3,5,7),true,(5733/31250)⟩, ⟨areaIndex (3,4,7),true,(128991/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 56, 62, 64, 63, 6],⟨areaIndex (5,8,9),true,(125087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[49, 0, 25, 65, 40, 68],⟨areaIndex (2,3,8),false,(672497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[50, 1, 26, 66, 50],⟨areaIndex (2,8,9),false,(331151/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 57, 39, 65, 11, 4, 62],⟨areaIndex (3,4,7),true,(130099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 58, 40, 66, 74, 4, 61],⟨areaIndex (3,5,7),true,(36709/200000)⟩⟩, .regular ⟨.polynomial 9,[7, 77, 74],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 72, 2],⟨areaIndex (2,3,4),true,(316099/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 72, 11, 76, 46],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩,
   .regular ⟨.polynomial 5,[64, 75, 62, 78, 7, 77, 6],⟨areaIndex (5,7,9),true,(126133/1000000)⟩⟩, .regular ⟨.polynomial 13,[1, 81, 78],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[63, 80, 83, 3, 0, 50],⟨areaIndex (2,5,7),false,(121893/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(121893/200000)⟩, ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩,
   ⟨areaIndex (5,7,9),true,(126133/1000000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩, ⟨areaIndex (2,3,4),true,(316099/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(314551/1000000)⟩, ⟨areaIndex (3,5,7),true,(36709/200000)⟩, ⟨areaIndex (3,4,7),true,(130099/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(331151/500000)⟩, ⟨areaIndex (2,3,8),false,(672497/1000000)⟩, ⟨areaIndex (5,8,9),true,(125087/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[51, 7, 77, 81, 2, 1],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 69, 75, 77, 6, 74, 9],⟨areaIndex (3,4,8),true,(4147/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 70, 76, 78, 84, 9],⟨areaIndex (3,5,8),true,(133907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 71, 77, 79, 78, 6],⟨areaIndex (5,8,9),true,(62573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[64, 0, 40, 80, 55, 83],⟨areaIndex (2,3,8),false,(672437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[65, 1, 41, 81, 65],⟨areaIndex (2,8,9),false,(662243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 72, 54, 80, 11, 4, 77],⟨areaIndex (3,4,7),true,(130311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 73, 55, 81, 89, 4, 76],⟨areaIndex (3,5,7),true,(91781/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 92, 89],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩, .regular ⟨.polynomial 10,[90, 87, 2],⟨areaIndex (2,3,4),true,(316311/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 87, 11, 91, 61],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩, .regular ⟨.polynomial 5,[79, 90, 77, 93, 7, 92, 6],⟨areaIndex (5,7,9),true,(15769/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(15769/125000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩, ⟨areaIndex (2,3,4),true,(316311/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(19697/62500)⟩, ⟨areaIndex (3,5,7),true,(91781/500000)⟩, ⟨areaIndex (3,4,7),true,(130311/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(662243/1000000)⟩, ⟨areaIndex (2,3,8),false,(672437/1000000)⟩, ⟨areaIndex (5,8,9),true,(62573/500000)⟩,
   ⟨areaIndex (3,5,8),true,(133907/1000000)⟩, ⟨areaIndex (3,4,8),true,(4147/31250)⟩, ⟨areaIndex (1,2,7),true,(2018/15625)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[1, 96, 93],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[78, 95, 98, 3, 0, 65],⟨areaIndex (2,5,7),false,(304709/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[66, 7, 92, 96, 2, 1],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 84, 90, 92, 6, 89, 9],⟨areaIndex (3,4,8),true,(33193/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 85, 91, 93, 99, 9],⟨areaIndex (3,5,8),true,(837/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 86, 92, 94, 93, 6],⟨areaIndex (5,8,9),true,(62579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[79, 0, 55, 95, 70, 98],⟨areaIndex (2,3,8),false,(84053/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[80, 1, 56, 96, 80],⟨areaIndex (2,8,9),false,(662231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 87, 69, 95, 11, 4, 92],⟨areaIndex (3,4,7),true,(8147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 88, 70, 96, 104, 4, 91],⟨areaIndex (3,5,7),true,(36713/200000)⟩⟩, .regular ⟨.polynomial 9,[7, 107, 104],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (3,5,7),true,(36713/200000)⟩, ⟨areaIndex (3,4,7),true,(8147/62500)⟩,
   ⟨areaIndex (2,8,9),false,(662231/1000000)⟩, ⟨areaIndex (2,3,8),false,(84053/125000)⟩, ⟨areaIndex (5,8,9),true,(62579/500000)⟩,
   ⟨areaIndex (3,5,8),true,(837/6250)⟩, ⟨areaIndex (3,4,8),true,(33193/250000)⟩, ⟨areaIndex (1,2,7),true,(129289/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(304709/500000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[105, 102, 2],⟨areaIndex (2,3,4),true,(4943/15625)⟩⟩, .regular ⟨.polynomial 12,[1, 102, 11, 106, 76],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[94, 105, 92, 108, 7, 107, 6],⟨areaIndex (5,7,9),true,(31539/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 111, 108],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[93, 110, 113, 3, 0, 80],⟨areaIndex (2,5,7),false,(9522/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[81, 7, 107, 111, 2, 1],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 99, 105, 107, 6, 104, 9],⟨areaIndex (3,4,8),true,(26557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 100, 106, 108, 114, 9],⟨areaIndex (3,5,8),true,(66961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 101, 107, 109, 108, 6],⟨areaIndex (5,8,9),true,(125161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[94, 0, 70, 110, 85, 113],⟨areaIndex (2,3,8),false,(672421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[95, 1, 71, 111, 95],⟨areaIndex (2,8,9),false,(165557/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(165557/250000)⟩, ⟨areaIndex (2,3,8),false,(672421/1000000)⟩, ⟨areaIndex (5,8,9),true,(125161/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(66961/500000)⟩, ⟨areaIndex (3,4,8),true,(26557/200000)⟩, ⟨areaIndex (1,2,7),true,(129321/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(9522/15625)⟩, ⟨areaIndex (1,2,5),true,(315307/1000000)⟩, ⟨areaIndex (1,2,3),true,(315307/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(31539/250000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,3,4),true,(4943/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 102, 84, 110, 11, 4, 107],⟨areaIndex (3,4,7),true,(3259/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[1, 103, 85, 111, 119, 4, 106],⟨areaIndex (3,5,7),true,(91783/500000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 122, 119],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩, .regular ⟨.polynomial 10,[120, 117, 2],⟨areaIndex (2,3,4),true,(7909/25000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 117, 11, 121, 91],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.polynomial 14,[2, 129, 123, 88, 12, 131, 104],⟨areaIndex (0,2,8),true,(130513/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[110, 121, 108, 124, 8, 123, 7],⟨areaIndex (5,7,9),true,(126157/1000000)⟩⟩, .regular ⟨.polynomial 13,[2, 127, 124],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩,
   .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[109, 126, 129, 4, 92, 3, 135],⟨areaIndex (0,7,8),true,(99457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[110, 127, 130, 5, 1, 97],⟨areaIndex (2,5,7),false,(121881/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[98, 9, 124, 128, 3, 2],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(8083/62500)⟩, ⟨areaIndex (2,5,7),false,(121881/200000)⟩, ⟨areaIndex (0,7,8),true,(99457/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(12613/40000)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (5,7,9),true,(126157/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(130513/1000000)⟩, ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (2,3,4),true,(7909/25000)⟩,
   ⟨areaIndex (1,2,3),true,(315321/1000000)⟩, ⟨areaIndex (3,5,7),true,(91783/500000)⟩, ⟨areaIndex (3,4,7),true,(3259/25000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 116, 122, 124, 8, 121, 11],⟨areaIndex (3,4,8),true,(132787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 117, 123, 125, 124, 6],⟨areaIndex (5,8,9),true,(62581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[110, 0, 86, 126, 110],⟨areaIndex (2,8,9),false,(662227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 117, 99, 125, 11, 2, 122],⟨areaIndex (3,4,7),true,(130361/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[140, 6, 120],⟨areaIndex (0,5,7),true,(285457/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 137, 134],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 10,[135, 132, 2],⟨areaIndex (2,3,4),true,(316361/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 132, 10, 136, 106],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 140, 137],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩, .regular ⟨.polynomial 7,[0],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[109, 20, 135, 139, 1, 0],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.polynomial 9,[0, 143, 140],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315329/1000000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(316361/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4927/15625)⟩, ⟨areaIndex (0,5,7),true,(285457/1000000)⟩, ⟨areaIndex (3,4,7),true,(130361/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(662227/1000000)⟩, ⟨areaIndex (5,8,9),true,(62581/500000)⟩, ⟨areaIndex (3,4,8),true,(132787/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(17467/20000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(285457/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(99457/1000000)⟩, ⟨areaIndex (1,2,3),true,(31533/100000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (2,3,4),true,(316361/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state9.contains) = true := by decide +kernel
  intro e he
  exact hb10 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmStage1
