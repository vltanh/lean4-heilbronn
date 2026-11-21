module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15239/125000),(115457/250000)), ((105911/1000000),(109691/200000)), ((93/250),(868151/1000000)), ((83213/200000),(823837/1000000)), ((18401/50000),(868151/1000000)), ((165021/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((92411/200000),(907/1000)), ((350589/1000000),(73971/100000)), ((39049/250000),(636863/1000000)), ((597613/1000000),(907/1000)), ((71/100),(1)), ((60973/500000),(359489/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(551761338869/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(31563943563/50000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(18401/50000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(4627024057/12500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (551761338869/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (31563943563/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (18401/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4627024057/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (3,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 2 4 0 3 5 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (0,3,5,7)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,4,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def terms5 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,3,5) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (0,4,5) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 5, 2],⟨areaIndex (3,4,8),false,(182881/500000)⟩⟩, .regular ⟨.polynomial 1,[17, 3, 16, 6, 0],⟨areaIndex (0,5,8),true,(47293/500000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 12, 8, 21, 19, 13, 3],⟨areaIndex (0,5,7),true,(149851/1000000)⟩⟩, .regular ⟨.polynomial 3,[20, 0, 9],⟨areaIndex (0,3,5),true,(335851/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[19, 2, 6],⟨areaIndex (0,4,5),true,(140293/500000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(140293/500000)⟩⟩,
   .regular ⟨.polynomial 6,[15],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[8, 15, 17, 20, 1, 3, 2],⟨areaIndex (0,5,7),true,(288727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[8, 10, 13, 15, 4, 3],⟨areaIndex (0,5,8),true,(103901/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 1, 15],⟨areaIndex (0,3,5),true,(474727/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 1, 12],⟨areaIndex (0,4,5),true,(289901/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 13, 0, 16, 11],⟨areaIndex (0,5,8),true,(64439/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64439/500000)⟩, ⟨areaIndex (0,4,5),true,(289901/1000000)⟩, ⟨areaIndex (0,3,5),true,(474727/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(103901/1000000)⟩, ⟨areaIndex (0,5,7),true,(288727/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(140293/500000)⟩, ⟨areaIndex (0,4,5),true,(140293/500000)⟩, ⟨areaIndex (0,3,5),true,(335851/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(149851/1000000)⟩, ⟨areaIndex (0,5,8),true,(47293/500000)⟩, ⟨areaIndex (3,4,8),false,(182881/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 4,[27, 0, 14],⟨areaIndex (0,4,5),true,(157439/500000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(157439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[15, 22, 24, 27, 0, 4, 1],⟨areaIndex (0,5,7),true,(169213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[15, 17, 20, 22, 5, 2],⟨areaIndex (0,5,8),true,(4159/31250)⟩⟩,
   .regular ⟨.polynomial 7,[33, 1, 22],⟨areaIndex (0,3,5),true,(262213/500000)⟩⟩, .regular ⟨.polynomial 8,[32, 1, 19],⟨areaIndex (0,4,5),true,(19943/62500)⟩⟩,
   .regular ⟨.polynomial 9,[1, 20, 0, 23, 18],⟨areaIndex (0,5,8),true,(5687/40000)⟩⟩, .regular ⟨.polynomial 4,[34, 0, 21],⟨areaIndex (0,4,5),true,(13127/40000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(13127/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[22, 29, 31, 34, 0, 4, 1],⟨areaIndex (0,5,7),true,(178543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[22, 24, 27, 29, 5, 2],⟨areaIndex (0,5,8),true,(71853/500000)⟩⟩, .regular ⟨.polynomial 7,[40, 1, 29],⟨areaIndex (0,3,5),true,(271543/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(271543/500000)⟩, ⟨areaIndex (0,5,8),true,(71853/500000)⟩, ⟨areaIndex (0,5,7),true,(178543/500000)⟩,
   ⟨areaIndex (0,2,5),true,(13127/40000)⟩, ⟨areaIndex (0,4,5),true,(13127/40000)⟩, ⟨areaIndex (0,5,8),true,(5687/40000)⟩,
   ⟨areaIndex (0,4,5),true,(19943/62500)⟩, ⟨areaIndex (0,3,5),true,(262213/500000)⟩, ⟨areaIndex (0,5,8),true,(4159/31250)⟩,
   ⟨areaIndex (0,5,7),true,(169213/500000)⟩, ⟨areaIndex (0,2,5),true,(157439/500000)⟩, ⟨areaIndex (0,4,5),true,(157439/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 8,[39, 1, 26],⟨areaIndex (0,4,5),true,(164853/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 27, 0, 30, 25],⟨areaIndex (0,5,8),true,(14711/100000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 0, 28],⟨areaIndex (0,4,5),true,(33311/100000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(33311/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[29, 36, 38, 41, 0, 4, 1],⟨areaIndex (0,5,7),true,(364043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[29, 31, 34, 36, 5, 2],⟨areaIndex (0,5,8),true,(147683/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 1, 36],⟨areaIndex (0,3,5),true,(550043/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 1, 33],⟨areaIndex (0,4,5),true,(333683/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 34, 0, 37, 32],⟨areaIndex (0,5,8),true,(148953/1000000)⟩⟩, .regular ⟨.polynomial 4,[48, 0, 35],⟨areaIndex (0,4,5),true,(334953/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(334953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[36, 43, 45, 48, 0, 4, 1],⟨areaIndex (0,5,7),true,(4583/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(4583/12500)⟩, ⟨areaIndex (0,2,5),true,(334953/1000000)⟩, ⟨areaIndex (0,4,5),true,(334953/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(148953/1000000)⟩, ⟨areaIndex (0,4,5),true,(333683/1000000)⟩, ⟨areaIndex (0,3,5),true,(550043/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(147683/1000000)⟩, ⟨areaIndex (0,5,7),true,(364043/1000000)⟩, ⟨areaIndex (0,2,5),true,(33311/100000)⟩,
   ⟨areaIndex (0,4,5),true,(33311/100000)⟩, ⟨areaIndex (0,5,8),true,(14711/100000)⟩, ⟨areaIndex (0,4,5),true,(164853/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[36, 38, 41, 43, 5, 2],⟨areaIndex (0,5,8),true,(149167/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 1, 43],⟨areaIndex (0,3,5),true,(1727/3125)⟩⟩,
   .regular ⟨.polynomial 8,[53, 1, 40],⟨areaIndex (0,4,5),true,(335167/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 41, 0, 44, 39],⟨areaIndex (0,5,8),true,(3741/25000)⟩⟩,
   .regular ⟨.polynomial 4,[55, 0, 42],⟨areaIndex (0,4,5),true,(8391/25000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(8391/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[43, 50, 52, 55, 0, 4, 1],⟨areaIndex (0,5,7),true,(45951/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[43, 45, 48, 50, 5, 2],⟨areaIndex (0,5,8),true,(3743/25000)⟩⟩,
   .regular ⟨.polynomial 7,[61, 1, 50],⟨areaIndex (0,3,5),true,(69201/125000)⟩⟩, .regular ⟨.polynomial 8,[60, 1, 47],⟨areaIndex (0,4,5),true,(8393/25000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 48, 0, 51, 46],⟨areaIndex (0,5,8),true,(149897/1000000)⟩⟩, .regular ⟨.polynomial 4,[62, 0, 49],⟨areaIndex (0,4,5),true,(335897/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(335897/1000000)⟩, ⟨areaIndex (0,5,8),true,(149897/1000000)⟩, ⟨areaIndex (0,4,5),true,(8393/25000)⟩,
   ⟨areaIndex (0,3,5),true,(69201/125000)⟩, ⟨areaIndex (0,5,8),true,(3743/25000)⟩, ⟨areaIndex (0,5,7),true,(45951/125000)⟩,
   ⟨areaIndex (0,2,5),true,(8391/25000)⟩, ⟨areaIndex (0,4,5),true,(8391/25000)⟩, ⟨areaIndex (0,5,8),true,(3741/25000)⟩,
   ⟨areaIndex (0,4,5),true,(335167/1000000)⟩, ⟨areaIndex (0,3,5),true,(1727/3125)⟩, ⟨areaIndex (0,5,8),true,(149167/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(335897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[50, 57, 59, 62, 0, 4, 1],⟨areaIndex (0,5,7),true,(36797/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[50, 52, 55, 57, 5, 2],⟨areaIndex (0,5,8),true,(149927/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 1, 57],⟨areaIndex (0,3,5),true,(55397/100000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 1, 54],⟨areaIndex (0,4,5),true,(335927/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 55, 0, 58, 53],⟨areaIndex (0,5,8),true,(149993/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 0, 56],⟨areaIndex (0,4,5),true,(335993/1000000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(335993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[57, 64, 66, 69, 0, 4, 1],⟨areaIndex (0,5,7),true,(73621/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[57, 59, 62, 64, 5, 2],⟨areaIndex (0,5,8),true,(37501/250000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 1, 64],⟨areaIndex (0,3,5),true,(110821/200000)⟩⟩, .regular ⟨.polynomial 8,[74, 1, 61],⟨areaIndex (0,4,5),true,(84001/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(84001/250000)⟩, ⟨areaIndex (0,3,5),true,(110821/200000)⟩, ⟨areaIndex (0,5,8),true,(37501/250000)⟩,
   ⟨areaIndex (0,5,7),true,(73621/200000)⟩, ⟨areaIndex (0,2,5),true,(335993/1000000)⟩, ⟨areaIndex (0,4,5),true,(335993/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(149993/1000000)⟩, ⟨areaIndex (0,4,5),true,(335927/1000000)⟩, ⟨areaIndex (0,3,5),true,(55397/100000)⟩,
   ⟨areaIndex (0,5,8),true,(149927/1000000)⟩, ⟨areaIndex (0,5,7),true,(36797/100000)⟩, ⟨areaIndex (0,2,5),true,(335897/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[1, 62, 0, 65, 60],⟨areaIndex (0,5,8),true,(37507/250000)⟩⟩, .regular ⟨.polynomial 4,[76, 0, 63],⟨areaIndex (0,4,5),true,(84007/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(84007/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[64, 71, 73, 76, 0, 4, 1],⟨areaIndex (0,5,7),true,(73631/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[64, 66, 69, 71, 5, 2],⟨areaIndex (0,5,8),true,(9377/62500)⟩⟩, .regular ⟨.polynomial 7,[82, 1, 71],⟨areaIndex (0,3,5),true,(110831/200000)⟩⟩,
   .regular ⟨.polynomial 8,[81, 1, 68],⟨areaIndex (0,4,5),true,(10501/31250)⟩⟩, .regular ⟨.polynomial 9,[1, 69, 0, 72, 67],⟨areaIndex (0,5,8),true,(75021/500000)⟩⟩,
   .regular ⟨.polynomial 4,[83, 0, 70],⟨areaIndex (0,4,5),true,(168021/500000)⟩⟩, .regular ⟨.polynomial 5,[0],⟨areaIndex (0,2,5),true,(168021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[70, 72, 75, 77, 4, 1],⟨areaIndex (0,5,8),true,(150043/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(150043/1000000)⟩, ⟨areaIndex (0,2,5),true,(168021/500000)⟩, ⟨areaIndex (0,4,5),true,(168021/500000)⟩,
   ⟨areaIndex (0,5,8),true,(75021/500000)⟩, ⟨areaIndex (0,4,5),true,(10501/31250)⟩, ⟨areaIndex (0,3,5),true,(110831/200000)⟩,
   ⟨areaIndex (0,5,8),true,(9377/62500)⟩, ⟨areaIndex (0,5,7),true,(73631/200000)⟩, ⟨areaIndex (0,2,5),true,(84007/250000)⟩,
   ⟨areaIndex (0,4,5),true,(84007/250000)⟩, ⟨areaIndex (0,5,8),true,(37507/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(168021/500000)⟩,
   ⟨areaIndex (0,3,5),true,(110831/200000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(168021/500000)⟩,
   ⟨areaIndex (0,5,8),true,(150043/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩]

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
  have hsub : exported.all (state5.contains) = true := by decide +kernel
  intro e he
  exact hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmpmmStage1
