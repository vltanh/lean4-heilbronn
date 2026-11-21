module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(24471/40000)), ((21139/200000),(57397/100000)), ((103837/200000),(881577/1000000)), ((83193/200000),(907/1000)), ((103837/200000),(881577/1000000)), ((63511/125000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((54431/250000),(752767/1000000)), ((119863/1000000),(311983/500000)), ((88767/500000),(17069/25000)), ((53819/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(713579/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(34881542793/40000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(103837/200000)⟩]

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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (34881542793/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (103837/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (0,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,4,5) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (2,5,8) 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hs,
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 9, 4],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[20, 5, 16, 12, 2],⟨areaIndex (2,4,8),true,(145411/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[19, 6, 17, 11, 1],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 3,[18, 0, 7],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 5,[12],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[9, 19, 22, 24, 21, 4, 12],⟨areaIndex (4,7,8),true,(98589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 20, 23, 25, 4, 16, 12],⟨areaIndex (5,7,8),true,(56889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[9, 12, 5, 23, 3, 8],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 13, 18, 7, 4, 5],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 18, 20, 21, 8],⟨areaIndex (2,4,7),true,(15349/125000)⟩⟩, .regular ⟨.polynomial 6,[19, 4],⟨areaIndex (2,4,5),true,(698439/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(698439/1000000)⟩, ⟨areaIndex (2,4,7),true,(15349/125000)⟩, ⟨areaIndex (0,5,8),true,(60729/500000)⟩,
   ⟨areaIndex (2,5,8),false,(635747/1000000)⟩, ⟨areaIndex (5,7,8),true,(56889/500000)⟩, ⟨areaIndex (4,7,8),true,(98589/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (2,4,8),true,(145411/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 7,[27, 2, 16],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩, .regular ⟨.polynomial 8,[23, 21, 5],⟨areaIndex (2,5,8),true,(149889/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 8, 9, 28, 2],⟨areaIndex (0,2,3),false,(689/800)⟩⟩, .regular ⟨.polynomial 10,[34, 25, 10, 4, 15],⟨areaIndex (0,2,7),true,(47431/500000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 20, 31, 4, 17],⟨areaIndex (2,4,8),true,(145943/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 21, 4, 3, 17],⟨areaIndex (0,5,8),true,(26983/200000)⟩⟩,
   .regular ⟨.polynomial 3,[33, 0, 22],⟨areaIndex (0,4,5),true,(64183/200000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(64183/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 33, 36, 4, 35, 3, 26],⟨areaIndex (4,7,8),true,(24679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 34, 37, 5, 3, 7, 26],⟨areaIndex (5,7,8),true,(59927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[23, 26, 4, 37, 2, 22],⟨areaIndex (2,5,8),false,(315891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[23, 27, 9, 6, 3, 4],⟨areaIndex (0,5,8),true,(7149/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(7149/50000)⟩, ⟨areaIndex (2,5,8),false,(315891/500000)⟩, ⟨areaIndex (5,7,8),true,(59927/500000)⟩,
   ⟨areaIndex (4,7,8),true,(24679/250000)⟩, ⟨areaIndex (0,2,5),true,(64183/200000)⟩, ⟨areaIndex (0,4,5),true,(64183/200000)⟩,
   ⟨areaIndex (0,5,8),true,(26983/200000)⟩, ⟨areaIndex (2,4,8),true,(145943/1000000)⟩, ⟨areaIndex (0,2,7),true,(47431/500000)⟩,
   ⟨areaIndex (0,2,3),false,(689/800)⟩, ⟨areaIndex (2,5,8),true,(149889/500000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 32, 34, 12, 7],⟨areaIndex (2,4,7),true,(24859/200000)⟩⟩, .regular ⟨.polynomial 6,[33, 4],⟨areaIndex (2,4,5),true,(349283/500000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 2, 30],⟨areaIndex (0,4,5),true,(16449/50000)⟩⟩, .regular ⟨.polynomial 8,[37, 35, 5],⟨areaIndex (2,5,8),true,(152927/500000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 22, 8, 42, 2],⟨areaIndex (0,2,3),false,(427743/500000)⟩⟩, .regular ⟨.polynomial 10,[48, 39, 9, 4, 29],⟨areaIndex (0,2,7),true,(6251/62500)⟩⟩,
   .regular ⟨.polynomial 1,[49, 34, 45, 4, 31],⟨areaIndex (2,4,8),true,(145959/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 35, 4, 3, 31],⟨areaIndex (0,5,8),true,(14799/100000)⟩⟩,
   .regular ⟨.polynomial 3,[47, 0, 36],⟨areaIndex (0,4,5),true,(33399/100000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(33399/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 47, 50, 4, 49, 3, 40],⟨areaIndex (4,7,8),true,(98757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 48, 51, 5, 3, 7, 40],⟨areaIndex (5,7,8),true,(122117/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(122117/1000000)⟩, ⟨areaIndex (4,7,8),true,(98757/1000000)⟩, ⟨areaIndex (0,2,5),true,(33399/100000)⟩,
   ⟨areaIndex (0,4,5),true,(33399/100000)⟩, ⟨areaIndex (0,5,8),true,(14799/100000)⟩, ⟨areaIndex (2,4,8),true,(145959/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6251/62500)⟩, ⟨areaIndex (0,2,3),false,(427743/500000)⟩, ⟨areaIndex (2,5,8),true,(152927/500000)⟩,
   ⟨areaIndex (0,4,5),true,(16449/50000)⟩, ⟨areaIndex (2,4,5),true,(349283/500000)⟩, ⟨areaIndex (2,4,7),true,(24859/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[37, 40, 4, 51, 2, 36],⟨areaIndex (2,5,8),false,(126043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[37, 41, 9, 6, 3, 4],⟨areaIndex (0,5,8),true,(151107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 46, 48, 12, 7],⟨areaIndex (2,4,7),true,(997/8000)⟩⟩, .regular ⟨.polynomial 6,[47, 4],⟨areaIndex (2,4,5),true,(698607/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[55, 2, 44],⟨areaIndex (0,4,5),true,(337107/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 49, 5],⟨areaIndex (2,5,8),true,(308117/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[44, 36, 8, 56, 2],⟨areaIndex (0,2,3),false,(42661/50000)⟩⟩, .regular ⟨.polynomial 10,[62, 53, 9, 4, 43],⟨areaIndex (0,2,7),true,(20397/200000)⟩⟩,
   .regular ⟨.polynomial 1,[63, 48, 59, 4, 45],⟨areaIndex (2,4,8),true,(145963/1000000)⟩⟩, .regular ⟨.polynomial 11,[11, 49, 4, 3, 45],⟨areaIndex (0,5,8),true,(76527/500000)⟩⟩,
   .regular ⟨.polynomial 3,[61, 0, 50],⟨areaIndex (0,4,5),true,(169527/500000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(169527/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(169527/500000)⟩, ⟨areaIndex (0,4,5),true,(169527/500000)⟩, ⟨areaIndex (0,5,8),true,(76527/500000)⟩,
   ⟨areaIndex (2,4,8),true,(145963/1000000)⟩, ⟨areaIndex (0,2,7),true,(20397/200000)⟩, ⟨areaIndex (0,2,3),false,(42661/50000)⟩,
   ⟨areaIndex (2,5,8),true,(308117/1000000)⟩, ⟨areaIndex (0,4,5),true,(337107/1000000)⟩, ⟨areaIndex (2,4,5),true,(698607/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(997/8000)⟩, ⟨areaIndex (0,5,8),true,(151107/1000000)⟩, ⟨areaIndex (2,5,8),false,(126043/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 61, 64, 4, 63, 3, 54],⟨areaIndex (4,7,8),true,(24693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 62, 65, 5, 3, 7, 54],⟨areaIndex (5,7,8),true,(122993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[51, 54, 4, 65, 2, 50],⟨areaIndex (2,5,8),false,(78701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[51, 55, 9, 6, 3, 4],⟨areaIndex (0,5,8),true,(154269/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 60, 62, 12, 7],⟨areaIndex (2,4,7),true,(7797/62500)⟩⟩, .regular ⟨.polynomial 6,[61, 4],⟨areaIndex (2,4,5),true,(349311/500000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 2, 58],⟨areaIndex (0,4,5),true,(340269/1000000)⟩⟩, .regular ⟨.polynomial 8,[65, 63, 5],⟨areaIndex (2,5,8),true,(308993/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[58, 50, 8, 70, 2],⟨areaIndex (0,2,3),false,(852343/1000000)⟩⟩, .regular ⟨.polynomial 10,[76, 67, 9, 4, 57],⟨areaIndex (0,2,7),true,(102749/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[77, 62, 73, 4, 59],⟨areaIndex (2,4,8),true,(29193/200000)⟩⟩, .regular ⟨.polynomial 11,[11, 63, 4, 3, 59],⟨areaIndex (0,5,8),true,(19379/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19379/125000)⟩, ⟨areaIndex (2,4,8),true,(29193/200000)⟩, ⟨areaIndex (0,2,7),true,(102749/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(852343/1000000)⟩, ⟨areaIndex (2,5,8),true,(308993/1000000)⟩, ⟨areaIndex (0,4,5),true,(340269/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(349311/500000)⟩, ⟨areaIndex (2,4,7),true,(7797/62500)⟩, ⟨areaIndex (0,5,8),true,(154269/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(78701/125000)⟩, ⟨areaIndex (5,7,8),true,(122993/1000000)⟩, ⟨areaIndex (4,7,8),true,(24693/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 3,[75, 0, 64],⟨areaIndex (0,4,5),true,(42629/125000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(42629/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 75, 78, 4, 77, 3, 68],⟨areaIndex (4,7,8),true,(98779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 76, 79, 5, 3, 7, 68],⟨areaIndex (5,7,8),true,(24667/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[65, 68, 4, 79, 2, 64],⟨areaIndex (2,5,8),false,(629371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[65, 69, 9, 6, 3, 4],⟨areaIndex (0,5,8),true,(38877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 74, 76, 12, 7],⟨areaIndex (2,4,7),true,(124801/1000000)⟩⟩, .regular ⟨.polynomial 6,[75, 4],⟨areaIndex (2,4,5),true,(698629/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 2, 72],⟨areaIndex (0,4,5),true,(85377/250000)⟩⟩, .regular ⟨.polynomial 8,[79, 77, 5],⟨areaIndex (2,5,8),true,(61867/200000)⟩⟩,
   .regular ⟨.polynomial 9,[72, 64, 8, 84, 2],⟨areaIndex (0,2,3),false,(851999/1000000)⟩⟩, .regular ⟨.polynomial 10,[90, 81, 9, 4, 71],⟨areaIndex (0,2,7),true,(12881/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(12881/125000)⟩, ⟨areaIndex (0,2,3),false,(851999/1000000)⟩, ⟨areaIndex (2,5,8),true,(61867/200000)⟩,
   ⟨areaIndex (0,4,5),true,(85377/250000)⟩, ⟨areaIndex (2,4,5),true,(698629/1000000)⟩, ⟨areaIndex (2,4,7),true,(124801/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(38877/250000)⟩, ⟨areaIndex (2,5,8),false,(629371/1000000)⟩, ⟨areaIndex (5,7,8),true,(24667/200000)⟩,
   ⟨areaIndex (4,7,8),true,(98779/1000000)⟩, ⟨areaIndex (0,2,5),true,(42629/125000)⟩, ⟨areaIndex (0,4,5),true,(42629/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[91, 76, 87, 4, 73],⟨areaIndex (2,4,8),true,(72983/500000)⟩⟩, .regular ⟨.polynomial 11,[11, 77, 4, 3, 73],⟨areaIndex (0,5,8),true,(155807/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 0, 78],⟨areaIndex (0,4,5),true,(341807/1000000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(341807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 89, 92, 4, 91, 3, 82],⟨areaIndex (4,7,8),true,(98781/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 90, 93, 5, 3, 7, 82],⟨areaIndex (5,7,8),true,(123469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[79, 82, 4, 93, 2, 78],⟨areaIndex (2,5,8),false,(314639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[79, 83, 9, 6, 3, 4],⟨areaIndex (0,5,8),true,(77997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 88, 90, 12, 7],⟨areaIndex (2,4,7),true,(124821/1000000)⟩⟩, .regular ⟨.polynomial 6,[89, 4],⟨areaIndex (2,4,5),true,(698631/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[97, 2, 86],⟨areaIndex (0,4,5),true,(170997/500000)⟩⟩, .regular ⟨.polynomial 8,[93, 91, 5],⟨areaIndex (2,5,8),true,(309469/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(309469/1000000)⟩, ⟨areaIndex (0,4,5),true,(170997/500000)⟩, ⟨areaIndex (2,4,5),true,(698631/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(124821/1000000)⟩, ⟨areaIndex (0,5,8),true,(77997/500000)⟩, ⟨areaIndex (2,5,8),false,(314639/500000)⟩,
   ⟨areaIndex (5,7,8),true,(123469/1000000)⟩, ⟨areaIndex (4,7,8),true,(98781/1000000)⟩, ⟨areaIndex (0,2,5),true,(341807/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(341807/1000000)⟩, ⟨areaIndex (0,5,8),true,(155807/1000000)⟩, ⟨areaIndex (2,4,8),true,(72983/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[86, 78, 8, 98, 2],⟨areaIndex (0,2,3),false,(170373/200000)⟩⟩, .regular ⟨.polynomial 10,[104, 95, 9, 4, 85],⟨areaIndex (0,2,7),true,(51583/500000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 90, 3, 2, 86],⟨areaIndex (0,5,8),true,(156111/1000000)⟩⟩, .regular ⟨.polynomial 3,[102, 0, 91],⟨areaIndex (0,4,5),true,(342111/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(342111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[4, 102, 105, 3, 104, 16, 95],⟨areaIndex (4,7,8),true,(49391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 103, 106, 4, 3, 6, 95],⟨areaIndex (5,7,8),true,(61761/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[92, 95, 4, 106, 2, 91],⟨areaIndex (2,5,8),false,(314621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[92, 96, 8, 19, 3, 4],⟨areaIndex (0,5,8),true,(19523/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 101, 103, 11, 20],⟨areaIndex (2,4,7),true,(31207/250000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 4],⟨areaIndex (2,4,5),true,(87329/125000)⟩⟩, .regular ⟨.polynomial 7,[110, 2, 99],⟨areaIndex (0,4,5),true,(42773/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(42773/125000)⟩, ⟨areaIndex (2,4,5),true,(87329/125000)⟩, ⟨areaIndex (2,4,7),true,(31207/250000)⟩,
   ⟨areaIndex (0,5,8),true,(19523/125000)⟩, ⟨areaIndex (2,5,8),false,(314621/500000)⟩, ⟨areaIndex (5,7,8),true,(61761/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49391/500000)⟩, ⟨areaIndex (0,2,5),true,(342111/1000000)⟩, ⟨areaIndex (0,4,5),true,(342111/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(156111/1000000)⟩, ⟨areaIndex (0,2,7),true,(51583/500000)⟩, ⟨areaIndex (0,2,3),false,(170373/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[106, 104, 5],⟨areaIndex (2,5,8),true,(154761/500000)⟩⟩, .regular ⟨.polynomial 9,[99, 91, 8, 111, 2],⟨areaIndex (0,2,3),false,(851813/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[117, 108, 9, 4, 98],⟨areaIndex (0,2,7),true,(103211/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 103, 3, 2, 99],⟨areaIndex (0,5,8),true,(156231/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[115, 0, 104],⟨areaIndex (0,4,5),true,(342231/1000000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(342231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[4, 115, 118, 3, 2, 5, 107],⟨areaIndex (5,7,8),true,(123543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[104, 107, 3, 118, 1, 103],⟨areaIndex (2,5,8),false,(629227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[104, 108, 7, 31, 2, 3],⟨areaIndex (0,5,8),true,(7813/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 113, 115, 10, 32],⟨areaIndex (2,4,7),true,(124831/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[121, 1, 110],⟨areaIndex (0,4,5),true,(17113/50000)⟩⟩, .regular ⟨.polynomial 8,[117, 115, 4],⟨areaIndex (2,5,8),true,(309543/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(309543/1000000)⟩, ⟨areaIndex (0,4,5),true,(17113/50000)⟩, ⟨areaIndex (2,4,7),true,(124831/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(7813/50000)⟩, ⟨areaIndex (2,5,8),false,(629227/1000000)⟩, ⟨areaIndex (5,7,8),true,(123543/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(342231/1000000)⟩, ⟨areaIndex (0,4,5),true,(342231/1000000)⟩, ⟨areaIndex (0,5,8),true,(156231/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(103211/1000000)⟩, ⟨areaIndex (0,2,3),false,(851813/1000000)⟩, ⟨areaIndex (2,5,8),true,(154761/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[110, 102, 6, 122, 13],⟨areaIndex (0,2,3),false,(53237/62500)⟩⟩, .regular ⟨.polynomial 10,[128, 119, 7, 3, 109],⟨areaIndex (0,2,7),true,(10323/100000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 114, 3, 2, 110],⟨areaIndex (0,5,8),true,(78139/500000)⟩⟩, .regular ⟨.polynomial 3,[126, 0, 115],⟨areaIndex (0,4,5),true,(171139/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(171139/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[4, 126, 129, 3, 2, 5, 118],⟨areaIndex (5,7,8),true,(123551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[115, 118, 3, 129, 1, 114],⟨areaIndex (2,5,8),false,(629221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[115, 119, 7, 42, 2, 3],⟨areaIndex (0,5,8),true,(156289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 124, 126, 21, 43],⟨areaIndex (2,4,7),true,(124833/1000000)⟩⟩, .regular ⟨.polynomial 7,[132, 1, 121],⟨areaIndex (0,4,5),true,(342289/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[128, 126, 4],⟨areaIndex (2,5,8),true,(309551/1000000)⟩⟩, .regular ⟨.polynomial 9,[121, 113, 6, 133, 24],⟨areaIndex (0,2,3),false,(106473/125000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(106473/125000)⟩, ⟨areaIndex (2,5,8),true,(309551/1000000)⟩, ⟨areaIndex (0,4,5),true,(342289/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(124833/1000000)⟩, ⟨areaIndex (0,5,8),true,(156289/1000000)⟩, ⟨areaIndex (2,5,8),false,(629221/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(123551/1000000)⟩, ⟨areaIndex (0,2,5),true,(171139/500000)⟩, ⟨areaIndex (0,4,5),true,(171139/500000)⟩,
   ⟨areaIndex (0,5,8),true,(78139/500000)⟩, ⟨areaIndex (0,2,7),true,(10323/100000)⟩, ⟨areaIndex (0,2,3),false,(53237/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[139, 130, 7, 3, 120],⟨areaIndex (0,2,7),true,(103237/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 125, 3, 2, 121],⟨areaIndex (0,5,8),true,(19537/125000)⟩⟩,
   .regular ⟨.polynomial 3,[137, 0, 126],⟨areaIndex (0,4,5),true,(42787/125000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(42787/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[4, 137, 140, 3, 1, 29, 131],⟨areaIndex (4,5,7),true,(331727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[125, 129, 6, 52, 1, 2],⟨areaIndex (0,5,8),true,(156301/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156301/1000000)⟩, ⟨areaIndex (4,5,7),true,(331727/1000000)⟩, ⟨areaIndex (0,2,5),true,(42787/125000)⟩,
   ⟨areaIndex (0,4,5),true,(42787/125000)⟩, ⟨areaIndex (0,5,8),true,(19537/125000)⟩, ⟨areaIndex (0,2,7),true,(103237/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(42787/125000)⟩, ⟨areaIndex (0,5,8),true,(156301/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(87329/125000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(331727/1000000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmStage1
