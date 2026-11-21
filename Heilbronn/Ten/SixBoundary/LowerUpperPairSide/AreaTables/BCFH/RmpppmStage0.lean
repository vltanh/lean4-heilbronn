module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(837971/1000000)), ((21139/200000),(57397/100000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(192827/250000)), ((119863/1000000),(667273/1000000)), ((21133/200000),(192827/250000)), ((35959/100000),(907/1000)), ((71/100),(1)), ((119863/1000000),(743661/1000000))]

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
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(53829/125000)⟩,
   ⟨areaIndex (0,2,3),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898825378733/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (53829/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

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

def relation10 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,5,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,2,3,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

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
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 11, 5],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 1,[24, 6, 20, 14, 3],⟨areaIndex (2,4,8),true,(134797/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[23, 7, 21, 13, 1],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 0, 8],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 5,[14],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[10, 21, 26, 28, 25, 4, 14],⟨areaIndex (4,7,8),true,(24331/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[11, 22, 27, 29, 4, 18, 13],⟨areaIndex (5,7,8),true,(113159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 13, 19, 6, 3, 4],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.polynomial 6,[19, 2],⟨areaIndex (2,4,5),true,(348587/500000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 1, 15],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩, .regular ⟨.polynomial 8,[23, 21, 3],⟨areaIndex (2,5,8),true,(299159/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(299159/1000000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩, ⟨areaIndex (2,4,5),true,(348587/500000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (5,7,8),true,(113159/1000000)⟩, ⟨areaIndex (4,7,8),true,(24331/250000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (2,4,8),true,(134797/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[15, 6, 7, 29, 2],⟨areaIndex (0,2,3),false,(862813/1000000)⟩⟩, .regular ⟨.polynomial 1,[36, 18, 32, 3, 15],⟨areaIndex (2,4,8),true,(67589/500000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 19, 3, 2, 15],⟨areaIndex (0,5,8),true,(134699/1000000)⟩⟩, .regular ⟨.polynomial 3,[34, 0, 20],⟨areaIndex (0,4,5),true,(320699/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(320699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[4, 32, 37, 39, 36, 3, 25],⟨areaIndex (4,7,8),true,(48773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 33, 38, 40, 3, 6, 24],⟨areaIndex (5,7,8),true,(23943/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[20, 24, 7, 5, 2, 3],⟨areaIndex (0,5,8),true,(142659/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[30, 2],⟨areaIndex (2,4,5),true,(174349/250000)⟩⟩, .regular ⟨.polynomial 7,[40, 1, 26],⟨areaIndex (0,4,5),true,(328659/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 32, 3],⟨areaIndex (2,5,8),true,(61143/200000)⟩⟩, .regular ⟨.polynomial 9,[26, 17, 6, 40, 2],⟨areaIndex (0,2,3),false,(428479/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(428479/500000)⟩, ⟨areaIndex (2,5,8),true,(61143/200000)⟩, ⟨areaIndex (0,4,5),true,(328659/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(174349/250000)⟩, ⟨areaIndex (0,5,8),true,(142659/1000000)⟩, ⟨areaIndex (5,7,8),true,(23943/200000)⟩,
   ⟨areaIndex (4,7,8),true,(48773/500000)⟩, ⟨areaIndex (0,2,5),true,(320699/1000000)⟩, ⟨areaIndex (0,4,5),true,(320699/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(134699/1000000)⟩, ⟨areaIndex (2,4,8),true,(67589/500000)⟩, ⟨areaIndex (0,2,3),false,(862813/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[47, 29, 43, 3, 26],⟨areaIndex (2,4,8),true,(33801/250000)⟩⟩, .regular ⟨.polynomial 10,[8, 30, 3, 2, 26],⟨areaIndex (0,5,8),true,(36951/250000)⟩⟩,
   .regular ⟨.polynomial 3,[45, 0, 31],⟨areaIndex (0,4,5),true,(83451/250000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(83451/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[4, 43, 48, 50, 47, 3, 36],⟨areaIndex (4,7,8),true,(4879/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 44, 49, 51, 3, 6, 35],⟨areaIndex (5,7,8),true,(7627/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[32, 35, 4, 49, 2, 31],⟨areaIndex (2,5,8),false,(630237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[32, 36, 8, 6, 3, 4],⟨areaIndex (0,5,8),true,(150971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[32, 37, 38, 40, 56, 55, 4],⟨areaIndex (0,2,8),true,(4873/15625)⟩⟩, .regular ⟨.polynomial 6,[43, 4],⟨areaIndex (2,4,5),true,(69743/100000)⟩⟩,
   .regular ⟨.polynomial 7,[53, 2, 39],⟨areaIndex (0,4,5),true,(336971/1000000)⟩⟩, .regular ⟨.polynomial 8,[47, 45, 5],⟨areaIndex (2,5,8),true,(4813/15625)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(4813/15625)⟩, ⟨areaIndex (0,4,5),true,(336971/1000000)⟩, ⟨areaIndex (2,4,5),true,(69743/100000)⟩,
   ⟨areaIndex (0,2,8),true,(4873/15625)⟩, ⟨areaIndex (0,5,8),true,(150971/1000000)⟩, ⟨areaIndex (2,5,8),false,(630237/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(7627/62500)⟩, ⟨areaIndex (4,7,8),true,(4879/50000)⟩, ⟨areaIndex (0,2,5),true,(83451/250000)⟩,
   ⟨areaIndex (0,4,5),true,(83451/250000)⟩, ⟨areaIndex (0,5,8),true,(36951/250000)⟩, ⟨areaIndex (2,4,8),true,(33801/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[39, 30, 8, 53, 2],⟨areaIndex (0,2,3),false,(854691/1000000)⟩⟩, .regular ⟨.polynomial 11,[9, 47, 4, 49, 6],⟨areaIndex (0,2,7),true,(47639/500000)⟩⟩,
   .regular ⟨.polynomial 1,[61, 43, 57, 4, 40],⟨areaIndex (2,4,8),true,(16901/125000)⟩⟩, .regular ⟨.polynomial 10,[11, 44, 4, 3, 40],⟨areaIndex (0,5,8),true,(30591/200000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 60, 55],⟨areaIndex (0,2,3),true,(140639/500000)⟩⟩, .regular ⟨.polynomial 3,[60, 1, 46],⟨areaIndex (0,4,5),true,(67791/200000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(67791/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[6, 58, 63, 5, 62, 4, 51],⟨areaIndex (4,7,8),true,(12199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[7, 59, 64, 6, 4, 8, 50],⟨areaIndex (5,7,8),true,(122921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[47, 50, 5, 64, 2, 46],⟨areaIndex (2,5,8),false,(31481/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[47, 51, 10, 7, 3, 4],⟨areaIndex (0,5,8),true,(154191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[47, 52, 53, 55, 6, 70, 4],⟨areaIndex (0,2,8),true,(62849/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(62849/200000)⟩, ⟨areaIndex (0,5,8),true,(154191/1000000)⟩, ⟨areaIndex (2,5,8),false,(31481/50000)⟩,
   ⟨areaIndex (5,7,8),true,(122921/1000000)⟩, ⟨areaIndex (4,7,8),true,(12199/125000)⟩, ⟨areaIndex (0,2,5),true,(67791/200000)⟩,
   ⟨areaIndex (0,4,5),true,(67791/200000)⟩, ⟨areaIndex (0,2,3),true,(140639/500000)⟩, ⟨areaIndex (0,5,8),true,(30591/200000)⟩,
   ⟨areaIndex (2,4,8),true,(16901/125000)⟩, ⟨areaIndex (0,2,7),true,(47639/500000)⟩, ⟨areaIndex (0,2,3),false,(854691/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[58, 4],⟨areaIndex (2,4,5),true,(348721/500000)⟩⟩, .regular ⟨.polynomial 7,[68, 2, 54],⟨areaIndex (0,4,5),true,(340191/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[62, 60, 5],⟨areaIndex (2,5,8),true,(308921/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 45, 8, 68, 2],⟨areaIndex (0,2,3),false,(426901/500000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 62, 4, 64, 6],⟨areaIndex (0,2,7),true,(48241/500000)⟩⟩, .regular ⟨.polynomial 1,[76, 58, 72, 4, 55],⟨areaIndex (2,4,8),true,(13521/100000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 59, 4, 3, 55],⟨areaIndex (0,5,8),true,(77483/500000)⟩⟩, .regular ⟨.polynomial 12,[2, 75, 70],⟨areaIndex (0,2,3),true,(141241/500000)⟩⟩,
   .regular ⟨.polynomial 3,[75, 1, 61],⟨areaIndex (0,4,5),true,(170483/500000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(170483/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[6, 73, 78, 5, 77, 4, 66],⟨areaIndex (4,7,8),true,(97597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[7, 74, 79, 6, 4, 8, 65],⟨areaIndex (5,7,8),true,(30817/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(30817/250000)⟩, ⟨areaIndex (4,7,8),true,(97597/1000000)⟩, ⟨areaIndex (0,2,5),true,(170483/500000)⟩,
   ⟨areaIndex (0,4,5),true,(170483/500000)⟩, ⟨areaIndex (0,2,3),true,(141241/500000)⟩, ⟨areaIndex (0,5,8),true,(77483/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13521/100000)⟩, ⟨areaIndex (0,2,7),true,(48241/500000)⟩, ⟨areaIndex (0,2,3),false,(426901/500000)⟩,
   ⟨areaIndex (2,5,8),true,(308921/1000000)⟩, ⟨areaIndex (0,4,5),true,(340191/1000000)⟩, ⟨areaIndex (2,4,5),true,(348721/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[62, 65, 5, 79, 2, 61],⟨areaIndex (2,5,8),false,(629379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[62, 66, 10, 7, 3, 4],⟨areaIndex (0,5,8),true,(3109/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[62, 67, 68, 70, 6, 85, 4],⟨areaIndex (0,2,8),true,(63077/200000)⟩⟩, .regular ⟨.polynomial 6,[73, 4],⟨areaIndex (2,4,5),true,(697447/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[83, 2, 69],⟨areaIndex (0,4,5),true,(6829/20000)⟩⟩, .regular ⟨.polynomial 8,[77, 75, 5],⟨areaIndex (2,5,8),true,(77317/250000)⟩⟩,
   .regular ⟨.polynomial 9,[69, 60, 8, 83, 2],⟨areaIndex (0,2,3),false,(426727/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 77, 4, 79, 6],⟨areaIndex (0,2,7),true,(19397/200000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 73, 3, 2, 69],⟨areaIndex (0,5,8),true,(77877/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 89, 84],⟨areaIndex (0,2,3),true,(56597/200000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 1, 75],⟨areaIndex (0,4,5),true,(170877/500000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(170877/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(170877/500000)⟩, ⟨areaIndex (0,4,5),true,(170877/500000)⟩, ⟨areaIndex (0,2,3),true,(56597/200000)⟩,
   ⟨areaIndex (0,5,8),true,(77877/500000)⟩, ⟨areaIndex (0,2,7),true,(19397/200000)⟩, ⟨areaIndex (0,2,3),false,(426727/500000)⟩,
   ⟨areaIndex (2,5,8),true,(77317/250000)⟩, ⟨areaIndex (0,4,5),true,(6829/20000)⟩, ⟨areaIndex (2,4,5),true,(697447/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63077/200000)⟩, ⟨areaIndex (0,5,8),true,(3109/20000)⟩, ⟨areaIndex (2,5,8),false,(629379/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[5, 87, 92, 4, 91, 18, 80],⟨areaIndex (4,7,8),true,(97599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 88, 93, 5, 4, 7, 79],⟨areaIndex (5,7,8),true,(30851/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[76, 79, 5, 93, 2, 75],⟨areaIndex (2,5,8),false,(157321/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[76, 80, 9, 21, 3, 4],⟨areaIndex (0,5,8),true,(19493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[76, 81, 82, 84, 6, 99, 4],⟨areaIndex (0,2,8),true,(157927/500000)⟩⟩, .regular ⟨.polynomial 6,[87, 4],⟨areaIndex (2,4,5),true,(697449/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[97, 2, 83],⟨areaIndex (0,4,5),true,(42743/125000)⟩⟩, .regular ⟨.polynomial 8,[91, 89, 5],⟨areaIndex (2,5,8),true,(77351/250000)⟩⟩,
   .regular ⟨.polynomial 9,[83, 74, 8, 97, 2],⟨areaIndex (0,2,3),false,(426659/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 91, 4, 93, 6],⟨areaIndex (0,2,7),true,(19437/200000)⟩⟩,
   .regular ⟨.polynomial 1,[105, 87, 101, 4, 84],⟨areaIndex (2,4,8),true,(135211/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 88, 4, 3, 84],⟨areaIndex (0,5,8),true,(156063/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(156063/1000000)⟩, ⟨areaIndex (2,4,8),true,(135211/1000000)⟩, ⟨areaIndex (0,2,7),true,(19437/200000)⟩,
   ⟨areaIndex (0,2,3),false,(426659/500000)⟩, ⟨areaIndex (2,5,8),true,(77351/250000)⟩, ⟨areaIndex (0,4,5),true,(42743/125000)⟩,
   ⟨areaIndex (2,4,5),true,(697449/1000000)⟩, ⟨areaIndex (0,2,8),true,(157927/500000)⟩, ⟨areaIndex (0,5,8),true,(19493/125000)⟩,
   ⟨areaIndex (2,5,8),false,(157321/250000)⟩, ⟨areaIndex (5,7,8),true,(30851/250000)⟩, ⟨areaIndex (4,7,8),true,(97599/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[2, 104, 99],⟨areaIndex (0,2,3),true,(56637/200000)⟩⟩, .regular ⟨.polynomial 3,[104, 1, 90],⟨areaIndex (0,4,5),true,(342063/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(342063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[6, 102, 107, 5, 106, 4, 95],⟨areaIndex (4,7,8),true,(61/625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[7, 103, 108, 6, 4, 8, 94],⟨areaIndex (5,7,8),true,(61729/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[91, 94, 5, 108, 2, 90],⟨areaIndex (2,5,8),false,(629247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[91, 95, 10, 7, 3, 4],⟨areaIndex (0,5,8),true,(156137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[91, 96, 97, 99, 6, 114, 4],⟨areaIndex (0,2,8),true,(316039/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[102, 4],⟨areaIndex (2,4,5),true,(13949/20000)⟩⟩, .regular ⟨.polynomial 7,[112, 2, 98],⟨areaIndex (0,4,5),true,(342137/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[106, 104, 5],⟨areaIndex (2,5,8),true,(154729/500000)⟩⟩, .regular ⟨.polynomial 9,[98, 89, 8, 112, 2],⟨areaIndex (0,2,3),false,(53329/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(53329/62500)⟩, ⟨areaIndex (2,5,8),true,(154729/500000)⟩, ⟨areaIndex (0,4,5),true,(342137/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(13949/20000)⟩, ⟨areaIndex (0,2,8),true,(316039/1000000)⟩, ⟨areaIndex (0,5,8),true,(156137/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(629247/1000000)⟩, ⟨areaIndex (5,7,8),true,(61729/500000)⟩, ⟨areaIndex (4,7,8),true,(61/625)⟩,
   ⟨areaIndex (0,2,5),true,(342063/1000000)⟩, ⟨areaIndex (0,4,5),true,(342063/1000000)⟩, ⟨areaIndex (0,2,3),true,(56637/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 11,[9, 106, 4, 108, 6],⟨areaIndex (0,2,7),true,(6079/62500)⟩⟩, .regular ⟨.polynomial 10,[10, 102, 3, 2, 98],⟨areaIndex (0,5,8),true,(19523/125000)⟩⟩,
   .regular ⟨.polynomial 12,[1, 118, 113],⟨areaIndex (0,2,3),true,(4426/15625)⟩⟩, .regular ⟨.polynomial 3,[118, 1, 104],⟨areaIndex (0,4,5),true,(42773/125000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(42773/125000)⟩⟩, .regular ⟨.polynomial 13,[8],⟨areaIndex (2,3,4),false,(6051/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 117, 122, 5, 4, 7, 108],⟨areaIndex (5,7,8),true,(123479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[105, 108, 5, 122, 2, 104],⟨areaIndex (2,5,8),false,(629233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[105, 109, 9, 21, 3, 4],⟨areaIndex (0,5,8),true,(78107/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[105, 110, 111, 113, 6, 128, 4],⟨areaIndex (0,2,8),true,(19757/62500)⟩⟩,
   .regular ⟨.polynomial 7,[125, 1, 111],⟨areaIndex (0,4,5),true,(171107/500000)⟩⟩, .regular ⟨.polynomial 8,[119, 117, 4],⟨areaIndex (2,5,8),true,(309479/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(309479/1000000)⟩, ⟨areaIndex (0,4,5),true,(171107/500000)⟩, ⟨areaIndex (0,2,8),true,(19757/62500)⟩,
   ⟨areaIndex (0,5,8),true,(78107/500000)⟩, ⟨areaIndex (2,5,8),false,(629233/1000000)⟩, ⟨areaIndex (5,7,8),true,(123479/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(6051/20000)⟩, ⟨areaIndex (0,2,5),true,(42773/125000)⟩, ⟨areaIndex (0,4,5),true,(42773/125000)⟩,
   ⟨areaIndex (0,2,3),true,(4426/15625)⟩, ⟨areaIndex (0,5,8),true,(19523/125000)⟩, ⟨areaIndex (0,2,7),true,(6079/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 9,[111, 102, 7, 125, 15],⟨areaIndex (0,2,3),false,(213311/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 119, 3, 121, 5],⟨areaIndex (0,2,7),true,(19459/200000)⟩⟩,
   .regular ⟨.polynomial 14,[126, 117, 124, 119, 8],⟨areaIndex (3,5,9),true,(213623/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 116, 4, 3, 112],⟨areaIndex (0,5,8),true,(19529/125000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 132, 127],⟨areaIndex (0,2,3),true,(56659/200000)⟩⟩, .regular ⟨.polynomial 3,[132, 1, 118],⟨areaIndex (0,4,5),true,(42779/125000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(42779/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[6, 130, 135, 5, 3, 7, 121],⟨areaIndex (5,7,8),true,(123487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[118, 121, 4, 135, 1, 117],⟨areaIndex (2,5,8),false,(629227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[118, 122, 9, 34, 2, 3],⟨areaIndex (0,5,8),true,(39061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 128, 130, 25, 35],⟨areaIndex (2,4,7),true,(123067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[119, 124, 125, 127, 6, 142, 4],⟨areaIndex (0,2,8),true,(316141/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(316141/1000000)⟩, ⟨areaIndex (2,4,7),true,(123067/1000000)⟩, ⟨areaIndex (0,5,8),true,(39061/250000)⟩,
   ⟨areaIndex (2,5,8),false,(629227/1000000)⟩, ⟨areaIndex (5,7,8),true,(123487/1000000)⟩, ⟨areaIndex (0,2,5),true,(42779/125000)⟩,
   ⟨areaIndex (0,4,5),true,(42779/125000)⟩, ⟨areaIndex (0,2,3),true,(56659/200000)⟩, ⟨areaIndex (0,5,8),true,(19529/125000)⟩,
   ⟨areaIndex (3,5,9),true,(213623/1000000)⟩, ⟨areaIndex (0,2,7),true,(19459/200000)⟩, ⟨areaIndex (0,2,3),false,(213311/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 7,[139, 2, 125],⟨areaIndex (0,4,5),true,(85561/250000)⟩⟩, .regular ⟨.polynomial 8,[133, 131, 5],⟨areaIndex (2,5,8),true,(309487/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[125, 116, 7, 139, 29],⟨areaIndex (0,2,3),false,(213309/250000)⟩⟩, .regular ⟨.polynomial 11,[8, 133, 3, 135, 6],⟨areaIndex (0,2,7),true,(97307/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[9, 129, 3, 2, 125],⟨areaIndex (0,5,8),true,(156251/1000000)⟩⟩, .regular ⟨.polynomial 3,[144, 0, 130],⟨areaIndex (0,4,5),true,(342251/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (0,2,5),true,(342251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[4, 142, 147, 3, 1, 34, 136],⟨areaIndex (4,5,7),true,(331503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[5, 143, 148, 4, 3, 6, 134],⟨areaIndex (5,7,8),true,(12349/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[131, 134, 4, 148, 2, 130],⟨areaIndex (2,5,8),false,(25169/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,5, true⟩,[131, 2, 142, 11, 3, 4],⟨areaIndex (0,5,7),true,(164803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[132, 136, 9, 48, 4, 5],⟨areaIndex (0,5,8),true,(31251/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(31251/200000)⟩, ⟨areaIndex (0,5,7),true,(164803/1000000)⟩, ⟨areaIndex (2,5,8),false,(25169/40000)⟩,
   ⟨areaIndex (5,7,8),true,(12349/100000)⟩, ⟨areaIndex (4,5,7),true,(331503/1000000)⟩, ⟨areaIndex (0,2,5),true,(342251/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(342251/1000000)⟩, ⟨areaIndex (0,5,8),true,(156251/1000000)⟩, ⟨areaIndex (0,2,7),true,(97307/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(213309/250000)⟩, ⟨areaIndex (2,5,8),true,(309487/1000000)⟩, ⟨areaIndex (0,4,5),true,(85561/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 3, 142, 144, 39, 49],⟨areaIndex (2,4,7),true,(30767/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(30767/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(342251/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(164803/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(31251/200000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(6051/20000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(13949/20000)⟩, ⟨areaIndex (2,4,7),true,(30767/250000)⟩,
   ⟨areaIndex (2,4,8),true,(135211/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(213623/1000000)⟩, ⟨areaIndex (4,5,7),true,(331503/1000000)⟩, ⟨areaIndex (4,7,8),true,(61/625)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpppmStage0
