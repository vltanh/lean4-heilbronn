module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123580509/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123580509/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def terms3 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def relation6 : Relation := .fan (1,2,3) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .fan (0,3,5) 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (0,5,7) 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 8 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   clause3_holds S hbox hs,
   clause4_holds S hs,
   clause5_holds S hs,
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 17, 11],⟨areaIndex (2,5,7),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[22, 18, 21, 19, 4],⟨areaIndex (3,5,7),true,(74687/500000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 9, 16, 0, 1],⟨areaIndex (3,5,8),true,(100633/1000000)⟩⟩, .regular ⟨.polynomial 3,[15],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[27],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 5,[17],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[11, 3, 31, 33, 37, 29, 1],⟨areaIndex (1,2,8),true,(132307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[11, 16, 31, 35, 38, 30, 29],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[11, 25, 28, 0, 3, 2],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[3, 6, 23, 25, 40, 39, 38],⟨areaIndex (0,1,8),true,(98963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[4, 7, 24, 26, 10, 6],⟨areaIndex (3,8,9),false,(673939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 18, 24, 25, 29, 9],⟨areaIndex (3,5,8),true,(31297/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31297/250000)⟩, ⟨areaIndex (3,8,9),false,(673939/1000000)⟩, ⟨areaIndex (0,1,8),true,(98963/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (1,2,8),true,(132307/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(100633/1000000)⟩, ⟨areaIndex (3,5,7),true,(74687/500000)⟩, ⟨areaIndex (2,5,7),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 18, 21, 22, 35, 5, 34],⟨areaIndex (1,2,7),true,(124091/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 33, 30],⟨areaIndex (1,2,3),true,(310091/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(310091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[20, 3, 40, 42, 46, 1, 0],⟨areaIndex (1,2,8),true,(69439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[19, 33, 36, 3, 1, 10],⟨areaIndex (2,5,7),false,(15559/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[11, 5, 31, 33, 17, 13],⟨areaIndex (3,8,9),false,(166503/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 25, 31, 32, 36, 16],⟨areaIndex (3,5,8),true,(63013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 25, 28, 29, 5, 3, 41],⟨areaIndex (1,2,7),true,(3243/25000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 40, 37],⟨areaIndex (1,2,3),true,(7893/25000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(7893/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[27, 3, 47, 49, 53, 1, 0],⟨areaIndex (1,2,8),true,(140067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[26, 40, 43, 3, 1, 17],⟨areaIndex (2,5,7),false,(310803/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(310803/500000)⟩, ⟨areaIndex (1,2,8),true,(140067/1000000)⟩, ⟨areaIndex (1,2,5),true,(7893/25000)⟩,
   ⟨areaIndex (1,2,3),true,(7893/25000)⟩, ⟨areaIndex (1,2,7),true,(3243/25000)⟩, ⟨areaIndex (3,5,8),true,(63013/500000)⟩,
   ⟨areaIndex (3,8,9),false,(166503/250000)⟩, ⟨areaIndex (2,5,7),false,(15559/25000)⟩, ⟨areaIndex (1,2,8),true,(69439/500000)⟩,
   ⟨areaIndex (1,2,5),true,(310091/1000000)⟩, ⟨areaIndex (1,2,3),true,(310091/1000000)⟩, ⟨areaIndex (1,2,7),true,(124091/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[18, 5, 38, 40, 24, 20],⟨areaIndex (3,8,9),false,(332871/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 32, 38, 39, 43, 23],⟨areaIndex (3,5,8),true,(126179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 32, 35, 36, 5, 3, 48],⟨areaIndex (1,2,7),true,(130687/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 47, 44],⟨areaIndex (1,2,3),true,(316687/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(316687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[34, 3, 54, 56, 60, 1, 0],⟨areaIndex (1,2,8),true,(140271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[33, 47, 50, 3, 1, 24],⟨areaIndex (2,5,7),false,(155369/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[25, 5, 45, 47, 31, 27],⟨areaIndex (3,8,9),false,(166423/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 39, 45, 46, 50, 30],⟨areaIndex (3,5,8),true,(25241/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 39, 42, 43, 5, 3, 55],⟨areaIndex (1,2,7),true,(130853/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 54, 51],⟨areaIndex (1,2,3),true,(316853/1000000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(316853/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(316853/1000000)⟩, ⟨areaIndex (1,2,3),true,(316853/1000000)⟩, ⟨areaIndex (1,2,7),true,(130853/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(25241/200000)⟩, ⟨areaIndex (3,8,9),false,(166423/250000)⟩, ⟨areaIndex (2,5,7),false,(155369/250000)⟩,
   ⟨areaIndex (1,2,8),true,(140271/1000000)⟩, ⟨areaIndex (1,2,5),true,(316687/1000000)⟩, ⟨areaIndex (1,2,3),true,(316687/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(130687/1000000)⟩, ⟨areaIndex (3,5,8),true,(126179/1000000)⟩, ⟨areaIndex (3,8,9),false,(332871/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[41, 3, 61, 63, 67, 1, 0],⟨areaIndex (1,2,8),true,(140307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[40, 54, 57, 3, 1, 31],⟨areaIndex (2,5,7),false,(310727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[32, 5, 52, 54, 38, 34],⟨areaIndex (3,8,9),false,(166421/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 46, 52, 53, 57, 37],⟨areaIndex (3,5,8),true,(12621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 46, 49, 50, 5, 3, 62],⟨areaIndex (1,2,7),true,(65441/500000)⟩⟩, .regular ⟨.polynomial 6,[0, 61, 58],⟨areaIndex (1,2,3),true,(158441/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(158441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[48, 3, 68, 70, 74, 1, 0],⟨areaIndex (1,2,8),true,(140313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[38, 4, 58, 60, 44, 40],⟨areaIndex (3,8,9),false,(332841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 51, 54, 55, 3, 1, 67],⟨areaIndex (1,2,7),true,(130887/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 66, 63],⟨areaIndex (1,2,3),true,(316887/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 62, 69, 65, 50],⟨areaIndex (2,5,9),true,(16933/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(16933/125000)⟩, ⟨areaIndex (1,2,3),true,(316887/1000000)⟩, ⟨areaIndex (1,2,7),true,(130887/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(332841/500000)⟩, ⟨areaIndex (1,2,8),true,(140313/1000000)⟩, ⟨areaIndex (1,2,5),true,(158441/500000)⟩,
   ⟨areaIndex (1,2,3),true,(158441/500000)⟩, ⟨areaIndex (1,2,7),true,(65441/500000)⟩, ⟨areaIndex (3,5,8),true,(12621/100000)⟩,
   ⟨areaIndex (3,8,9),false,(166421/250000)⟩, ⟨areaIndex (2,5,7),false,(310727/500000)⟩, ⟨areaIndex (1,2,8),true,(140307/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[1, 73, 66, 38, 5, 75, 50],⟨areaIndex (0,2,8),true,(128887/1000000)⟩⟩, .regular ⟨.polynomial 4,[2],⟨areaIndex (1,2,5),true,(316887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[55, 10, 75, 77, 81, 3, 0],⟨areaIndex (1,2,8),true,(70157/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 68, 71, 5, 41, 2, 78],⟨areaIndex (0,7,8),true,(6163/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[55, 69, 72, 6, 2, 46],⟨areaIndex (2,5,7),false,(621449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 60, 66, 67, 71, 51],⟨areaIndex (3,5,8),true,(126211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[9, 60, 63, 64, 7, 3, 76],⟨areaIndex (1,2,7),true,(16361/125000)⟩⟩, .regular ⟨.polynomial 9,[82, 80, 1],⟨areaIndex (0,3,5),true,(312211/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 4, 63],⟨areaIndex (0,5,7),true,(4447/15625)⟩⟩, .regular ⟨.polynomial 6,[2, 77, 74],⟨areaIndex (1,2,3),true,(39611/125000)⟩⟩,
   .regular ⟨.polynomial 11,[87, 76, 2, 8, 60],⟨areaIndex (0,2,5),true,(1651/10000)⟩⟩, .regular ⟨.polynomial 12,[86, 11, 67, 0, 85, 73, 53],⟨areaIndex (0,8,9),true,(93283/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(93283/1000000)⟩, ⟨areaIndex (0,2,5),true,(1651/10000)⟩, ⟨areaIndex (1,2,3),true,(39611/125000)⟩,
   ⟨areaIndex (0,5,7),true,(4447/15625)⟩, ⟨areaIndex (0,3,5),true,(312211/1000000)⟩, ⟨areaIndex (1,2,7),true,(16361/125000)⟩,
   ⟨areaIndex (3,5,8),true,(126211/1000000)⟩, ⟨areaIndex (2,5,7),false,(621449/1000000)⟩, ⟨areaIndex (0,7,8),true,(6163/62500)⟩,
   ⟨areaIndex (1,2,8),true,(70157/500000)⟩, ⟨areaIndex (1,2,5),true,(316887/1000000)⟩, ⟨areaIndex (0,2,8),true,(128887/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(312211/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(4447/15625)⟩, ⟨areaIndex (0,8,9),true,(93283/1000000)⟩, ⟨areaIndex (1,2,3),true,(39611/125000)⟩,
   ⟨areaIndex (1,2,7),true,(16361/125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,7),true,(74687/500000)⟩, ⟨areaIndex (3,5,8),true,(126211/1000000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hb4 := replay_sound hs hx hr hb3 steps3_checked
  have hb5 := replay_sound hs hx hr hb4 steps4_checked
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmStage0
