module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpppmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((79249/250000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((421369/1000000),(907/1000)), ((119863/1000000),(793217/1000000)), ((21133/200000),(645551/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(288731/500000))]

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(141146929887/250000000000)⟩, ⟨areaIndex (3,4,5),false,(72702751619/125000000000)⟩, ⟨areaIndex (2,3,4),false,(169472157/250000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(79249/250000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(52297248381/125000000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(41800444489/125000000000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (141146929887/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (72702751619/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (169472157/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (52297248381/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (41800444489/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 0 2 3 4 7 9

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 7 9 2 3 4 5

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .affine (0,2,3,7)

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

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,2,3) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 7 9 0 2 3 5

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .fan (2,4,5) 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 2 3 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 7 0 2 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,3,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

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
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 7, 15, 9, 1],⟨areaIndex (2,5,8),true,(7349/62500)⟩⟩, .regular ⟨.polynomial 1,[13, 24, 7, 26, 9, 25, 1],⟨areaIndex (0,2,7),true,(2909/25000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 16, 17, 10, 19, 8, 4],⟨areaIndex (5,7,9),true,(69581/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 25, 19],⟨areaIndex (0,2,3),true,(7559/25000)⟩⟩,
   .regular ⟨.polynomial 4,[25],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 5,[18],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 6,[24],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[8, 14, 16, 18, 9, 1],⟨areaIndex (2,3,8),false,(598821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[8, 14, 16, 20, 4, 32, 31],⟨areaIndex (0,2,7),true,(669/4000)⟩⟩, .regular ⟨.polynomial 7,[0, 31, 25],⟨areaIndex (0,2,3),true,(1413/4000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 23, 31, 27, 3],⟨areaIndex (0,3,5),true,(269859/1000000)⟩⟩, .regular ⟨.polynomial 9,[1, 18, 28, 31, 6, 22, 15],⟨areaIndex (2,4,8),true,(55507/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(55507/500000)⟩, ⟨areaIndex (0,3,5),true,(269859/1000000)⟩, ⟨areaIndex (0,2,3),true,(1413/4000)⟩,
   ⟨areaIndex (0,2,7),true,(669/4000)⟩, ⟨areaIndex (2,3,8),false,(598821/1000000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(7559/25000)⟩,
   ⟨areaIndex (5,7,9),true,(69581/500000)⟩, ⟨areaIndex (0,2,7),true,(2909/25000)⟩, ⟨areaIndex (2,5,8),true,(7349/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[2, 9, 1, 26, 7, 20, 6],⟨areaIndex (0,7,9),true,(138977/1000000)⟩⟩, .regular ⟨.polynomial 11,[1, 12, 20],⟨areaIndex (2,4,5),true,(160799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[17, 21, 33, 34, 1, 20, 11],⟨areaIndex (7,8,9),true,(104043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[16, 22, 24, 26, 5, 39, 10],⟨areaIndex (0,2,8),true,(299731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[17, 23, 25, 27, 33, 2],⟨areaIndex (2,5,8),true,(1479/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[17, 23, 25, 29, 7, 41, 40],⟨areaIndex (0,2,7),true,(175633/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 40, 34],⟨areaIndex (0,2,3),true,(361633/1000000)⟩⟩, .regular ⟨.polynomial 12,[7, 2, 26],⟨areaIndex (2,4,5),true,(161167/500000)⟩⟩,
   .regular ⟨.polynomial 0,[37, 27, 0, 29, 21],⟨areaIndex (2,5,8),true,(59219/500000)⟩⟩, .regular ⟨.polynomial 13,[39, 40, 34, 5, 38, 41, 14],⟨areaIndex (0,3,8),true,(205937/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 29, 39, 42, 17, 33, 26],⟨areaIndex (2,4,8),true,(1119/10000)⟩⟩, .regular ⟨.polynomial 14,[4, 8, 1, 37, 7, 31, 15],⟨areaIndex (0,7,9),true,(28273/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(28273/200000)⟩, ⟨areaIndex (2,4,8),true,(1119/10000)⟩, ⟨areaIndex (0,3,8),true,(205937/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(59219/500000)⟩, ⟨areaIndex (2,4,5),true,(161167/500000)⟩, ⟨areaIndex (0,2,3),true,(361633/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(175633/1000000)⟩, ⟨areaIndex (2,5,8),true,(1479/12500)⟩, ⟨areaIndex (0,2,8),true,(299731/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(104043/1000000)⟩, ⟨areaIndex (2,4,5),true,(160799/500000)⟩, ⟨areaIndex (0,7,9),true,(138977/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[37, 38, 4, 32, 41, 30, 26],⟨areaIndex (5,7,9),true,(69947/500000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 32],⟨areaIndex (2,4,5),true,(161669/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(338331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[30, 34, 46, 47, 3, 33, 2],⟨areaIndex (7,8,9),true,(104417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[29, 35, 37, 39, 9, 52, 23],⟨areaIndex (0,2,8),true,(301071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[30, 36, 38, 40, 2, 23],⟨areaIndex (2,3,8),false,(4789/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[31, 37, 39, 41, 47, 4],⟨areaIndex (2,5,8),true,(59299/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[31, 37, 39, 43, 12, 55, 54],⟨areaIndex (0,2,7),true,(88507/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 54, 48],⟨areaIndex (0,2,3),true,(181507/500000)⟩⟩, .regular ⟨.polynomial 12,[10, 2, 40],⟨areaIndex (2,4,5),true,(161749/500000)⟩⟩,
   .regular ⟨.polynomial 0,[51, 41, 0, 43, 35],⟨areaIndex (2,5,8),true,(3707/31250)⟩⟩, .regular ⟨.polynomial 13,[53, 54, 48, 6, 52, 55, 28],⟨areaIndex (0,3,8),true,(25807/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(25807/125000)⟩, ⟨areaIndex (2,5,8),true,(3707/31250)⟩, ⟨areaIndex (2,4,5),true,(161749/500000)⟩,
   ⟨areaIndex (0,2,3),true,(181507/500000)⟩, ⟨areaIndex (0,2,7),true,(88507/500000)⟩, ⟨areaIndex (2,5,8),true,(59299/500000)⟩,
   ⟨areaIndex (2,3,8),false,(4789/8000)⟩, ⟨areaIndex (0,2,8),true,(301071/1000000)⟩, ⟨areaIndex (7,8,9),true,(104417/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(338331/500000)⟩, ⟨areaIndex (2,4,5),true,(161669/500000)⟩, ⟨areaIndex (5,7,9),true,(69947/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[3, 43, 53, 56, 31, 47, 40],⟨areaIndex (2,4,8),true,(56023/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 9, 1, 51, 8, 45, 7],⟨areaIndex (0,7,9),true,(142167/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[51, 52, 4, 46, 55, 44, 11],⟨areaIndex (5,7,9),true,(35077/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 46],⟨areaIndex (2,4,5),true,(32367/100000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(67633/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[44, 48, 60, 61, 3, 47, 2],⟨areaIndex (7,8,9),true,(104563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[43, 49, 51, 53, 9, 66, 37],⟨areaIndex (0,2,8),true,(75323/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[44, 50, 52, 54, 2, 37],⟨areaIndex (2,3,8),false,(149643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[45, 51, 53, 55, 61, 4],⟨areaIndex (2,5,8),true,(118651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[45, 51, 53, 57, 12, 69, 68],⟨areaIndex (0,2,7),true,(177241/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 68, 62],⟨areaIndex (0,2,3),true,(363241/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 2, 54],⟨areaIndex (2,4,5),true,(323697/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(323697/1000000)⟩, ⟨areaIndex (0,2,3),true,(363241/1000000)⟩, ⟨areaIndex (0,2,7),true,(177241/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(118651/1000000)⟩, ⟨areaIndex (2,3,8),false,(149643/250000)⟩, ⟨areaIndex (0,2,8),true,(75323/250000)⟩,
   ⟨areaIndex (7,8,9),true,(104563/1000000)⟩, ⟨areaIndex (2,3,4),false,(67633/100000)⟩, ⟨areaIndex (2,4,5),true,(32367/100000)⟩,
   ⟨areaIndex (5,7,9),true,(35077/250000)⟩, ⟨areaIndex (0,7,9),true,(142167/1000000)⟩, ⟨areaIndex (2,4,8),true,(56023/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 0,[65, 55, 0, 57, 49],⟨areaIndex (2,5,8),true,(1854/15625)⟩⟩, .regular ⟨.polynomial 13,[67, 68, 62, 6, 66, 69, 42],⟨areaIndex (0,3,8),true,(206541/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 57, 67, 70, 45, 61, 54],⟨areaIndex (2,4,8),true,(11207/100000)⟩⟩, .regular ⟨.polynomial 14,[4, 9, 1, 65, 8, 59, 7],⟨areaIndex (0,7,9),true,(28471/200000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 66, 4, 60, 69, 58, 11],⟨areaIndex (5,7,9),true,(35101/250000)⟩⟩, .regular ⟨.polynomial 11,[2, 4, 60],⟨areaIndex (2,4,5),true,(161863/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(338137/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[58, 62, 74, 75, 3, 61, 2],⟨areaIndex (7,8,9),true,(104597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[57, 63, 65, 67, 9, 80, 51],⟨areaIndex (0,2,8),true,(18833/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[58, 64, 66, 68, 2, 51],⟨areaIndex (2,3,8),false,(598563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[59, 65, 67, 69, 75, 4],⟨areaIndex (2,5,8),true,(5933/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[59, 65, 67, 71, 12, 83, 82],⟨areaIndex (0,2,7),true,(177279/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(177279/1000000)⟩, ⟨areaIndex (2,5,8),true,(5933/50000)⟩, ⟨areaIndex (2,3,8),false,(598563/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(18833/62500)⟩, ⟨areaIndex (7,8,9),true,(104597/1000000)⟩, ⟨areaIndex (2,3,4),false,(338137/500000)⟩,
   ⟨areaIndex (2,4,5),true,(161863/500000)⟩, ⟨areaIndex (5,7,9),true,(35101/250000)⟩, ⟨areaIndex (0,7,9),true,(28471/200000)⟩,
   ⟨areaIndex (2,4,8),true,(11207/100000)⟩, ⟨areaIndex (0,3,8),true,(206541/1000000)⟩, ⟨areaIndex (2,5,8),true,(1854/15625)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 7,[0, 82, 76],⟨areaIndex (0,2,3),true,(363279/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 2, 68],⟨areaIndex (2,4,5),true,(32373/100000)⟩⟩,
   .regular ⟨.polynomial 0,[79, 69, 0, 71, 63],⟨areaIndex (2,5,8),true,(118661/1000000)⟩⟩, .regular ⟨.polynomial 13,[81, 82, 76, 6, 80, 83, 56],⟨areaIndex (0,3,8),true,(41311/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2, 86, 85, 80, 59, 76, 69],⟨areaIndex (3,5,7),true,(11627/125000)⟩⟩, .regular ⟨.polynomial 9,[4, 72, 82, 85, 60, 76, 69],⟨areaIndex (2,4,8),true,(56037/500000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 10, 2, 80, 9, 74, 8],⟨areaIndex (0,7,9),true,(17799/125000)⟩⟩, .regular ⟨.polynomial 2,[80, 81, 5, 75, 84, 73, 12],⟨areaIndex (5,7,9),true,(7021/50000)⟩⟩,
   .regular ⟨.polynomial 11,[2, 5, 75],⟨areaIndex (2,4,5),true,(64747/200000)⟩⟩, .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(135253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[73, 77, 89, 90, 3, 76, 2],⟨areaIndex (7,8,9),true,(104603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[72, 78, 80, 82, 10, 95, 66],⟨areaIndex (0,2,8),true,(150667/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(150667/500000)⟩, ⟨areaIndex (7,8,9),true,(104603/1000000)⟩, ⟨areaIndex (2,3,4),false,(135253/200000)⟩,
   ⟨areaIndex (2,4,5),true,(64747/200000)⟩, ⟨areaIndex (5,7,9),true,(7021/50000)⟩, ⟨areaIndex (0,7,9),true,(17799/125000)⟩,
   ⟨areaIndex (2,4,8),true,(56037/500000)⟩, ⟨areaIndex (3,5,7),true,(11627/125000)⟩, ⟨areaIndex (0,3,8),true,(41311/200000)⟩,
   ⟨areaIndex (2,5,8),true,(118661/1000000)⟩, ⟨areaIndex (2,4,5),true,(32373/100000)⟩, ⟨areaIndex (0,2,3),true,(363279/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[73, 79, 81, 83, 2, 66],⟨areaIndex (2,3,8),false,(598561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[74, 80, 82, 84, 90, 4],⟨areaIndex (2,5,8),true,(59331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[74, 80, 82, 86, 13, 98, 97],⟨areaIndex (0,2,7),true,(35457/200000)⟩⟩, .regular ⟨.polynomial 7,[0, 97, 91],⟨areaIndex (0,2,3),true,(72657/200000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 2, 83],⟨areaIndex (2,4,5),true,(40467/125000)⟩⟩, .regular ⟨.polynomial 13,[95, 96, 90, 5, 94, 97, 70],⟨areaIndex (0,3,8),true,(103279/500000)⟩⟩,
   .regular ⟨.polynomial 9,[2, 85, 95, 98, 73, 89, 82],⟨areaIndex (2,4,8),true,(4483/40000)⟩⟩, .regular ⟨.polynomial 14,[3, 8, 1, 93, 7, 87, 6],⟨areaIndex (0,7,9),true,(142399/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[93, 94, 3, 88, 97, 86, 10],⟨areaIndex (5,7,9),true,(140423/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 7, 88],⟨areaIndex (2,4,5),true,(323737/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (2,3,4),false,(676263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[86, 90, 102, 103, 3, 89, 2],⟨areaIndex (7,8,9),true,(20921/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(20921/200000)⟩, ⟨areaIndex (2,3,4),false,(676263/1000000)⟩, ⟨areaIndex (2,4,5),true,(323737/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(140423/1000000)⟩, ⟨areaIndex (0,7,9),true,(142399/1000000)⟩, ⟨areaIndex (2,4,8),true,(4483/40000)⟩,
   ⟨areaIndex (0,3,8),true,(103279/500000)⟩, ⟨areaIndex (2,4,5),true,(40467/125000)⟩, ⟨areaIndex (0,2,3),true,(72657/200000)⟩,
   ⟨areaIndex (0,2,7),true,(35457/200000)⟩, ⟨areaIndex (2,5,8),true,(59331/500000)⟩, ⟨areaIndex (2,3,8),false,(598561/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[85, 91, 93, 95, 8, 108, 79],⟨areaIndex (0,2,8),true,(60267/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,0,2, false⟩,[85, 91, 93, 97, 9, 109, 108],⟨areaIndex (0,2,7),true,(88643/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 108, 102],⟨areaIndex (0,2,3),true,(181643/500000)⟩⟩, .regular ⟨.polynomial 14,[0, 3, 9, 101, 2, 95, 14],⟨areaIndex (0,7,9),true,(89/625)⟩⟩,
   .regular ⟨.polynomial 2,[101, 102, 6, 96, 105, 94, 5],⟨areaIndex (5,7,9),true,(17553/125000)⟩⟩, .regular ⟨.polynomial 16,[111, 1, 97],⟨areaIndex (0,3,9),true,(821/2500)⟩⟩,
   .regular ⟨.polynomial 17,[25, 98, 1],⟨areaIndex (3,5,9),true,(8161/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[94, 98, 110, 111, 1, 101, 0],⟨areaIndex (3,8,9),true,(290607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[93, 99, 101, 103, 5, 116, 87],⟨areaIndex (0,2,8),true,(37667/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(37667/125000)⟩, ⟨areaIndex (3,8,9),true,(290607/1000000)⟩, ⟨areaIndex (3,5,9),true,(8161/25000)⟩,
   ⟨areaIndex (0,3,9),true,(821/2500)⟩, ⟨areaIndex (5,7,9),true,(17553/125000)⟩, ⟨areaIndex (0,7,9),true,(89/625)⟩,
   ⟨areaIndex (0,2,3),true,(181643/500000)⟩, ⟨areaIndex (0,2,7),true,(88643/500000)⟩, ⟨areaIndex (0,2,8),true,(60267/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(37667/125000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(103279/500000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(89/625)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(290607/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state7.contains) = true := by decide +kernel
  intro e he
  exact hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpppmmmStage0
