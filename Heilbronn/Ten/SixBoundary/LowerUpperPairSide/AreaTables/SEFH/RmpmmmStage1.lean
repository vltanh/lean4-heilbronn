module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((474029/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881531/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((396411/1000000),(881851/1000000)), ((47713/250000),(683183/1000000)), ((21133/200000),(645551/1000000)), ((147491/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(131283/250000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(430024969/500000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (430024969/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .six 1 3 2 5 7 9

def clause3 : Clause := [(relation3.index facts true).getD []]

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

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,4,9) 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .fan (1,2,3) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 3 5 7 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hs,
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[39, 29, 38, 31, 10],⟨areaIndex (1,2,5),true,(49917/500000)⟩⟩, .regular ⟨.polynomial 1,[0, 25, 31, 27, 6],⟨areaIndex (2,5,9),true,(94593/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 27, 30, 28, 7],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 3,[16, 34, 25, 32, 1, 31, 7],⟨areaIndex (2,5,7),true,(5177/40000)⟩⟩,
   .regular ⟨.polynomial 4,[35],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 5,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 6,[33],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[15, 27, 43, 44, 14, 8],⟨areaIndex (3,8,9),false,(137671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[14, 23, 40, 44, 17, 11, 32],⟨areaIndex (2,3,8),false,(195869/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[3, 6, 5, 34, 2, 11],⟨areaIndex (4,5,7),false,(300201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[10, 23, 28, 7, 41, 5, 40],⟨areaIndex (1,2,7),true,(27099/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[3, 22, 29, 30, 37, 34, 9],⟨areaIndex (2,5,7),true,(40633/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(40633/250000)⟩, ⟨areaIndex (1,2,7),true,(27099/200000)⟩, ⟨areaIndex (4,5,7),false,(300201/500000)⟩,
   ⟨areaIndex (2,3,8),false,(195869/250000)⟩, ⟨areaIndex (3,8,9),false,(137671/200000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(5177/40000)⟩,
   ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (2,5,9),true,(94593/1000000)⟩, ⟨areaIndex (1,2,5),true,(49917/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[2, 26, 28, 29, 47, 46, 45],⟨areaIndex (0,8,9),true,(12181/100000)⟩⟩, .regular ⟨.polynomial 7,[49, 0, 28],⟨areaIndex (0,4,9),true,(30781/100000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 42, 39],⟨areaIndex (1,2,3),true,(64299/200000)⟩⟩, .regular ⟨.polynomial 1,[10, 39, 45, 41, 20],⟨areaIndex (2,5,9),true,(118603/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[30, 40, 27, 42, 28, 41, 7],⟨areaIndex (5,7,9),true,(94019/1000000)⟩⟩, .regular ⟨.polynomial 4,[2],⟨areaIndex (1,2,5),true,(64299/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[24, 33, 5, 54, 27, 21, 42],⟨areaIndex (2,3,8),false,(31299/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[13, 16, 7, 44, 12, 21],⟨areaIndex (4,5,7),false,(36779/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[20, 3, 38, 17, 5, 2, 50],⟨areaIndex (1,2,7),true,(14549/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[13, 32, 39, 40, 47, 44, 5],⟨areaIndex (2,5,7),true,(10361/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[2, 36, 38, 39, 8, 56, 55],⟨areaIndex (0,8,9),true,(31737/250000)⟩⟩, .regular ⟨.polynomial 7,[59, 0, 38],⟨areaIndex (0,4,9),true,(78237/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(78237/250000)⟩, ⟨areaIndex (0,8,9),true,(31737/250000)⟩, ⟨areaIndex (2,5,7),true,(10361/62500)⟩,
   ⟨areaIndex (1,2,7),true,(14549/100000)⟩, ⟨areaIndex (4,5,7),false,(36779/62500)⟩, ⟨areaIndex (2,3,8),false,(31299/40000)⟩,
   ⟨areaIndex (1,2,5),true,(64299/200000)⟩, ⟨areaIndex (5,7,9),true,(94019/1000000)⟩, ⟨areaIndex (2,5,9),true,(118603/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(64299/200000)⟩, ⟨areaIndex (0,4,9),true,(30781/100000)⟩, ⟨areaIndex (0,8,9),true,(12181/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 8,[3, 52, 49],⟨areaIndex (1,2,3),true,(33149/100000)⟩⟩, .regular ⟨.polynomial 1,[7, 49, 55, 51, 30],⟨areaIndex (2,5,9),true,(124297/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 50, 37, 52, 38, 51, 7],⟨areaIndex (5,7,9),true,(94139/1000000)⟩⟩, .regular ⟨.polynomial 4,[2],⟨areaIndex (1,2,5),true,(33149/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[34, 43, 5, 64, 37, 31, 52],⟨areaIndex (2,3,8),false,(97787/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[23, 26, 7, 54, 22, 31],⟨areaIndex (4,5,7),false,(293647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[30, 3, 48, 27, 5, 2, 60],⟨areaIndex (1,2,7),true,(147821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[23, 42, 49, 50, 57, 54, 5],⟨areaIndex (2,5,7),true,(33309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[2, 46, 48, 49, 8, 66, 65],⟨areaIndex (0,8,9),true,(127829/1000000)⟩⟩, .regular ⟨.polynomial 7,[69, 0, 48],⟨areaIndex (0,4,9),true,(313829/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 62, 59],⟨areaIndex (1,2,3),true,(333821/1000000)⟩⟩, .regular ⟨.polynomial 9,[49, 59, 46, 61, 47, 60, 6],⟨areaIndex (5,7,9),true,(1177/12500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(1177/12500)⟩, ⟨areaIndex (1,2,3),true,(333821/1000000)⟩, ⟨areaIndex (0,4,9),true,(313829/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(127829/1000000)⟩, ⟨areaIndex (2,5,7),true,(33309/200000)⟩, ⟨areaIndex (1,2,7),true,(147821/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(293647/500000)⟩, ⟨areaIndex (2,3,8),false,(97787/125000)⟩, ⟨areaIndex (1,2,5),true,(33149/100000)⟩,
   ⟨areaIndex (5,7,9),true,(94139/1000000)⟩, ⟨areaIndex (2,5,9),true,(124297/1000000)⟩, ⟨areaIndex (1,2,3),true,(33149/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[1],⟨areaIndex (1,2,5),true,(333821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[43, 52, 4, 73, 46, 40, 61],⟨areaIndex (2,3,8),false,(156453/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, true⟩,[32, 35, 6, 63, 31, 40],⟨areaIndex (4,5,7),false,(587017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[39, 3, 57, 36, 4, 2, 69],⟨areaIndex (1,2,7),true,(148363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,9, false⟩,[1, 54, 56, 57, 6, 74, 73],⟨areaIndex (0,8,9),true,(25597/200000)⟩⟩, .regular ⟨.polynomial 8,[1, 69, 66],⟨areaIndex (1,2,3),true,(334363/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[56, 66, 53, 68, 54, 67, 4],⟨areaIndex (5,7,9),true,(23541/250000)⟩⟩, .regular ⟨.polynomial 4,[1],⟨areaIndex (1,2,5),true,(334363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,3, true⟩,[50, 59, 3, 80, 53, 47, 68],⟨areaIndex (2,3,8),false,(39113/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[45, 2, 63, 42, 3, 1, 75],⟨areaIndex (1,2,7),true,(148489/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 74, 71],⟨areaIndex (1,2,3),true,(334489/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 71, 58, 73, 59, 72, 2],⟨areaIndex (5,7,9),true,(18833/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(18833/200000)⟩, ⟨areaIndex (1,2,3),true,(334489/1000000)⟩, ⟨areaIndex (1,2,7),true,(148489/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(39113/50000)⟩, ⟨areaIndex (1,2,5),true,(334363/1000000)⟩, ⟨areaIndex (5,7,9),true,(23541/250000)⟩,
   ⟨areaIndex (1,2,3),true,(334363/1000000)⟩, ⟨areaIndex (0,8,9),true,(25597/200000)⟩, ⟨areaIndex (1,2,7),true,(148363/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(587017/1000000)⟩, ⟨areaIndex (2,3,8),false,(156453/200000)⟩, ⟨areaIndex (1,2,5),true,(333821/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[1],⟨areaIndex (1,2,5),true,(334489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[49, 1, 67, 46, 2, 0, 79],⟨areaIndex (1,2,7),true,(74259/500000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 78, 75],⟨areaIndex (1,2,3),true,(167259/500000)⟩⟩, .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(167259/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[52, 4, 70, 49, 1, 0, 82],⟨areaIndex (1,2,7),true,(5941/40000)⟩⟩, .regular ⟨.polynomial 8,[0, 81, 78],⟨areaIndex (1,2,3),true,(13381/40000)⟩⟩,
   .regular ⟨.polynomial 4,[0],⟨areaIndex (1,2,5),true,(13381/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[55, 7, 73, 52, 1, 0, 85],⟨areaIndex (1,2,7),true,(148527/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 84, 81],⟨areaIndex (1,2,3),true,(334527/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(334527/1000000)⟩, ⟨areaIndex (1,2,7),true,(148527/1000000)⟩, ⟨areaIndex (1,2,5),true,(13381/40000)⟩,
   ⟨areaIndex (1,2,3),true,(13381/40000)⟩, ⟨areaIndex (1,2,7),true,(5941/40000)⟩, ⟨areaIndex (1,2,5),true,(167259/500000)⟩,
   ⟨areaIndex (1,2,3),true,(167259/500000)⟩, ⟨areaIndex (1,2,7),true,(74259/500000)⟩, ⟨areaIndex (1,2,5),true,(334489/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(334527/1000000)⟩, ⟨areaIndex (1,2,7),true,(148527/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩]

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
  have hsub : exported.all (state4.contains) = true := by decide +kernel
  intro e he
  exact hb5 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmStage1
