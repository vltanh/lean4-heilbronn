module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(677261/1000000)), ((21139/200000),(201211/500000)), ((18203/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((93641/250000),(881851/1000000)), ((33739/200000),(683183/1000000)), ((21133/200000),(645551/1000000)), ((264237/1000000),(856579/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
  [⟨areaIndex (2,5,7),false,(29507020149/40000000000)⟩, ⟨areaIndex (2,3,9),false,(17157225189/40000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (29507020149/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (17157225189/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def terms2 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause2 : Clause := [(terms2.index facts).getD []]

theorem clause2_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause2).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms3 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation5 : Relation := .fan (1,2,3) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .fan (0,5,7) 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   clause2_holds S hbox hs,
   clause3_holds S hs,
   clause4_holds S hs,
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 14, 16, 15, 3],⟨areaIndex (3,5,7),true,(34843/200000)⟩⟩, .regular ⟨.polynomial 1,[16, 8, 13, 0, 1],⟨areaIndex (3,5,8),true,(109457/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 3,[22],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 4,[14],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[10, 3, 26, 27, 31, 24, 1],⟨areaIndex (1,2,8),true,(132307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[10, 14, 26, 29, 32, 25, 24],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[10, 21, 23, 0, 3, 2],⟨areaIndex (2,5,7),false,(313263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[3, 6, 20, 21, 34, 33, 32],⟨areaIndex (0,1,8),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[4, 7, 21, 22, 10, 6],⟨areaIndex (3,8,9),false,(663199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 17, 21, 22, 25, 9],⟨areaIndex (3,5,8),true,(1031/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 17, 19, 20, 30, 5, 29],⟨areaIndex (1,2,7),true,(62297/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62297/500000)⟩, ⟨areaIndex (3,5,8),true,(1031/8000)⟩, ⟨areaIndex (3,8,9),false,(663199/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(101023/1000000)⟩, ⟨areaIndex (2,5,7),false,(313263/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (1,2,8),true,(132307/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,8),true,(109457/1000000)⟩, ⟨areaIndex (3,5,7),true,(34843/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 5,[0, 28, 26],⟨areaIndex (1,2,3),true,(155297/500000)⟩⟩, .regular ⟨.polynomial 3,[0],⟨areaIndex (1,2,5),true,(155297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[19, 3, 35, 36, 40, 1, 0],⟨areaIndex (1,2,8),true,(17373/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[18, 29, 31, 3, 1, 10],⟨areaIndex (2,5,7),false,(622293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[11, 5, 28, 29, 17, 13],⟨areaIndex (3,8,9),false,(65553/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 24, 28, 29, 32, 16],⟨areaIndex (3,5,8),true,(16219/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 24, 26, 27, 5, 3, 36],⟨areaIndex (1,2,7),true,(130393/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 35, 33],⟨areaIndex (1,2,3),true,(316393/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0],⟨areaIndex (1,2,5),true,(316393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[26, 3, 42, 43, 47, 1, 0],⟨areaIndex (1,2,8),true,(140209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[25, 36, 38, 3, 1, 17],⟨areaIndex (2,5,7),false,(155379/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[18, 5, 35, 36, 24, 20],⟨areaIndex (3,8,9),false,(40949/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(40949/62500)⟩, ⟨areaIndex (2,5,7),false,(155379/250000)⟩, ⟨areaIndex (1,2,8),true,(140209/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(316393/1000000)⟩, ⟨areaIndex (1,2,3),true,(316393/1000000)⟩, ⟨areaIndex (1,2,7),true,(130393/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(16219/125000)⟩, ⟨areaIndex (3,8,9),false,(65553/100000)⟩, ⟨areaIndex (2,5,7),false,(622293/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(17373/125000)⟩, ⟨areaIndex (1,2,5),true,(155297/500000)⟩, ⟨areaIndex (1,2,3),true,(155297/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 31, 35, 36, 39, 23],⟨areaIndex (3,5,8),true,(64957/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 31, 33, 34, 5, 3, 43],⟨areaIndex (1,2,7),true,(13141/100000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 42, 40],⟨areaIndex (1,2,3),true,(31741/100000)⟩⟩, .regular ⟨.polynomial 3,[0],⟨areaIndex (1,2,5),true,(31741/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[33, 3, 49, 50, 54, 1, 0],⟨areaIndex (1,2,8),true,(17553/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[32, 43, 45, 3, 1, 24],⟨areaIndex (2,5,7),false,(621379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[25, 5, 42, 43, 31, 27],⟨areaIndex (3,8,9),false,(8189/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 38, 42, 43, 46, 30],⟨areaIndex (3,5,8),true,(129943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 38, 40, 41, 5, 3, 50],⟨areaIndex (1,2,7),true,(131589/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 49, 47],⟨areaIndex (1,2,3),true,(317589/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[0],⟨areaIndex (1,2,5),true,(317589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[40, 3, 56, 57, 61, 1, 0],⟨areaIndex (1,2,8),true,(70231/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(70231/500000)⟩, ⟨areaIndex (1,2,5),true,(317589/1000000)⟩, ⟨areaIndex (1,2,3),true,(317589/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(131589/1000000)⟩, ⟨areaIndex (3,5,8),true,(129943/1000000)⟩, ⟨areaIndex (3,8,9),false,(8189/12500)⟩,
   ⟨areaIndex (2,5,7),false,(621379/1000000)⟩, ⟨areaIndex (1,2,8),true,(17553/125000)⟩, ⟨areaIndex (1,2,5),true,(31741/100000)⟩,
   ⟨areaIndex (1,2,3),true,(31741/100000)⟩, ⟨areaIndex (1,2,7),true,(13141/100000)⟩, ⟨areaIndex (3,5,8),true,(64957/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[39, 50, 52, 3, 1, 31],⟨areaIndex (2,5,7),false,(124271/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[32, 5, 49, 50, 38, 34],⟨areaIndex (3,8,9),false,(655109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 45, 49, 50, 53, 37],⟨areaIndex (3,5,8),true,(32487/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 45, 47, 48, 5, 3, 57],⟨areaIndex (1,2,7),true,(6581/50000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 56, 54],⟨areaIndex (1,2,3),true,(15881/50000)⟩⟩, .regular ⟨.polynomial 3,[0],⟨areaIndex (1,2,5),true,(15881/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[47, 3, 63, 64, 68, 1, 0],⟨areaIndex (1,2,8),true,(140469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,2,5, false⟩,[46, 57, 59, 3, 1, 38],⟨areaIndex (2,5,7),false,(621351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[39, 5, 56, 57, 45, 41],⟨areaIndex (3,8,9),false,(655107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 52, 56, 57, 60, 44],⟨areaIndex (3,5,8),true,(129949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 52, 54, 55, 5, 3, 64],⟨areaIndex (1,2,7),true,(65813/500000)⟩⟩, .regular ⟨.polynomial 5,[0, 63, 61],⟨areaIndex (1,2,3),true,(158813/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(158813/500000)⟩, ⟨areaIndex (1,2,7),true,(65813/500000)⟩, ⟨areaIndex (3,5,8),true,(129949/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(655107/1000000)⟩, ⟨areaIndex (2,5,7),false,(621351/1000000)⟩, ⟨areaIndex (1,2,8),true,(140469/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(15881/50000)⟩, ⟨areaIndex (1,2,3),true,(15881/50000)⟩, ⟨areaIndex (1,2,7),true,(6581/50000)⟩,
   ⟨areaIndex (3,5,8),true,(32487/250000)⟩, ⟨areaIndex (3,8,9),false,(655109/1000000)⟩, ⟨areaIndex (2,5,7),false,(124271/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 6,[0, 69, 63, 39, 6, 70, 50],⟨areaIndex (0,2,8),true,(13047/100000)⟩⟩, .regular ⟨.polynomial 3,[1],⟨areaIndex (1,2,5),true,(158813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[55, 4, 71, 72, 76, 2, 0],⟨areaIndex (1,2,8),true,(14047/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[54, 65, 67, 4, 42, 2, 73],⟨areaIndex (0,7,8),true,(12387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, false⟩,[47, 6, 64, 65, 53, 49],⟨areaIndex (3,8,9),false,(327553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[0, 59, 61, 62, 5, 2, 71],⟨areaIndex (1,2,7),true,(131627/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 2, 61],⟨areaIndex (0,5,7),true,(35637/125000)⟩⟩, .regular ⟨.polynomial 5,[1, 71, 69],⟨areaIndex (1,2,3),true,(317627/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(317627/1000000)⟩, ⟨areaIndex (0,5,7),true,(35637/125000)⟩, ⟨areaIndex (1,2,7),true,(131627/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(327553/500000)⟩, ⟨areaIndex (0,7,8),true,(12387/125000)⟩, ⟨areaIndex (1,2,8),true,(14047/100000)⟩,
   ⟨areaIndex (1,2,5),true,(158813/500000)⟩, ⟨areaIndex (0,2,8),true,(13047/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(35637/125000)⟩, ⟨areaIndex (1,2,3),true,(317627/1000000)⟩, ⟨areaIndex (1,2,7),true,(131627/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmmStage1
