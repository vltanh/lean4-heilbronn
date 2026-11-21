module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(682577/1000000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(109869/125000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((440507/1000000),(881851/1000000)), ((119863/1000000),(683183/1000000)), ((21133/200000),(170103/250000)), ((165739/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(740779/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(393939/1000000)⟩, ⟨areaIndex (2,5,9),false,(446431721129/500000000000)⟩, ⟨areaIndex (2,4,9),false,(329019731187/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(337023771/500000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(96699772053/125000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(79249/250000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(80202401449/250000000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (393939/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (446431721129/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (329019731187/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (337023771/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (96699772053/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (79249/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (80202401449/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .six 4 8 0 2 3 5

def clause1 : Clause := [(relation1.index facts true).getD []]

def terms2 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause2 : Clause := [(terms2.index facts).getD []]

theorem clause2_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause2).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms3 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation4 : Relation := .fan (2,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .fan (0,4,5) 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   clause2_holds S hs,
   clause3_holds S hs,
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[19, 16, 18, 17, 3],⟨areaIndex (2,5,7),true,(31839/250000)⟩⟩, .regular ⟨.polynomial 1,[30, 10, 20, 26, 29, 13, 7],⟨areaIndex (2,4,8),true,(21553/200000)⟩⟩,
   .regular ⟨.polynomial 2,[28],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 3,[23],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[9, 13, 28, 29, 31, 20, 3],⟨areaIndex (2,7,8),true,(9713/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[1, 14, 20, 3, 7, 6],⟨areaIndex (2,8,9),false,(373703/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 13, 20, 1, 26, 18, 17],⟨areaIndex (3,4,7),true,(7259/62500)⟩⟩, .regular ⟨.polynomial 4,[25, 23, 0],⟨areaIndex (2,3,4),true,(4721/15625)⟩⟩,
   .regular ⟨.polynomial 1,[37, 17, 27, 33, 5, 20, 14],⟨areaIndex (2,4,8),true,(63709/500000)⟩⟩, .regular ⟨.polynomial 3,[1],⟨areaIndex (2,4,5),false,(10904/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[14, 28, 32, 33, 31, 1, 22],⟨areaIndex (4,7,8),true,(24403/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[1, 20, 26, 2, 13, 12],⟨areaIndex (2,8,9),false,(371291/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(371291/500000)⟩, ⟨areaIndex (4,7,8),true,(24403/250000)⟩, ⟨areaIndex (2,4,5),false,(10904/15625)⟩,
   ⟨areaIndex (2,4,8),true,(63709/500000)⟩, ⟨areaIndex (2,3,4),true,(4721/15625)⟩, ⟨areaIndex (3,4,7),true,(7259/62500)⟩,
   ⟨areaIndex (2,8,9),false,(373703/500000)⟩, ⟨areaIndex (2,7,8),true,(9713/100000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(21553/200000)⟩, ⟨areaIndex (2,5,7),true,(31839/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 19, 26, 7, 4, 24, 23],⟨areaIndex (3,4,7),true,(14899/125000)⟩⟩, .regular ⟨.polynomial 4,[31, 29, 0],⟨areaIndex (2,3,4),true,(38149/125000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 27, 40, 33, 4],⟨areaIndex (0,3,5),true,(279481/1000000)⟩⟩, .regular ⟨.polynomial 3,[1],⟨areaIndex (2,4,5),false,(86851/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[19, 3, 32, 34, 13, 1, 42],⟨areaIndex (0,5,7),true,(139533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[20, 4, 33, 35, 1, 17],⟨areaIndex (4,5,7),false,(69679/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[2, 27, 33, 9, 20, 19],⟨areaIndex (2,8,9),false,(741923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 26, 33, 14, 5, 31, 30],⟨areaIndex (3,4,7),true,(59799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 28, 9, 29, 46, 3],⟨areaIndex (0,5,8),true,(18621/200000)⟩⟩, .regular ⟨.polynomial 6,[46, 0, 30],⟨areaIndex (0,4,5),true,(55821/200000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 38, 2],⟨areaIndex (2,3,4),true,(152799/500000)⟩⟩, .regular ⟨.polynomial 5,[20, 36, 1, 42, 7],⟨areaIndex (0,3,5),true,(280799/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(280799/1000000)⟩, ⟨areaIndex (2,3,4),true,(152799/500000)⟩, ⟨areaIndex (0,4,5),true,(55821/200000)⟩,
   ⟨areaIndex (0,5,8),true,(18621/200000)⟩, ⟨areaIndex (3,4,7),true,(59799/500000)⟩, ⟨areaIndex (2,8,9),false,(741923/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(69679/125000)⟩, ⟨areaIndex (0,5,7),true,(139533/500000)⟩, ⟨areaIndex (2,4,5),false,(86851/125000)⟩,
   ⟨areaIndex (0,3,5),true,(279481/1000000)⟩, ⟨areaIndex (2,3,4),true,(38149/125000)⟩, ⟨areaIndex (3,4,7),true,(14899/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 7,[2, 32, 7, 33, 6],⟨areaIndex (0,5,8),true,(93123/1000000)⟩⟩, .regular ⟨.polynomial 8,[50, 0, 34],⟨areaIndex (0,4,5),true,(279123/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0],⟨areaIndex (0,2,5),true,(279123/1000000)⟩⟩, .regular ⟨.polynomial 3,[4],⟨areaIndex (2,4,5),false,(347201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[31, 8, 44, 46, 1, 4, 2],⟨areaIndex (0,5,7),true,(139677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[32, 9, 45, 47, 1, 29],⟨areaIndex (4,5,7),false,(557139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[2, 39, 45, 21, 32, 31],⟨areaIndex (2,8,9),false,(148367/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 38, 45, 26, 8, 43, 42],⟨areaIndex (3,4,7),true,(29913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 40, 21, 41, 6, 3],⟨areaIndex (0,5,8),true,(93223/1000000)⟩⟩, .regular ⟨.polynomial 6,[58, 0, 42],⟨areaIndex (0,4,5),true,(279223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 50, 2],⟨areaIndex (2,3,4),true,(76413/250000)⟩⟩, .regular ⟨.polynomial 5,[8, 48, 1, 54, 7],⟨areaIndex (0,3,5),true,(281083/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(281083/1000000)⟩, ⟨areaIndex (2,3,4),true,(76413/250000)⟩, ⟨areaIndex (0,4,5),true,(279223/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93223/1000000)⟩, ⟨areaIndex (3,4,7),true,(29913/250000)⟩, ⟨areaIndex (2,8,9),false,(148367/200000)⟩,
   ⟨areaIndex (4,5,7),false,(557139/1000000)⟩, ⟨areaIndex (0,5,7),true,(139677/500000)⟩, ⟨areaIndex (2,4,5),false,(347201/500000)⟩,
   ⟨areaIndex (0,2,5),true,(279123/1000000)⟩, ⟨areaIndex (0,4,5),true,(279123/1000000)⟩, ⟨areaIndex (0,5,8),true,(93123/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 7,[2, 44, 7, 45, 6],⟨areaIndex (0,5,8),true,(2331/25000)⟩⟩, .regular ⟨.polynomial 1,[66, 46, 56, 62, 10, 49, 43],⟨areaIndex (2,4,8),true,(127431/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[63, 1, 47],⟨areaIndex (0,4,5),true,(6981/25000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (0,2,5),true,(6981/25000)⟩⟩,
   .regular ⟨.polynomial 3,[5],⟨areaIndex (2,4,5),false,(173587/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[45, 59, 63, 64, 62, 3, 53],⟨areaIndex (4,7,8),true,(97613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[45, 10, 58, 60, 2, 6, 3],⟨areaIndex (0,5,7),true,(139747/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[46, 11, 59, 61, 2, 43],⟨areaIndex (4,5,7),false,(557099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 53, 59, 6, 46, 45],⟨areaIndex (2,8,9),false,(741823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 52, 59, 40, 10, 57, 56],⟨areaIndex (3,4,7),true,(119659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 54, 4, 55, 7, 3],⟨areaIndex (0,5,8),true,(11659/125000)⟩⟩, .regular ⟨.polynomial 6,[72, 0, 56],⟨areaIndex (0,4,5),true,(34909/125000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(34909/125000)⟩, ⟨areaIndex (0,5,8),true,(11659/125000)⟩, ⟨areaIndex (3,4,7),true,(119659/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(741823/1000000)⟩, ⟨areaIndex (4,5,7),false,(557099/1000000)⟩, ⟨areaIndex (0,5,7),true,(139747/500000)⟩,
   ⟨areaIndex (4,7,8),true,(97613/1000000)⟩, ⟨areaIndex (2,4,5),false,(173587/250000)⟩, ⟨areaIndex (0,2,5),true,(6981/25000)⟩,
   ⟨areaIndex (0,4,5),true,(6981/25000)⟩, ⟨areaIndex (2,4,8),true,(127431/1000000)⟩, ⟨areaIndex (0,5,8),true,(2331/25000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 4,[66, 64, 2],⟨areaIndex (2,3,4),true,(305659/1000000)⟩⟩, .regular ⟨.polynomial 5,[9, 62, 1, 68, 8],⟨areaIndex (0,3,5),true,(281163/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 58, 7, 59, 6],⟨areaIndex (0,5,8),true,(46639/500000)⟩⟩, .regular ⟨.polynomial 1,[80, 60, 70, 76, 11, 63, 57],⟨areaIndex (2,4,8),true,(31861/250000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 1, 61],⟨areaIndex (0,4,5),true,(139639/500000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (0,2,5),true,(139639/500000)⟩⟩,
   .regular ⟨.polynomial 3,[5],⟨areaIndex (2,4,5),false,(694341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[59, 73, 77, 78, 76, 3, 67],⟨areaIndex (4,7,8),true,(19523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[59, 10, 72, 74, 2, 6, 3],⟨areaIndex (0,5,7),true,(139769/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[60, 11, 73, 75, 2, 57],⟨areaIndex (4,5,7),false,(278547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[3, 67, 73, 6, 60, 59],⟨areaIndex (2,8,9),false,(370911/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[0, 66, 73, 54, 10, 71, 70],⟨areaIndex (3,4,7),true,(5983/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(5983/50000)⟩, ⟨areaIndex (2,8,9),false,(370911/500000)⟩, ⟨areaIndex (4,5,7),false,(278547/500000)⟩,
   ⟨areaIndex (0,5,7),true,(139769/500000)⟩, ⟨areaIndex (4,7,8),true,(19523/200000)⟩, ⟨areaIndex (2,4,5),false,(694341/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(139639/500000)⟩, ⟨areaIndex (0,4,5),true,(139639/500000)⟩, ⟨areaIndex (2,4,8),true,(31861/250000)⟩,
   ⟨areaIndex (0,5,8),true,(46639/500000)⟩, ⟨areaIndex (0,3,5),true,(281163/1000000)⟩, ⟨areaIndex (2,3,4),true,(305659/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[2, 68, 4, 69, 7, 3],⟨areaIndex (0,5,8),true,(93287/1000000)⟩⟩, .regular ⟨.polynomial 6,[86, 0, 70],⟨areaIndex (0,4,5),true,(279287/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 78, 2],⟨areaIndex (2,3,4),true,(15283/50000)⟩⟩, .regular ⟨.polynomial 5,[9, 76, 1, 82, 8],⟨areaIndex (0,3,5),true,(8787/31250)⟩⟩,
   .regular ⟨.polynomial 7,[2, 72, 7, 73, 6],⟨areaIndex (0,5,8),true,(11661/125000)⟩⟩, .regular ⟨.polynomial 1,[94, 74, 84, 90, 11, 77, 71],⟨areaIndex (2,4,8),true,(15931/125000)⟩⟩,
   .regular ⟨.polynomial 8,[91, 1, 75],⟨areaIndex (0,4,5),true,(34911/125000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (0,2,5),true,(34911/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[72, 86, 90, 91, 89, 2, 80],⟨areaIndex (4,7,8),true,(6101/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[72, 9, 85, 87, 1, 5, 2],⟨areaIndex (0,5,7),true,(279549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[12, 78, 1, 79, 3, 0],⟨areaIndex (0,5,8),true,(9329/100000)⟩⟩, .regular ⟨.polynomial 6,[96, 0, 80],⟨areaIndex (0,4,5),true,(27929/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(27929/100000)⟩, ⟨areaIndex (0,5,8),true,(9329/100000)⟩, ⟨areaIndex (0,5,7),true,(279549/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6101/62500)⟩, ⟨areaIndex (0,2,5),true,(34911/125000)⟩, ⟨areaIndex (0,4,5),true,(34911/125000)⟩,
   ⟨areaIndex (2,4,8),true,(15931/125000)⟩, ⟨areaIndex (0,5,8),true,(11661/125000)⟩, ⟨areaIndex (0,3,5),true,(8787/31250)⟩,
   ⟨areaIndex (2,3,4),true,(15283/50000)⟩, ⟨areaIndex (0,4,5),true,(279287/1000000)⟩, ⟨areaIndex (0,5,8),true,(93287/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[0, 80, 2, 81, 14],⟨areaIndex (0,5,8),true,(93291/1000000)⟩⟩, .regular ⟨.polynomial 8,[98, 0, 82],⟨areaIndex (0,4,5),true,(279291/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(279291/1000000)⟩, ⟨areaIndex (0,5,8),true,(93291/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(279291/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93291/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15283/50000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmStage1
