module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmppmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341753/500000)), ((21139/200000),(201211/500000)), ((474029/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((79249/250000),(881531/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((229873/500000),(881851/1000000)), ((47713/250000),(683183/1000000)), ((21133/200000),(642737/1000000)), ((330859/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(461543/1000000))]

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
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,3,4),false,(668399931/1000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(775868049747/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(175167475871/500000000000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (668399931/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[4, 5]), ((-1),[0, 4])] (775868049747/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (175167475871/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 4 8 0 2 3 5

def clause1 : Clause := [(relation1.index facts true).getD []]

def terms2 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause2 : Clause := [(terms2.index facts).getD []]

theorem clause2_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause2).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms3 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause3 : Clause := [(terms3.index facts).getD []]

theorem clause3_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause3).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms3 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms3,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation5 : Relation := .fan (1,2,3) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (3,8,9) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 3 5 7 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 9 1 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   clause2_holds S hs,
   clause3_holds S hs,
   clause4_holds S hs,
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 18, 21, 19, 2],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 1,[31, 10, 20, 27, 30, 12, 5],⟨areaIndex (2,4,8),true,(27721/250000)⟩⟩,
   .regular ⟨.polynomial 2,[26],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 3,[16],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 4,[24],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[8, 14, 30, 31, 33, 17, 4],⟨areaIndex (3,7,8),true,(50661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,3, true⟩,[1, 15, 21, 4, 7, 2],⟨areaIndex (2,3,8),false,(11863/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[7, 14, 17, 6, 31, 4, 30],⟨areaIndex (1,2,7),true,(27099/200000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 29, 26],⟨areaIndex (1,2,3),true,(64299/200000)⟩⟩, .regular ⟨.polynomial 6,[3, 19, 14],⟨areaIndex (3,8,9),true,(143661/500000)⟩⟩,
   .regular ⟨.polynomial 7,[18, 27, 15, 29, 16, 28, 3],⟨areaIndex (5,7,9),true,(97021/1000000)⟩⟩, .regular ⟨.polynomial 2,[2],⟨areaIndex (1,2,5),true,(64299/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(64299/200000)⟩, ⟨areaIndex (5,7,9),true,(97021/1000000)⟩, ⟨areaIndex (3,8,9),true,(143661/500000)⟩,
   ⟨areaIndex (1,2,3),true,(64299/200000)⟩, ⟨areaIndex (1,2,7),true,(27099/200000)⟩, ⟨areaIndex (2,3,8),false,(11863/15625)⟩,
   ⟨areaIndex (3,7,8),true,(50661/500000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(27721/250000)⟩, ⟨areaIndex (3,5,7),true,(162431/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[12, 1, 22, 11, 3, 0, 35],⟨areaIndex (1,2,7),true,(146333/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 34, 31],⟨areaIndex (1,2,3),true,(332333/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(332333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[15, 4, 25, 14, 1, 0, 38],⟨areaIndex (1,2,7),true,(74431/500000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 37, 34],⟨areaIndex (1,2,3),true,(167431/500000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(167431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[18, 7, 28, 17, 1, 0, 41],⟨areaIndex (1,2,7),true,(149453/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 40, 37],⟨areaIndex (1,2,3),true,(335453/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(335453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[21, 10, 31, 20, 1, 0, 44],⟨areaIndex (1,2,7),true,(149591/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 43, 40],⟨areaIndex (1,2,3),true,(335591/1000000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(335591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(335591/1000000)⟩, ⟨areaIndex (1,2,3),true,(335591/1000000)⟩, ⟨areaIndex (1,2,7),true,(149591/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(335453/1000000)⟩, ⟨areaIndex (1,2,3),true,(335453/1000000)⟩, ⟨areaIndex (1,2,7),true,(149453/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(167431/500000)⟩, ⟨areaIndex (1,2,3),true,(167431/500000)⟩, ⟨areaIndex (1,2,7),true,(74431/500000)⟩,
   ⟨areaIndex (1,2,5),true,(332333/1000000)⟩, ⟨areaIndex (1,2,3),true,(332333/1000000)⟩, ⟨areaIndex (1,2,7),true,(146333/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[24, 13, 34, 23, 1, 0, 47],⟨areaIndex (1,2,7),true,(149623/1000000)⟩⟩, .regular ⟨.polynomial 5,[0, 46, 43],⟨areaIndex (1,2,3),true,(335623/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(335623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[27, 16, 37, 26, 1, 0, 50],⟨areaIndex (1,2,7),true,(14963/100000)⟩⟩,
   .regular ⟨.polynomial 5,[0, 49, 46],⟨areaIndex (1,2,3),true,(33563/100000)⟩⟩, .regular ⟨.polynomial 2,[0],⟨areaIndex (1,2,5),true,(33563/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[30, 19, 40, 29, 1, 0, 53],⟨areaIndex (1,2,7),true,(2338/15625)⟩⟩, .regular ⟨.polynomial 5,[0, 52, 49],⟨areaIndex (1,2,3),true,(20977/62500)⟩⟩,
   .regular ⟨.polynomial 8,[0, 21, 54, 46, 2, 42, 28],⟨areaIndex (1,7,9),true,(132459/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(132459/1000000)⟩, ⟨areaIndex (1,2,3),true,(20977/62500)⟩, ⟨areaIndex (1,2,7),true,(2338/15625)⟩,
   ⟨areaIndex (1,2,5),true,(33563/100000)⟩, ⟨areaIndex (1,2,3),true,(33563/100000)⟩, ⟨areaIndex (1,2,7),true,(14963/100000)⟩,
   ⟨areaIndex (1,2,5),true,(335623/1000000)⟩, ⟨areaIndex (1,2,3),true,(335623/1000000)⟩, ⟨areaIndex (1,2,7),true,(149623/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(20977/62500)⟩,
   ⟨areaIndex (1,2,7),true,(2338/15625)⟩, ⟨areaIndex (1,7,9),true,(132459/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(143661/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replay_sound hs hx hr hb0 steps0_checked
  have hb2 := replay_sound hs hx hr hb1 steps1_checked
  have hb3 := replay_sound hs hx hr hb2 steps2_checked
  have hsub : exported.all (state2.contains) = true := by decide +kernel
  intro e he
  exact hb3 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmppmmStage1
