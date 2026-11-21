module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((474523/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(88121/100000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19849/50000),(881851/1000000)), ((191429/1000000),(683183/1000000)), ((21133/200000),(645551/1000000)), ((147491/500000),(907/1000)), ((71/100),(1)), ((119863/1000000),(131283/250000))]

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
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(393939/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(162232369/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(606061/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 7 9 2 3 5 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms8 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause8 : Clause := [(terms8.index facts).getD []]

theorem clause8_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause8).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms8 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms8,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation9 : Relation := .fan (1,2,3) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,3,4) 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,4,5) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (3,5,7,9)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 1 2 3 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   clause7_holds S hs,
   clause8_holds S hs,
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[29, 24, 28, 26, 5],⟨areaIndex (1,2,5),true,(49917/500000)⟩⟩, .regular ⟨.polynomial 1,[0, 20, 26, 22, 5],⟨areaIndex (2,5,9),true,(94593/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[26, 22, 25, 23, 6],⟨areaIndex (3,5,7),true,(162431/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 10, 21, 14, 5],⟨areaIndex (2,5,8),true,(104471/500000)⟩⟩,
   .regular ⟨.polynomial 4,[25, 10, 15, 19, 0, 13, 7],⟨areaIndex (5,7,9),true,(52051/500000)⟩⟩, .regular ⟨.polynomial 5,[21, 1, 12],⟨areaIndex (2,4,5),true,(197471/500000)⟩⟩,
   .regular ⟨.polynomial 6,[32],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 7,[21],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 8,[2],⟨areaIndex (2,3,4),false,(302529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[0, 22, 26, 29, 30, 3],⟨areaIndex (2,5,7),true,(76929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[2, 7, 0, 30, 32, 24],⟨areaIndex (3,4,7),true,(49421/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[13, 18, 22, 23, 2, 3],⟨areaIndex (2,3,8),false,(261709/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(261709/500000)⟩, ⟨areaIndex (3,4,7),true,(49421/500000)⟩, ⟨areaIndex (2,5,7),true,(76929/500000)⟩,
   ⟨areaIndex (2,3,4),false,(302529/500000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(197471/500000)⟩, ⟨areaIndex (5,7,9),true,(52051/500000)⟩, ⟨areaIndex (2,5,8),true,(104471/500000)⟩,
   ⟨areaIndex (3,5,7),true,(162431/1000000)⟩, ⟨areaIndex (2,5,9),true,(94593/1000000)⟩, ⟨areaIndex (1,2,5),true,(49917/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[14, 19, 23, 24, 33, 6],⟨areaIndex (2,5,8),true,(236313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[15, 20, 24, 25, 14, 13],⟨areaIndex (3,8,9),false,(593561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[14, 9, 23, 11, 40, 7, 39],⟨areaIndex (1,2,7),true,(8627/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[1, 21, 24, 25, 36, 2, 13],⟨areaIndex (2,5,7),true,(39387/200000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 39, 36],⟨areaIndex (1,2,3),true,(5063/15625)⟩⟩, .regular ⟨.polynomial 10,[37, 34, 6],⟨areaIndex (2,3,4),true,(142421/500000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 5, 25],⟨areaIndex (2,4,5),true,(422313/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 38, 44, 40, 23],⟨areaIndex (2,5,9),true,(118603/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[2, 17, 40, 34, 12],⟨areaIndex (3,4,7),true,(50079/500000)⟩⟩, .regular ⟨.polynomial 3,[42, 28, 2, 32, 23],⟨areaIndex (2,5,8),true,(9711/40000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 28, 33, 37, 0, 31, 10],⟨areaIndex (5,7,9),true,(167343/1000000)⟩⟩, .regular ⟨.polynomial 13,[43, 40, 2],⟨areaIndex (2,3,4),true,(143079/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(143079/500000)⟩, ⟨areaIndex (5,7,9),true,(167343/1000000)⟩, ⟨areaIndex (2,5,8),true,(9711/40000)⟩,
   ⟨areaIndex (3,4,7),true,(50079/500000)⟩, ⟨areaIndex (2,5,9),true,(118603/1000000)⟩, ⟨areaIndex (2,4,5),true,(422313/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(142421/500000)⟩, ⟨areaIndex (1,2,3),true,(5063/15625)⟩, ⟨areaIndex (2,5,7),true,(39387/200000)⟩,
   ⟨areaIndex (1,2,7),true,(8627/62500)⟩, ⟨areaIndex (3,8,9),false,(593561/1000000)⟩, ⟨areaIndex (2,5,8),true,(236313/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 5,[40, 2, 31],⟨areaIndex (2,4,5),true,(17151/40000)⟩⟩, .regular ⟨.polynomial 6,[8],⟨areaIndex (1,2,5),true,(5063/15625)⟩⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (2,3,4),false,(22849/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[19, 24, 11, 47, 3, 41],⟨areaIndex (3,4,7),true,(50227/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[30, 35, 39, 40, 1, 20],⟨areaIndex (2,3,8),false,(51543/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[31, 36, 40, 41, 50, 4],⟨areaIndex (2,5,8),true,(244301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[30, 7, 39, 27, 13, 4, 55],⟨areaIndex (1,2,7),true,(166881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[17, 37, 40, 41, 52, 1, 11],⟨areaIndex (2,5,7),true,(214673/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 55, 52],⟨areaIndex (1,2,3),true,(352881/1000000)⟩⟩, .regular ⟨.polynomial 10,[53, 50, 5],⟨areaIndex (2,3,4),true,(143227/500000)⟩⟩,
   .regular ⟨.polynomial 11,[50, 4, 41],⟨areaIndex (2,4,5),true,(430301/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 54, 60, 56, 39],⟨areaIndex (2,5,9),true,(124637/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(124637/1000000)⟩, ⟨areaIndex (2,4,5),true,(430301/1000000)⟩, ⟨areaIndex (2,3,4),true,(143227/500000)⟩,
   ⟨areaIndex (1,2,3),true,(352881/1000000)⟩, ⟨areaIndex (2,5,7),true,(214673/1000000)⟩, ⟨areaIndex (1,2,7),true,(166881/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(244301/1000000)⟩, ⟨areaIndex (2,3,8),false,(51543/100000)⟩, ⟨areaIndex (3,4,7),true,(50227/500000)⟩,
   ⟨areaIndex (2,3,4),false,(22849/40000)⟩, ⟨areaIndex (1,2,5),true,(5063/15625)⟩, ⟨areaIndex (2,4,5),true,(17151/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 12,[2, 33, 56, 50, 28],⟨areaIndex (3,4,7),true,(100521/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 44, 2, 48, 39],⟨areaIndex (2,5,8),true,(244661/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 44, 49, 53, 0, 47, 9],⟨areaIndex (5,7,9),true,(170277/1000000)⟩⟩, .regular ⟨.polynomial 13,[59, 56, 2],⟨areaIndex (2,3,4),true,(286521/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[56, 2, 47],⟨areaIndex (2,4,5),true,(430661/1000000)⟩⟩, .regular ⟨.polynomial 6,[8],⟨areaIndex (1,2,5),true,(352881/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[1],⟨areaIndex (2,3,4),false,(569339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[35, 40, 11, 63, 3, 57],⟨areaIndex (3,4,7),true,(12567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[46, 51, 55, 56, 1, 36],⟨areaIndex (2,3,8),false,(102997/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[47, 52, 56, 57, 66, 4],⟨areaIndex (2,5,8),true,(122373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[46, 7, 55, 43, 13, 4, 71],⟨areaIndex (1,2,7),true,(177043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,5, true⟩,[33, 53, 56, 57, 68, 1, 11],⟨areaIndex (2,5,7),true,(109443/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(109443/500000)⟩, ⟨areaIndex (1,2,7),true,(177043/1000000)⟩, ⟨areaIndex (2,5,8),true,(122373/500000)⟩,
   ⟨areaIndex (2,3,8),false,(102997/200000)⟩, ⟨areaIndex (3,4,7),true,(12567/125000)⟩, ⟨areaIndex (2,3,4),false,(569339/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(352881/1000000)⟩, ⟨areaIndex (2,4,5),true,(430661/1000000)⟩, ⟨areaIndex (2,3,4),true,(286521/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(170277/1000000)⟩, ⟨areaIndex (2,5,8),true,(244661/1000000)⟩, ⟨areaIndex (3,4,7),true,(100521/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 9,[1, 71, 68],⟨areaIndex (1,2,3),true,(363043/1000000)⟩⟩, .regular ⟨.polynomial 10,[69, 66, 5],⟨areaIndex (2,3,4),true,(35817/125000)⟩⟩,
   .regular ⟨.polynomial 11,[66, 4, 57],⟨areaIndex (2,4,5),true,(215373/500000)⟩⟩, .regular ⟨.polynomial 12,[1, 48, 71, 65, 43],⟨areaIndex (3,4,7),true,(100539/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[73, 59, 1, 63, 54],⟨areaIndex (2,5,8),true,(122383/500000)⟩⟩, .regular ⟨.polynomial 4,[74, 59, 64, 68, 0, 62, 8],⟨areaIndex (5,7,9),true,(170443/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[74, 71, 2],⟨areaIndex (2,3,4),true,(286539/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 2, 62],⟨areaIndex (2,4,5),true,(215383/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7],⟨areaIndex (1,2,5),true,(363043/1000000)⟩⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,3,4),false,(284617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, false⟩,[50, 55, 10, 78, 3, 72],⟨areaIndex (3,4,7),true,(5027/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[61, 66, 70, 71, 1, 51],⟨areaIndex (2,3,8),false,(6437/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(6437/12500)⟩, ⟨areaIndex (3,4,7),true,(5027/50000)⟩, ⟨areaIndex (2,3,4),false,(284617/500000)⟩,
   ⟨areaIndex (1,2,5),true,(363043/1000000)⟩, ⟨areaIndex (2,4,5),true,(215383/500000)⟩, ⟨areaIndex (2,3,4),true,(286539/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(170443/1000000)⟩, ⟨areaIndex (2,5,8),true,(122383/500000)⟩, ⟨areaIndex (3,4,7),true,(100539/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(215373/500000)⟩, ⟨areaIndex (2,3,4),true,(35817/125000)⟩, ⟨areaIndex (1,2,3),true,(363043/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[62, 67, 71, 72, 81, 4],⟨areaIndex (2,5,8),true,(244771/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[61, 7, 70, 58, 12, 4, 86],⟨areaIndex (1,2,7),true,(36077/200000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 85, 82],⟨areaIndex (1,2,3),true,(73277/200000)⟩⟩, .regular ⟨.polynomial 10,[83, 80, 4],⟨areaIndex (2,3,4),true,(14327/50000)⟩⟩,
   .regular ⟨.polynomial 11,[80, 3, 71],⟨areaIndex (2,4,5),true,(430771/1000000)⟩⟩, .regular ⟨.polynomial 3,[86, 72, 0, 76, 67],⟨areaIndex (2,5,8),true,(61193/250000)⟩⟩,
   .regular ⟨.polynomial 4,[87, 72, 77, 81, 0, 75, 6],⟨areaIndex (5,7,9),true,(42613/250000)⟩⟩, .regular ⟨.polynomial 5,[83, 1, 74],⟨areaIndex (2,4,5),true,(107693/250000)⟩⟩,
   .regular ⟨.polynomial 6,[5],⟨areaIndex (1,2,5),true,(73277/200000)⟩⟩, .regular ⟨.polynomial 8,[1],⟨areaIndex (2,3,4),false,(142307/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[72, 77, 81, 82, 0, 62],⟨areaIndex (2,3,8),false,(514959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[71, 4, 80, 68, 8, 2, 96],⟨areaIndex (1,2,7),true,(181469/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(181469/1000000)⟩, ⟨areaIndex (2,3,8),false,(514959/1000000)⟩, ⟨areaIndex (2,3,4),false,(142307/250000)⟩,
   ⟨areaIndex (1,2,5),true,(73277/200000)⟩, ⟨areaIndex (2,4,5),true,(107693/250000)⟩, ⟨areaIndex (5,7,9),true,(42613/250000)⟩,
   ⟨areaIndex (2,5,8),true,(61193/250000)⟩, ⟨areaIndex (2,4,5),true,(430771/1000000)⟩, ⟨areaIndex (2,3,4),true,(14327/50000)⟩,
   ⟨areaIndex (1,2,3),true,(73277/200000)⟩, ⟨areaIndex (1,2,7),true,(36077/200000)⟩, ⟨areaIndex (2,5,8),true,(244771/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[0, 95, 92],⟨areaIndex (1,2,3),true,(367469/1000000)⟩⟩, .regular ⟨.polynomial 4,[94, 79, 84, 88, 7, 82, 2],⟨areaIndex (5,7,9),true,(170453/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[71, 83, 0],⟨areaIndex (3,5,9),true,(106471/250000)⟩⟩, .regular ⟨.polynomial 6,[2],⟨areaIndex (1,2,5),true,(367469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[76, 2, 85, 73, 3, 0, 101],⟨areaIndex (1,2,7),true,(9091/50000)⟩⟩, .regular ⟨.polynomial 9,[0, 100, 97],⟨areaIndex (1,2,3),true,(18391/50000)⟩⟩,
   .regular ⟨.polynomial 6,[0],⟨areaIndex (1,2,5),true,(18391/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[79, 5, 88, 76, 1, 0, 104],⟨areaIndex (1,2,7),true,(90967/500000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 103, 100],⟨areaIndex (1,2,3),true,(183967/500000)⟩⟩, .regular ⟨.polynomial 6,[0],⟨areaIndex (1,2,5),true,(183967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[82, 8, 91, 79, 1, 0, 107],⟨areaIndex (1,2,7),true,(181971/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 106, 103],⟨areaIndex (1,2,3),true,(367971/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(367971/1000000)⟩, ⟨areaIndex (1,2,7),true,(181971/1000000)⟩, ⟨areaIndex (1,2,5),true,(183967/500000)⟩,
   ⟨areaIndex (1,2,3),true,(183967/500000)⟩, ⟨areaIndex (1,2,7),true,(90967/500000)⟩, ⟨areaIndex (1,2,5),true,(18391/50000)⟩,
   ⟨areaIndex (1,2,3),true,(18391/50000)⟩, ⟨areaIndex (1,2,7),true,(9091/50000)⟩, ⟨areaIndex (1,2,5),true,(367469/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(106471/250000)⟩, ⟨areaIndex (5,7,9),true,(170453/1000000)⟩, ⟨areaIndex (1,2,3),true,(367469/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[0],⟨areaIndex (1,2,5),true,(367971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[85, 11, 94, 82, 1, 0, 110],⟨areaIndex (1,2,7),true,(181983/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 109, 106],⟨areaIndex (1,2,3),true,(367983/1000000)⟩⟩, .regular ⟨.polynomial 15,[0, 19, 2, 23, 79],⟨areaIndex (1,2,4),true,(73219/200000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 14, 112, 103, 3, 97, 80],⟨areaIndex (1,7,9),true,(212633/1000000)⟩⟩, .regular ⟨.polynomial 17,[112, 0, 98],⟨areaIndex (1,3,9),true,(398633/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[3],⟨areaIndex (1,2,5),true,(367983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[93, 98, 102, 103, 4, 3, 0],⟨areaIndex (1,2,8),true,(183493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[92, 18, 101, 89, 5, 1, 117],⟨areaIndex (1,2,7),true,(181987/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(181987/1000000)⟩, ⟨areaIndex (1,2,8),true,(183493/500000)⟩, ⟨areaIndex (1,2,5),true,(367983/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(398633/1000000)⟩, ⟨areaIndex (1,7,9),true,(212633/1000000)⟩, ⟨areaIndex (1,2,4),true,(73219/200000)⟩,
   ⟨areaIndex (1,2,3),true,(367983/1000000)⟩, ⟨areaIndex (1,2,7),true,(181983/1000000)⟩, ⟨areaIndex (1,2,5),true,(367971/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(367983/1000000)⟩, ⟨areaIndex (1,2,7),true,(181987/1000000)⟩, ⟨areaIndex (1,2,8),true,(183493/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(398633/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(212633/1000000)⟩, ⟨areaIndex (2,3,4),true,(14327/50000)⟩, ⟨areaIndex (2,3,4),false,(142307/250000)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,8),false,(514959/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(106471/250000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmmmpmStage0
