module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(589857/1000000)), ((45169/100000),(881577/1000000)), ((83193/200000),(907/1000)), ((45169/100000),(881577/1000000)), ((436341/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((170457/1000000),(788577/1000000)), ((119863/1000000),(188523/250000)), ((21133/200000),(580613/1000000)), ((10339/31250),(907/1000)), ((71/100),(1)), ((119863/1000000),(184347/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,8,9),false,(5069729729/6250000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩]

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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (5069729729/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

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

def relation7 : Relation := .fan (2,4,8) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (3,5,7) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (2,3,7,8)

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (2,4,5,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 0 3 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   clause4_holds S hs,
   clause5_holds S hs,
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 19, 17],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 17, 8],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[22, 17, 21, 18, 0],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 3,[23, 9, 0, 10, 2],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 5,[19],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 6,[26],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[11, 30, 41, 43, 39, 25, 19],⟨areaIndex (4,7,8),true,(28161/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[11, 15, 39, 40, 42, 21, 18],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[10, 14, 35, 36, 38, 21, 20],⟨areaIndex (3,4,7),true,(3961/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[4, 19, 6, 32, 4],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[5, 20, 7, 33, 36, 11],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (3,4,7),true,(3961/40000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (4,7,8),true,(28161/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(106857/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 3, 27, 35, 36, 8],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 21, 0, 32, 13],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 6, 29, 33, 34, 10],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[1, 21, 7, 22, 35, 0],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[16, 35, 1],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 7,[36, 32, 9],⟨areaIndex (2,4,8),true,(74661/250000)⟩⟩,
   .regular ⟨.polynomial 8,[27, 9, 24],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩, .regular ⟨.polynomial 2,[39, 34, 38, 3, 7],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 9,[50, 1, 48, 44, 22],⟨areaIndex (2,3,7),true,(93481/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 32, 42, 35, 14],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 3,[42, 28, 2, 29, 5],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 38, 14],⟨areaIndex (2,3,8),true,(150887/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(150887/500000)⟩, ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (2,3,7),true,(93481/1000000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(74661/250000)⟩, ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(110607/1000000)⟩, ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 12,[24, 43, 4],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[29, 4, 59, 61, 57, 7, 37],⟨areaIndex (4,7,8),true,(114719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[29, 33, 57, 58, 60, 16, 7],⟨areaIndex (3,7,8),true,(3709/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[21, 36, 4, 3, 52, 27],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 2, 43, 47, 48, 5],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 35, 3, 36, 49, 0],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩,
   .regular ⟨.polynomial 0,[30, 49, 1],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩, .regular ⟨.polynomial 7,[50, 46, 5],⟨areaIndex (2,4,8),true,(300719/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[41, 5, 38],⟨areaIndex (3,5,7),true,(19043/62500)⟩⟩, .regular ⟨.polynomial 2,[53, 48, 52, 3, 5],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩,
   .regular ⟨.polynomial 9,[64, 1, 62, 58, 36],⟨areaIndex (2,3,7),true,(469/5000)⟩⟩, .regular ⟨.polynomial 3,[55, 41, 1, 42, 4],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (2,3,7),true,(469/5000)⟩, ⟨areaIndex (2,5,7),true,(55887/500000)⟩,
   ⟨areaIndex (3,5,7),true,(19043/62500)⟩, ⟨areaIndex (2,4,8),true,(300719/1000000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩,
   ⟨areaIndex (2,5,8),true,(27647/250000)⟩, ⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(3709/31250)⟩, ⟨areaIndex (4,7,8),true,(114719/1000000)⟩, ⟨areaIndex (4,5,7),false,(677603/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 11,[1, 51, 9],⟨areaIndex (2,3,8),true,(19093/62500)⟩⟩, .regular ⟨.polynomial 12,[37, 56, 3],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[42, 3, 72, 74, 70, 6, 50],⟨areaIndex (4,7,8),true,(57469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 46, 70, 71, 73, 29, 6],⟨areaIndex (3,7,8),true,(59547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[34, 49, 4, 3, 65, 40],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 2, 56, 60, 61, 5],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[4, 48, 3, 49, 62, 0],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩, .regular ⟨.polynomial 0,[43, 62, 1],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩,
   .regular ⟨.polynomial 7,[63, 59, 5],⟨areaIndex (2,4,8),true,(150469/500000)⟩⟩, .regular ⟨.polynomial 8,[54, 5, 51],⟨areaIndex (3,5,7),true,(152547/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 61, 65, 3, 5],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩, .regular ⟨.polynomial 9,[77, 1, 75, 71, 49],⟨areaIndex (2,3,7),true,(46919/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(46919/500000)⟩, ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (3,5,7),true,(152547/500000)⟩,
   ⟨areaIndex (2,4,8),true,(150469/500000)⟩, ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,5,8),true,(27683/250000)⟩,
   ⟨areaIndex (2,5,7),true,(111847/1000000)⟩, ⟨areaIndex (2,4,8),false,(334557/500000)⟩, ⟨areaIndex (3,7,8),true,(59547/500000)⟩,
   ⟨areaIndex (4,7,8),true,(57469/500000)⟩, ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (2,3,8),true,(19093/62500)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[68, 54, 1, 55, 4],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩, .regular ⟨.polynomial 13,[84, 0, 61, 44, 81, 73, 49],⟨areaIndex (0,3,8),true,(117651/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 81, 59],⟨areaIndex (0,3,5),true,(303651/1000000)⟩⟩, .regular ⟨.polynomial 11,[3, 66, 11],⟨areaIndex (2,3,8),true,(76483/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[56, 4, 86, 88, 84, 7, 64],⟨areaIndex (4,7,8),true,(114961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[56, 60, 84, 85, 87, 43, 7],⟨areaIndex (3,7,8),true,(119143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[48, 63, 5, 2, 79, 54],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[0, 2, 70, 74, 75, 6],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩,
   .regular ⟨.polynomial 0,[56, 75, 0],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩, .regular ⟨.polynomial 8,[66, 3, 63],⟨areaIndex (3,5,7),true,(305143/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[88, 0, 86, 82, 60],⟨areaIndex (2,3,7),true,(46921/500000)⟩⟩, .regular ⟨.polynomial 3,[79, 65, 3, 66, 2],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(55373/500000)⟩, ⟨areaIndex (2,3,7),true,(46921/500000)⟩, ⟨areaIndex (3,5,7),true,(305143/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩,
   ⟨areaIndex (3,7,8),true,(119143/1000000)⟩, ⟨areaIndex (4,7,8),true,(114961/1000000)⟩, ⟨areaIndex (2,3,8),true,(76483/250000)⟩,
   ⟨areaIndex (0,3,5),true,(303651/1000000)⟩, ⟨areaIndex (0,3,8),true,(117651/1000000)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[54, 0, 69],⟨areaIndex (2,3,8),false,(351627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[64, 68, 92, 93, 95, 51, 3],⟨areaIndex (3,7,8),true,(119149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[1, 0, 77, 3, 57, 11, 93],⟨areaIndex (0,5,7),true,(15237/100000)⟩⟩, .regular ⟨.polynomial 8,[72, 1, 69],⟨areaIndex (3,5,7),true,(305149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[67, 71, 95, 96, 98, 54, 0],⟨areaIndex (3,7,8),true,(2383/20000)⟩⟩, .regular ⟨.polynomial 8,[74, 0, 71],⟨areaIndex (3,5,7),true,(6103/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(6103/20000)⟩, ⟨areaIndex (3,7,8),true,(2383/20000)⟩, ⟨areaIndex (3,5,7),true,(305149/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(15237/100000)⟩, ⟨areaIndex (3,7,8),true,(119149/1000000)⟩, ⟨areaIndex (2,3,8),false,(351627/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(15237/100000)⟩, ⟨areaIndex (3,5,7),true,(6103/20000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩]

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
  have hsub : exported.all (state5.contains) = true := by decide +kernel
  intro e he
  exact hb6 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppStage0
