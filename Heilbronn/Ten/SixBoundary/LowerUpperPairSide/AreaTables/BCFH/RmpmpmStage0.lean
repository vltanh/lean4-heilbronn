module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmStage0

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(898825378733/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,2,4,7)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (0,2,4,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,2,8) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (0,4,7) 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .fan (2,5,8) 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (4,5,7) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .fan (2,4,5) 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 3 8 0 2 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 15],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 15],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[34, 13, 32, 16, 0],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 3,[35, 7, 28, 0, 2],⟨areaIndex (2,4,8),true,(106857/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 34, 1],⟨areaIndex (0,4,7),false,(341677/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 30, 1],⟨areaIndex (0,2,8),false,(17043/25000)⟩⟩,
   .regular ⟨.polynomial 6,[22],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[10, 25, 35, 37, 30, 19, 14],⟨areaIndex (5,7,8),true,(22449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[10, 4, 33, 37, 39, 9],⟨areaIndex (2,5,8),false,(41903/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[3, 20, 31, 39, 41, 5],⟨areaIndex (2,4,7),true,(27313/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,4, false⟩,[5, 14, 32, 35, 42, 0],⟨areaIndex (2,4,8),true,(109317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[12, 17, 24, 1, 13, 38],⟨areaIndex (0,4,7),false,(3339/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(3339/5000)⟩, ⟨areaIndex (2,4,8),true,(109317/1000000)⟩, ⟨areaIndex (2,4,7),true,(27313/250000)⟩,
   ⟨areaIndex (2,5,8),false,(41903/62500)⟩, ⟨areaIndex (5,7,8),true,(22449/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (0,2,8),false,(17043/25000)⟩, ⟨areaIndex (0,4,7),false,(341677/500000)⟩, ⟨areaIndex (2,4,8),true,(106857/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(105223/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 18, 25, 2, 13],⟨areaIndex (4,5,7),false,(27173/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 5, 24, 26, 29, 2],⟨areaIndex (2,4,7),true,(11143/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[14, 19, 21, 23, 42, 40, 38],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[2, 7, 19, 20, 31, 1],⟨areaIndex (2,4,8),true,(110263/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 1, 27],⟨areaIndex (0,2,8),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 8,[42, 2, 21],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 9,[31, 29, 10],⟨areaIndex (2,5,8),true,(59649/200000)⟩⟩, .regular ⟨.polynomial 10,[24, 23, 11],⟨areaIndex (4,5,7),true,(59649/200000)⟩⟩,
   .regular ⟨.polynomial 11,[36, 31, 4, 33, 11],⟨areaIndex (2,4,7),true,(111561/1000000)⟩⟩, .regular ⟨.polynomial 12,[40, 29, 38, 31, 14],⟨areaIndex (3,5,9),true,(105607/500000)⟩⟩,
   .regular ⟨.polynomial 3,[54, 26, 47, 1, 10],⟨areaIndex (2,4,8),true,(22437/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[26, 41, 51, 53, 46, 4, 30],⟨areaIndex (5,7,8),true,(28559/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(28559/250000)⟩, ⟨areaIndex (2,4,8),true,(22437/200000)⟩, ⟨areaIndex (3,5,9),true,(105607/500000)⟩,
   ⟨areaIndex (2,4,7),true,(111561/1000000)⟩, ⟨areaIndex (4,5,7),true,(59649/200000)⟩, ⟨areaIndex (2,5,8),true,(59649/200000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,8),true,(154309/500000)⟩, ⟨areaIndex (2,4,8),true,(110263/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (2,4,7),true,(11143/100000)⟩, ⟨areaIndex (4,5,7),false,(27173/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[26, 1, 49, 7, 55, 25],⟨areaIndex (2,5,8),false,(332279/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[26, 5, 38, 4, 27, 52],⟨areaIndex (0,4,7),false,(20789/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 37, 39, 42, 3],⟨areaIndex (2,4,7),true,(112819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[27, 32, 34, 36, 55, 9, 51],⟨areaIndex (0,7,8),true,(63667/500000)⟩⟩,
   .regular ⟨.polynomial 7,[58, 0, 39],⟨areaIndex (0,2,8),true,(156667/500000)⟩⟩, .regular ⟨.polynomial 8,[54, 1, 33],⟨areaIndex (0,4,7),true,(156667/500000)⟩⟩,
   .regular ⟨.polynomial 9,[43, 41, 6],⟨areaIndex (2,5,8),true,(75059/250000)⟩⟩, .regular ⟨.polynomial 10,[36, 35, 7],⟨areaIndex (4,5,7),true,(75059/250000)⟩⟩,
   .regular ⟨.polynomial 3,[64, 36, 57, 5, 6],⟨areaIndex (2,4,8),true,(112791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[36, 51, 61, 63, 56, 2, 40],⟨areaIndex (5,7,8),true,(57221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[36, 1, 59, 5, 65, 35],⟨areaIndex (2,5,8),false,(41493/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[36, 3, 48, 8, 37, 62],⟨areaIndex (0,4,7),false,(663857/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(663857/1000000)⟩, ⟨areaIndex (2,5,8),false,(41493/62500)⟩, ⟨areaIndex (5,7,8),true,(57221/500000)⟩,
   ⟨areaIndex (2,4,8),true,(112791/1000000)⟩, ⟨areaIndex (4,5,7),true,(75059/250000)⟩, ⟨areaIndex (2,5,8),true,(75059/250000)⟩,
   ⟨areaIndex (0,4,7),true,(156667/500000)⟩, ⟨areaIndex (0,2,8),true,(156667/500000)⟩, ⟨areaIndex (0,7,8),true,(63667/500000)⟩,
   ⟨areaIndex (2,4,7),true,(112819/1000000)⟩, ⟨areaIndex (0,4,7),false,(20789/31250)⟩, ⟨areaIndex (2,5,8),false,(332279/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 47, 49, 52, 3],⟨areaIndex (2,4,7),true,(56509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[37, 42, 44, 46, 65, 7, 61],⟨areaIndex (0,7,8),true,(25617/200000)⟩⟩,
   .regular ⟨.polynomial 7,[68, 0, 49],⟨areaIndex (0,2,8),true,(62817/200000)⟩⟩, .regular ⟨.polynomial 8,[64, 1, 43],⟨areaIndex (0,4,7),true,(62817/200000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 3, 53],⟨areaIndex (4,5,7),false,(675559/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 52, 7],⟨areaIndex (2,5,8),true,(150221/500000)⟩⟩,
   .regular ⟨.polynomial 10,[47, 46, 8],⟨areaIndex (4,5,7),true,(150221/500000)⟩⟩, .regular ⟨.polynomial 3,[75, 47, 68, 6, 7],⟨areaIndex (2,4,8),true,(22611/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[47, 62, 72, 74, 67, 2, 51],⟨areaIndex (5,7,8),true,(114463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[47, 1, 70, 6, 76, 46],⟨areaIndex (2,5,8),false,(165899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[47, 3, 59, 9, 48, 73],⟨areaIndex (0,4,7),false,(663637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 58, 60, 63, 3],⟨areaIndex (2,4,7),true,(22621/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(22621/200000)⟩, ⟨areaIndex (0,4,7),false,(663637/1000000)⟩, ⟨areaIndex (2,5,8),false,(165899/250000)⟩,
   ⟨areaIndex (5,7,8),true,(114463/1000000)⟩, ⟨areaIndex (2,4,8),true,(22611/200000)⟩, ⟨areaIndex (4,5,7),true,(150221/500000)⟩,
   ⟨areaIndex (2,5,8),true,(150221/500000)⟩, ⟨areaIndex (4,5,7),false,(675559/1000000)⟩, ⟨areaIndex (0,4,7),true,(62817/200000)⟩,
   ⟨areaIndex (0,2,8),true,(62817/200000)⟩, ⟨areaIndex (0,7,8),true,(25617/200000)⟩, ⟨areaIndex (2,4,7),true,(56509/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[48, 53, 55, 57, 76, 8, 72],⟨areaIndex (0,7,8),true,(32051/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[8, 4, 53, 54, 69, 68, 67],⟨areaIndex (2,3,8),true,(17721/125000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 1, 61],⟨areaIndex (0,2,8),true,(78551/250000)⟩⟩, .regular ⟨.polynomial 8,[76, 2, 55],⟨areaIndex (0,4,7),true,(78551/250000)⟩⟩,
   .regular ⟨.polynomial 9,[65, 63, 7],⟨areaIndex (2,5,8),true,(300463/1000000)⟩⟩, .regular ⟨.polynomial 10,[58, 57, 8],⟨areaIndex (4,5,7),true,(300463/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[86, 58, 79, 6, 7],⟨areaIndex (2,4,8),true,(22621/200000)⟩⟩, .regular ⟨.polynomial 14,[87, 62, 82, 5, 86, 64, 56],⟨areaIndex (0,3,8),true,(48989/500000)⟩⟩,
   .regular ⟨.polynomial 15,[0, 81, 65],⟨areaIndex (0,3,4),true,(141989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[60, 75, 85, 87, 80, 4, 64],⟨areaIndex (5,7,8),true,(22893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[60, 3, 83, 7, 89, 59],⟨areaIndex (2,5,8),false,(663541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[60, 5, 72, 11, 61, 86],⟨areaIndex (0,4,7),false,(663541/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(663541/1000000)⟩, ⟨areaIndex (2,5,8),false,(663541/1000000)⟩, ⟨areaIndex (5,7,8),true,(22893/200000)⟩,
   ⟨areaIndex (0,3,4),true,(141989/500000)⟩, ⟨areaIndex (0,3,8),true,(48989/500000)⟩, ⟨areaIndex (2,4,8),true,(22621/200000)⟩,
   ⟨areaIndex (4,5,7),true,(300463/1000000)⟩, ⟨areaIndex (2,5,8),true,(300463/1000000)⟩, ⟨areaIndex (0,4,7),true,(78551/250000)⟩,
   ⟨areaIndex (0,2,8),true,(78551/250000)⟩, ⟨areaIndex (2,3,8),true,(17721/125000)⟩, ⟨areaIndex (0,7,8),true,(32051/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 71, 73, 76, 5],⟨areaIndex (2,4,7),true,(113121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[61, 66, 68, 70, 89, 9, 85],⟨areaIndex (0,7,8),true,(128223/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[92, 0, 73],⟨areaIndex (0,2,8),true,(314223/1000000)⟩⟩, .regular ⟨.polynomial 8,[88, 1, 67],⟨areaIndex (0,4,7),true,(314223/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[77, 75, 6],⟨areaIndex (2,5,8),true,(60093/200000)⟩⟩, .regular ⟨.polynomial 10,[70, 69, 7],⟨areaIndex (4,5,7),true,(60093/200000)⟩⟩,
   .regular ⟨.polynomial 16,[99, 74, 9, 83, 59],⟨areaIndex (0,3,9),true,(171101/1000000)⟩⟩, .regular ⟨.polynomial 3,[99, 71, 92, 6, 7],⟨areaIndex (2,4,8),true,(113123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[71, 86, 96, 98, 91, 3, 75],⟨areaIndex (5,7,8),true,(57233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[71, 1, 94, 6, 100, 70],⟨areaIndex (2,5,8),false,(663521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[71, 4, 83, 9, 72, 97],⟨areaIndex (0,4,7),false,(663523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 2, 82, 84, 87, 3],⟨areaIndex (2,4,7),true,(113127/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(113127/1000000)⟩, ⟨areaIndex (0,4,7),false,(663523/1000000)⟩, ⟨areaIndex (2,5,8),false,(663521/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(57233/500000)⟩, ⟨areaIndex (2,4,8),true,(113123/1000000)⟩, ⟨areaIndex (0,3,9),true,(171101/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(60093/200000)⟩, ⟨areaIndex (2,5,8),true,(60093/200000)⟩, ⟨areaIndex (0,4,7),true,(314223/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(314223/1000000)⟩, ⟨areaIndex (0,7,8),true,(128223/1000000)⟩, ⟨areaIndex (2,4,7),true,(113121/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[72, 77, 79, 81, 100, 8, 96],⟨areaIndex (0,7,8),true,(64113/500000)⟩⟩, .regular ⟨.polynomial 7,[103, 0, 84],⟨areaIndex (0,2,8),true,(157113/500000)⟩⟩,
   .regular ⟨.polynomial 8,[99, 1, 78],⟨areaIndex (0,4,7),true,(157113/500000)⟩⟩, .regular ⟨.polynomial 10,[80, 79, 6],⟨areaIndex (4,5,7),true,(150233/500000)⟩⟩,
   .regular ⟨.polynomial 3,[108, 80, 101, 4, 5],⟨areaIndex (2,4,8),true,(113127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[79, 0, 102, 3, 108, 78],⟨areaIndex (2,5,8),false,(165879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[79, 2, 91, 6, 80, 105],⟨areaIndex (0,4,7),false,(165879/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[1, 10, 90, 92, 95, 2],⟨areaIndex (2,4,7),true,(14141/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[80, 85, 87, 89, 108, 5, 104],⟨areaIndex (0,7,8),true,(128227/1000000)⟩⟩, .regular ⟨.polynomial 7,[111, 0, 92],⟨areaIndex (0,2,8),true,(314227/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[114, 86, 107, 2, 3],⟨areaIndex (2,4,8),true,(113129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,5, false⟩,[85, 0, 108, 1, 114, 84],⟨areaIndex (2,5,8),false,(331757/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(331757/500000)⟩, ⟨areaIndex (2,4,8),true,(113129/1000000)⟩, ⟨areaIndex (0,2,8),true,(314227/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128227/1000000)⟩, ⟨areaIndex (2,4,7),true,(14141/125000)⟩, ⟨areaIndex (0,4,7),false,(165879/250000)⟩,
   ⟨areaIndex (2,5,8),false,(165879/250000)⟩, ⟨areaIndex (2,4,8),true,(113127/1000000)⟩, ⟨areaIndex (4,5,7),true,(150233/500000)⟩,
   ⟨areaIndex (0,4,7),true,(157113/500000)⟩, ⟨areaIndex (0,2,8),true,(157113/500000)⟩, ⟨areaIndex (0,7,8),true,(64113/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[0, 15, 95, 97, 100, 1],⟨areaIndex (2,4,7),true,(113129/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(113129/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(171101/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(113129/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(113129/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(105607/500000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmpmStage0
