module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(645551/1000000)), ((277727/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(116807/200000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩]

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
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (116807/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 0 9 3 4 5 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .six 3 5 0 2 4 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (0,2,4,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (0,4,8,9)

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .affine (2,4,5,8)

def clause5 : Clause := [(relation5.index facts true).getD []]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation7 : Relation := .fan (0,2,3) 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (0,2,4) 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (0,4,7) 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .fan (0,4,9) 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .fan (2,4,5) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation13 : Relation := .six 0 4 2 3 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 3 0 7 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 2 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,7,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 4 3 5 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   clause6_holds S hs,
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[21, 7, 17, 11, 2],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[8, 29, 12, 25, 14, 23, 3],⟨areaIndex (0,8,9),true,(103663/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[35, 13, 18, 32, 27, 23, 4],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 28, 19],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[29, 2, 9],⟨areaIndex (0,4,9),true,(289663/1000000)⟩⟩, .regular ⟨.polynomial 5,[21, 4, 12],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 6,[20],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[9, 14, 18, 20, 41, 3, 39],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[10, 15, 19, 21, 37, 34, 31],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[11, 16, 20, 22, 37, 4, 31],⟨areaIndex (0,8,9),true,(76967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[12, 17, 21, 23, 31, 4],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,3,9, false⟩,[13, 18, 22, 24, 12, 11],⟨areaIndex (3,8,9),false,(332673/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(332673/500000)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),true,(76967/500000)⟩,
   ⟨areaIndex (0,7,8),true,(61309/500000)⟩, ⟨areaIndex (0,2,8),true,(157407/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,4,9),true,(289663/1000000)⟩, ⟨areaIndex (0,2,4),true,(311473/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (0,8,9),true,(103663/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[0, 16, 21, 22, 46, 4, 43],⟨areaIndex (0,2,7),true,(128001/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 42, 33],⟨areaIndex (0,2,3),true,(314001/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 39, 30],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩, .regular ⟨.polynomial 9,[40, 6, 21],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩,
   .regular ⟨.polynomial 10,[41, 6, 21],⟨areaIndex (0,4,9),true,(169967/500000)⟩⟩, .regular ⟨.polynomial 11,[33, 6, 24],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 0,[39, 25, 0, 29, 20],⟨areaIndex (2,5,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 5,[35, 0, 26],⟨areaIndex (2,4,5),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(175019/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[23, 28, 32, 34, 7, 6, 53],⟨areaIndex (0,2,8),true,(33613/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[24, 29, 33, 35, 51, 6, 45],⟨areaIndex (0,7,8),true,(63667/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[25, 30, 34, 36, 51, 6, 45],⟨areaIndex (0,8,9),true,(161939/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(161939/1000000)⟩, ⟨areaIndex (0,7,8),true,(63667/500000)⟩, ⟨areaIndex (0,2,8),true,(33613/200000)⟩,
   ⟨areaIndex (2,3,4),false,(175019/250000)⟩, ⟨areaIndex (2,4,5),true,(74981/250000)⟩, ⟨areaIndex (2,5,8),true,(28481/250000)⟩,
   ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (0,4,9),true,(169967/500000)⟩, ⟨areaIndex (0,4,7),true,(154309/500000)⟩,
   ⟨areaIndex (0,2,4),true,(343407/1000000)⟩, ⟨areaIndex (0,2,3),true,(314001/1000000)⟩, ⟨areaIndex (0,2,7),true,(128001/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[26, 31, 35, 37, 3, 17],⟨areaIndex (2,3,8),false,(602859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[13, 29, 34, 35, 11, 3, 56],⟨areaIndex (0,2,7),true,(134383/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 55, 46],⟨areaIndex (0,2,3),true,(320383/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 52, 43],⟨areaIndex (0,2,4),true,(70813/200000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 5, 34],⟨areaIndex (0,4,7),true,(156667/500000)⟩⟩, .regular ⟨.polynomial 10,[54, 5, 34],⟨areaIndex (0,4,9),true,(347939/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 55, 41, 2, 49, 57, 33],⟨areaIndex (2,5,8),true,(114933/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 49, 35, 4, 7, 51, 6],⟨areaIndex (0,7,9),true,(2939/31250)⟩⟩,
   .regular ⟨.polynomial 15,[61, 0, 41],⟨areaIndex (0,3,9),true,(17503/62500)⟩⟩, .regular ⟨.polynomial 5,[49, 2, 40],⟨areaIndex (2,4,5),true,(300933/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(699067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[37, 42, 46, 48, 8, 7, 67],⟨areaIndex (0,2,8),true,(170779/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(170779/1000000)⟩, ⟨areaIndex (2,3,4),false,(699067/1000000)⟩, ⟨areaIndex (2,4,5),true,(300933/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(17503/62500)⟩, ⟨areaIndex (0,7,9),true,(2939/31250)⟩, ⟨areaIndex (2,5,8),true,(114933/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347939/1000000)⟩, ⟨areaIndex (0,4,7),true,(156667/500000)⟩, ⟨areaIndex (0,2,4),true,(70813/200000)⟩,
   ⟨areaIndex (0,2,3),true,(320383/1000000)⟩, ⟨areaIndex (0,2,7),true,(134383/1000000)⟩, ⟨areaIndex (2,3,8),false,(602859/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[38, 43, 47, 49, 65, 7, 59],⟨areaIndex (0,7,8),true,(25617/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[39, 44, 48, 50, 4, 7, 59],⟨areaIndex (0,8,9),true,(8169/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[40, 45, 49, 51, 3, 31],⟨areaIndex (2,3,8),false,(301349/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[27, 43, 48, 49, 12, 3, 70],⟨areaIndex (0,2,7),true,(67827/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 69, 60],⟨areaIndex (0,2,3),true,(160827/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 66, 57],⟨areaIndex (0,2,4),true,(356779/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 5, 48],⟨areaIndex (0,4,7),true,(62817/200000)⟩⟩, .regular ⟨.polynomial 10,[68, 5, 48],⟨areaIndex (0,4,9),true,(17469/50000)⟩⟩,
   .regular ⟨.polynomial 13,[65, 69, 55, 2, 63, 71, 47],⟨areaIndex (2,5,8),true,(11523/100000)⟩⟩, .regular ⟨.polynomial 14,[8, 63, 49, 4, 7, 65, 6],⟨areaIndex (0,7,9),true,(5913/62500)⟩⟩,
   .regular ⟨.polynomial 15,[75, 0, 55],⟨areaIndex (0,3,9),true,(8769/31250)⟩⟩, .regular ⟨.polynomial 5,[63, 2, 54],⟨areaIndex (2,4,5),true,(30123/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(30123/100000)⟩, ⟨areaIndex (0,3,9),true,(8769/31250)⟩, ⟨areaIndex (0,7,9),true,(5913/62500)⟩,
   ⟨areaIndex (2,5,8),true,(11523/100000)⟩, ⟨areaIndex (0,4,9),true,(17469/50000)⟩, ⟨areaIndex (0,4,7),true,(62817/200000)⟩,
   ⟨areaIndex (0,2,4),true,(356779/1000000)⟩, ⟨areaIndex (0,2,3),true,(160827/500000)⟩, ⟨areaIndex (0,2,7),true,(67827/500000)⟩,
   ⟨areaIndex (2,3,8),false,(301349/500000)⟩, ⟨areaIndex (0,8,9),true,(8169/50000)⟩, ⟨areaIndex (0,7,8),true,(25617/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(69877/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[51, 56, 60, 62, 8, 7, 81],⟨areaIndex (0,2,8),true,(171413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[52, 57, 61, 63, 79, 7, 73],⟨areaIndex (0,7,8),true,(32051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[53, 58, 62, 64, 4, 7, 73],⟨areaIndex (0,8,9),true,(163699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[54, 59, 63, 65, 3, 45],⟨areaIndex (2,3,8),false,(602651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[41, 57, 62, 63, 12, 3, 84],⟨areaIndex (0,2,7),true,(1699/12500)⟩⟩,
   .regular ⟨.polynomial 7,[0, 83, 74],⟨areaIndex (0,2,3),true,(1006/3125)⟩⟩, .regular ⟨.polynomial 8,[5, 80, 71],⟨areaIndex (0,2,4),true,(357413/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[81, 5, 62],⟨areaIndex (0,4,7),true,(78551/250000)⟩⟩, .regular ⟨.polynomial 10,[82, 5, 62],⟨areaIndex (0,4,9),true,(349699/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[79, 83, 69, 2, 77, 85, 61],⟨areaIndex (2,5,8),true,(115299/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 77, 63, 4, 7, 79, 6],⟨areaIndex (0,7,9),true,(23681/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(23681/250000)⟩, ⟨areaIndex (2,5,8),true,(115299/1000000)⟩, ⟨areaIndex (0,4,9),true,(349699/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(78551/250000)⟩, ⟨areaIndex (0,2,4),true,(357413/1000000)⟩, ⟨areaIndex (0,2,3),true,(1006/3125)⟩,
   ⟨areaIndex (0,2,7),true,(1699/12500)⟩, ⟨areaIndex (2,3,8),false,(602651/1000000)⟩, ⟨areaIndex (0,8,9),true,(163699/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32051/250000)⟩, ⟨areaIndex (0,2,8),true,(171413/1000000)⟩, ⟨areaIndex (2,3,4),false,(69877/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[89, 0, 69],⟨areaIndex (0,3,9),true,(70181/250000)⟩⟩, .regular ⟨.polynomial 5,[77, 2, 68],⟨areaIndex (2,4,5),true,(301299/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(698701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[65, 70, 74, 76, 8, 7, 95],⟨areaIndex (0,2,8),true,(42889/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[66, 71, 75, 77, 93, 7, 87],⟨areaIndex (0,7,8),true,(128223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[67, 72, 76, 78, 4, 7, 87],⟨areaIndex (0,8,9),true,(20471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[68, 73, 77, 79, 3, 59],⟨areaIndex (2,3,8),false,(7533/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[55, 71, 76, 77, 12, 3, 98],⟨areaIndex (0,2,7),true,(67989/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 97, 88],⟨areaIndex (0,2,3),true,(160989/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 94, 85],⟨areaIndex (0,2,4),true,(89389/250000)⟩⟩,
   .regular ⟨.polynomial 9,[95, 5, 76],⟨areaIndex (0,4,7),true,(314223/1000000)⟩⟩, .regular ⟨.polynomial 10,[96, 5, 76],⟨areaIndex (0,4,9),true,(43721/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(43721/125000)⟩, ⟨areaIndex (0,4,7),true,(314223/1000000)⟩, ⟨areaIndex (0,2,4),true,(89389/250000)⟩,
   ⟨areaIndex (0,2,3),true,(160989/500000)⟩, ⟨areaIndex (0,2,7),true,(67989/500000)⟩, ⟨areaIndex (2,3,8),false,(7533/12500)⟩,
   ⟨areaIndex (0,8,9),true,(20471/125000)⟩, ⟨areaIndex (0,7,8),true,(128223/1000000)⟩, ⟨areaIndex (0,2,8),true,(42889/250000)⟩,
   ⟨areaIndex (2,3,4),false,(698701/1000000)⟩, ⟨areaIndex (2,4,5),true,(301299/1000000)⟩, ⟨areaIndex (0,3,9),true,(70181/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[93, 97, 83, 2, 91, 99, 75],⟨areaIndex (2,5,8),true,(23063/200000)⟩⟩, .regular ⟨.polynomial 14,[8, 91, 77, 4, 7, 93, 6],⟨areaIndex (0,7,9),true,(23687/250000)⟩⟩,
   .regular ⟨.polynomial 15,[103, 0, 83],⟨areaIndex (0,3,9),true,(70187/250000)⟩⟩, .regular ⟨.polynomial 5,[91, 2, 82],⟨areaIndex (2,4,5),true,(60263/200000)⟩⟩,
   .regular ⟨.polynomial 12,[0],⟨areaIndex (2,3,4),false,(139737/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[79, 84, 88, 90, 8, 7, 109],⟨areaIndex (0,2,8),true,(42897/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[80, 85, 89, 91, 107, 7, 101],⟨areaIndex (0,7,8),true,(64113/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[81, 86, 90, 92, 4, 7, 101],⟨areaIndex (0,8,9),true,(163783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[82, 87, 91, 93, 3, 73],⟨areaIndex (2,3,8),false,(602637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,2, false⟩,[69, 85, 90, 91, 12, 3, 112],⟨areaIndex (0,2,7),true,(13599/100000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 111, 102],⟨areaIndex (0,2,3),true,(32199/100000)⟩⟩, .regular ⟨.polynomial 8,[5, 108, 99],⟨areaIndex (0,2,4),true,(89397/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(89397/250000)⟩, ⟨areaIndex (0,2,3),true,(32199/100000)⟩, ⟨areaIndex (0,2,7),true,(13599/100000)⟩,
   ⟨areaIndex (2,3,8),false,(602637/1000000)⟩, ⟨areaIndex (0,8,9),true,(163783/1000000)⟩, ⟨areaIndex (0,7,8),true,(64113/500000)⟩,
   ⟨areaIndex (0,2,8),true,(42897/250000)⟩, ⟨areaIndex (2,3,4),false,(139737/200000)⟩, ⟨areaIndex (2,4,5),true,(60263/200000)⟩,
   ⟨areaIndex (0,3,9),true,(70187/250000)⟩, ⟨areaIndex (0,7,9),true,(23687/250000)⟩, ⟨areaIndex (2,5,8),true,(23063/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[109, 4, 89],⟨areaIndex (0,4,9),true,(349783/1000000)⟩⟩, .regular ⟨.polynomial 13,[106, 110, 96, 1, 104, 112, 88],⟨areaIndex (2,5,8),true,(57659/500000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 104, 90, 3, 6, 106, 5],⟨areaIndex (0,7,9),true,(94753/1000000)⟩⟩, .regular ⟨.polynomial 16,[108, 91, 98, 102, 1, 96, 6],⟨areaIndex (5,7,9),true,(4817/50000)⟩⟩,
   .regular ⟨.polynomial 15,[117, 1, 97],⟨areaIndex (0,3,9),true,(280753/1000000)⟩⟩, .regular ⟨.polynomial 17,[101, 98, 1],⟨areaIndex (3,5,9),true,(14117/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[92, 97, 101, 103, 1, 5, 112],⟨areaIndex (0,8,9),true,(81893/500000)⟩⟩, .regular ⟨.polynomial 10,[116, 0, 96],⟨areaIndex (0,4,9),true,(174893/500000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 0, 100, 119, 2, 117, 95],⟨areaIndex (5,8,9),true,(6239/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(6239/62500)⟩, ⟨areaIndex (0,4,9),true,(174893/500000)⟩, ⟨areaIndex (0,8,9),true,(81893/500000)⟩,
   ⟨areaIndex (3,5,9),true,(14117/50000)⟩, ⟨areaIndex (0,3,9),true,(280753/1000000)⟩, ⟨areaIndex (5,7,9),true,(4817/50000)⟩,
   ⟨areaIndex (0,7,9),true,(94753/1000000)⟩, ⟨areaIndex (2,5,8),true,(57659/500000)⟩, ⟨areaIndex (0,4,9),true,(349783/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(6239/62500)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RmpmpmpmStage0
