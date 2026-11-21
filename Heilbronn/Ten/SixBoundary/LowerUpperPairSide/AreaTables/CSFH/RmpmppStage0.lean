module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((21133/200000),(907/1000)), ((119863/1000000),(448587/500000)), ((21133/200000),(907/1000)), ((119863/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 4 2 5 7 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 5 7 0 2 4 8

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,2,4,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,3,4,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (4,5,7,8)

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

def relation13 : Relation := .fan (0,3,4) 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .fan (2,8,9) 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation18 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hs,
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 33, 15],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 29, 15],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 34, 30],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 18, 16],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[20, 15, 19, 16, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 4,[34, 19, 33, 21, 8],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 20, 34, 24, 4],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 35, 13, 42, 18, 36, 6],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[43, 14, 22, 35, 36, 3, 4],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 8,[12, 0, 37],⟨areaIndex (2,4,8),false,(644417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 38, 3],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 26, 6],⟨areaIndex (4,5,7),false,(341677/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(341677/500000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(644417/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 19, 18],⟨areaIndex (4,5,7),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 12,[29],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,3, true⟩,[17, 28, 42, 5, 18, 39, 15],⟨areaIndex (1,3,8),false,(49111/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[18, 29, 43, 6, 4, 35],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 24, 37, 38, 39, 33, 26],⟨areaIndex (2,7,9),true,(115013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[7, 24, 28, 32, 52, 8],⟨areaIndex (0,2,7),true,(378/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 24, 25, 12, 53, 52, 0],⟨areaIndex (0,2,8),true,(178991/1000000)⟩⟩, .regular ⟨.polynomial 0,[22, 1, 34],⟨areaIndex (0,4,7),false,(667617/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[23, 1, 48],⟨areaIndex (2,4,8),false,(304793/500000)⟩⟩, .regular ⟨.polynomial 13,[51, 49, 5],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 5, 27],⟨areaIndex (2,8,9),true,(301013/1000000)⟩⟩, .regular ⟨.polynomial 15,[58, 34, 4, 38, 2],⟨areaIndex (0,2,7),true,(26637/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(26637/200000)⟩, ⟨areaIndex (2,8,9),true,(301013/1000000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩,
   ⟨areaIndex (2,4,8),false,(304793/500000)⟩, ⟨areaIndex (0,4,7),false,(667617/1000000)⟩, ⟨areaIndex (0,2,8),true,(178991/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(378/3125)⟩, ⟨areaIndex (2,7,9),true,(115013/1000000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩,
   ⟨areaIndex (1,3,8),false,(49111/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (4,5,7),true,(72161/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 3,[40, 35, 39, 16, 3],⟨areaIndex (2,5,7),true,(124077/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 39, 53, 45, 28],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 54, 32, 61, 37, 55, 6],⟨areaIndex (2,5,8),true,(63457/500000)⟩⟩, .regular ⟨.polynomial 9,[57, 55, 1],⟨areaIndex (0,3,4),true,(14507/50000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 43, 3],⟨areaIndex (4,5,7),false,(1329/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[32, 43, 57, 10, 1, 49],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 38, 51, 52, 53, 47, 7],⟨areaIndex (2,7,9),true,(117619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[31, 18, 6, 46, 34, 60],⟨areaIndex (0,4,7),false,(65469/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 38, 39, 26, 67, 66, 8],⟨areaIndex (0,2,8),true,(4583/25000)⟩⟩, .regular ⟨.polynomial 1,[36, 0, 61],⟨areaIndex (2,4,8),false,(605257/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[64, 62, 4],⟨areaIndex (0,3,4),true,(58063/200000)⟩⟩, .regular ⟨.polynomial 14,[46, 4, 40],⟨areaIndex (2,8,9),true,(303619/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(303619/1000000)⟩, ⟨areaIndex (0,3,4),true,(58063/200000)⟩, ⟨areaIndex (2,4,8),false,(605257/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(4583/25000)⟩, ⟨areaIndex (0,4,7),false,(65469/100000)⟩, ⟨areaIndex (2,7,9),true,(117619/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(20863/200000)⟩, ⟨areaIndex (4,5,7),false,(1329/2000)⟩, ⟨areaIndex (0,3,4),true,(14507/50000)⟩,
   ⟨areaIndex (2,5,8),true,(63457/500000)⟩, ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (2,5,7),true,(124077/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 15,[71, 47, 3, 51, 2],⟨areaIndex (0,2,7),true,(134803/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 48, 52, 10, 3],⟨areaIndex (2,5,7),true,(15767/125000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 52, 66, 58, 41],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 67, 45, 74, 50, 68, 7],⟨areaIndex (2,5,8),true,(8107/62500)⟩⟩,
   .regular ⟨.polynomial 9,[70, 68, 1],⟨areaIndex (0,3,4),true,(290371/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 56, 3],⟨areaIndex (4,5,7),false,(662441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[45, 56, 70, 9, 1, 62],⟨areaIndex (3,4,8),true,(26097/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[28, 51, 64, 65, 66, 60, 7],⟨areaIndex (2,7,9),true,(117927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[44, 31, 6, 59, 47, 73],⟨areaIndex (0,4,7),false,(652631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 51, 52, 39, 80, 79, 8],⟨areaIndex (0,2,8),true,(183851/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[49, 0, 74],⟨areaIndex (2,4,8),false,(302363/500000)⟩⟩, .regular ⟨.polynomial 13,[77, 75, 4],⟨areaIndex (0,3,4),true,(72597/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(72597/250000)⟩, ⟨areaIndex (2,4,8),false,(302363/500000)⟩, ⟨areaIndex (0,2,8),true,(183851/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(652631/1000000)⟩, ⟨areaIndex (2,7,9),true,(117927/1000000)⟩, ⟨areaIndex (3,4,8),true,(26097/250000)⟩,
   ⟨areaIndex (4,5,7),false,(662441/1000000)⟩, ⟨areaIndex (0,3,4),true,(290371/1000000)⟩, ⟨areaIndex (2,5,8),true,(8107/62500)⟩,
   ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (2,5,7),true,(15767/125000)⟩, ⟨areaIndex (0,2,7),true,(134803/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[59, 4, 53],⟨areaIndex (2,8,9),true,(303927/1000000)⟩⟩, .regular ⟨.polynomial 15,[84, 60, 3, 64, 2],⟨areaIndex (0,2,7),true,(135003/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[66, 61, 65, 10, 3],⟨areaIndex (2,5,7),true,(126677/1000000)⟩⟩, .regular ⟨.polynomial 16,[3, 65, 79, 71, 54],⟨areaIndex (3,4,8),true,(52197/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 80, 58, 87, 63, 81, 7],⟨areaIndex (2,5,8),true,(130199/1000000)⟩⟩, .regular ⟨.polynomial 9,[83, 81, 1],⟨areaIndex (0,3,4),true,(145197/500000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 69, 3],⟨areaIndex (4,5,7),false,(6619/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[58, 69, 83, 9, 1, 75],⟨areaIndex (3,4,8),true,(26099/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 64, 77, 78, 79, 73, 7],⟨areaIndex (2,7,9),true,(29491/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[57, 44, 6, 72, 60, 86],⟨areaIndex (0,4,7),false,(65209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[3, 64, 65, 52, 93, 92, 8],⟨areaIndex (0,2,8),true,(45989/250000)⟩⟩, .regular ⟨.polynomial 1,[62, 0, 87],⟨areaIndex (2,4,8),false,(604621/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(604621/1000000)⟩, ⟨areaIndex (0,2,8),true,(45989/250000)⟩, ⟨areaIndex (0,4,7),false,(65209/100000)⟩,
   ⟨areaIndex (2,7,9),true,(29491/250000)⟩, ⟨areaIndex (3,4,8),true,(26099/250000)⟩, ⟨areaIndex (4,5,7),false,(6619/10000)⟩,
   ⟨areaIndex (0,3,4),true,(145197/500000)⟩, ⟨areaIndex (2,5,8),true,(130199/1000000)⟩, ⟨areaIndex (3,4,8),true,(52197/500000)⟩,
   ⟨areaIndex (2,5,7),true,(126677/1000000)⟩, ⟨areaIndex (0,2,7),true,(135003/1000000)⟩, ⟨areaIndex (2,8,9),true,(303927/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 13,[90, 88, 4],⟨areaIndex (0,3,4),true,(72599/250000)⟩⟩, .regular ⟨.polynomial 14,[72, 4, 66],⟨areaIndex (2,8,9),true,(75991/250000)⟩⟩,
   .regular ⟨.polynomial 15,[97, 73, 3, 77, 2],⟨areaIndex (0,2,7),true,(135043/1000000)⟩⟩, .regular ⟨.polynomial 3,[79, 74, 78, 10, 3],⟨areaIndex (2,5,7),true,(63387/500000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 92, 70, 99, 75, 93, 6],⟨areaIndex (2,5,8),true,(1629/12500)⟩⟩, .regular ⟨.polynomial 10,[65, 80, 1],⟨areaIndex (4,5,7),false,(661803/1000000)⟩⟩,
   .support 17 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [4, 6] ⟨areaIndex (2,4,9),true,(15539/125000)⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[67, 54, 3, 82, 70, 96],⟨areaIndex (0,4,7),false,(651993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 74, 75, 62, 103, 102, 5],⟨areaIndex (0,2,8),true,(22997/125000)⟩⟩, .regular ⟨.polynomial 1,[72, 0, 97],⟨areaIndex (2,4,8),false,(604601/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[106, 3, 105, 93, 72],⟨areaIndex (1,2,4),true,(54829/500000)⟩⟩, .regular ⟨.polynomial 15,[106, 82, 2, 86, 1],⟨areaIndex (0,2,7),true,(2701/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(2701/20000)⟩, ⟨areaIndex (1,2,4),true,(54829/500000)⟩, ⟨areaIndex (2,4,8),false,(604601/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(22997/125000)⟩, ⟨areaIndex (0,4,7),false,(651993/1000000)⟩, ⟨areaIndex (2,4,9),true,(15539/125000)⟩,
   ⟨areaIndex (4,5,7),false,(661803/1000000)⟩, ⟨areaIndex (2,5,8),true,(1629/12500)⟩, ⟨areaIndex (2,5,7),true,(63387/500000)⟩,
   ⟨areaIndex (0,2,7),true,(135043/1000000)⟩, ⟨areaIndex (2,8,9),true,(75991/250000)⟩, ⟨areaIndex (0,3,4),true,(72599/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 3,[88, 83, 87, 7, 2],⟨areaIndex (2,5,7),true,(126797/1000000)⟩⟩, .regular ⟨.polynomial 10,[73, 88, 0],⟨areaIndex (4,5,7),false,(33089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 81, 100, 102, 110, 3, 98],⟨areaIndex (1,2,8),true,(5961/62500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 81, 82, 69, 110, 109, 3],⟨areaIndex (0,2,8),true,(9199/50000)⟩⟩,
   .regular ⟨.polynomial 1,[79, 0, 104],⟨areaIndex (2,4,8),false,(604597/1000000)⟩⟩, .regular ⟨.polynomial 15,[112, 88, 1, 92, 0],⟨areaIndex (0,2,7),true,(33763/250000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 109, 97],⟨areaIndex (0,2,3),true,(80263/250000)⟩⟩, .regular ⟨.polynomial 20,[0, 88, 18, 96, 65],⟨areaIndex (0,3,9),true,(23229/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(23229/125000)⟩, ⟨areaIndex (0,2,3),true,(80263/250000)⟩, ⟨areaIndex (0,2,7),true,(33763/250000)⟩,
   ⟨areaIndex (2,4,8),false,(604597/1000000)⟩, ⟨areaIndex (0,2,8),true,(9199/50000)⟩, ⟨areaIndex (1,2,8),true,(5961/62500)⟩,
   ⟨areaIndex (4,5,7),false,(33089/50000)⟩, ⟨areaIndex (2,5,7),true,(126797/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(23229/125000)⟩,
   ⟨areaIndex (1,2,8),true,(5961/62500)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmppStage0
