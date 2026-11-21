module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121299/1000000),(692393/1000000)), ((52917/500000),(589857/1000000)), ((93/250),(87253/100000)), ((41603/100000),(907/1000)), ((52917/500000),(87253/100000)), ((214453/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((158757/500000),(907/1000)), ((121299/1000000),(396223/500000)), ((52917/500000),(695331/1000000)), ((7721/62500),(34201/40000)), ((156737/200000),(1)), ((177419/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,8,9),false,(15290685683/20000000000)⟩,
   ⟨areaIndex (1,5,9),false,(76497038633/78500000000)⟩, ⟨areaIndex (1,3,5),false,(495078719/500000000)⟩, ⟨areaIndex (0,5,9),false,(878701/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(76669298353/100000000000)⟩, ⟨areaIndex (0,1,3),false,(818980441199/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (15290685683/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (76497038633/78500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495078719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (878701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (76669298353/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (818980441199/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,5,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 3 5 7 8 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 1 3 7 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 9 1 3 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 8 9 2 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,7,8,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (2,3,5) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,8,9) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 7 1 2 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (2,3,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 21, 16],⟨areaIndex (2,3,8),false,(194851/250000)⟩⟩, .regular ⟨.polynomial 1,[1, 19, 12],⟨areaIndex (2,5,7),false,(144863/200000)⟩⟩,
   .regular ⟨.polynomial 2,[2, 23, 12],⟨areaIndex (2,8,9),false,(144863/200000)⟩⟩, .regular ⟨.polynomial 3,[46, 23, 44, 35, 9],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 34, 43, 35, 12],⟨areaIndex (3,5,7),true,(110489/1000000)⟩⟩, .regular ⟨.polynomial 5,[47, 25, 40, 1, 8],⟨areaIndex (0,2,5),true,(48213/500000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 18, 27, 1, 4],⟨areaIndex (3,5,8),true,(51647/500000)⟩⟩, .regular ⟨.polynomial 7,[28, 18, 27, 19, 5],⟨areaIndex (5,8,9),true,(12631/125000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 31, 17, 33, 0, 32, 7],⟨areaIndex (5,7,9),true,(105963/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 29, 23, 5, 38, 31, 10],⟨areaIndex (1,7,9),true,(103891/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 42, 38, 33, 40, 30, 14],⟨areaIndex (2,7,9),true,(50883/500000)⟩⟩, .regular ⟨.polynomial 11,[36, 20, 33, 24, 35, 3, 8],⟨areaIndex (3,5,7),true,(8619/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(8619/62500)⟩, ⟨areaIndex (2,7,9),true,(50883/500000)⟩, ⟨areaIndex (1,7,9),true,(103891/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(105963/1000000)⟩, ⟨areaIndex (5,8,9),true,(12631/125000)⟩, ⟨areaIndex (3,5,8),true,(51647/500000)⟩,
   ⟨areaIndex (0,2,5),true,(48213/500000)⟩, ⟨areaIndex (3,5,7),true,(110489/1000000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩,
   ⟨areaIndex (2,8,9),false,(144863/200000)⟩, ⟨areaIndex (2,5,7),false,(144863/200000)⟩, ⟨areaIndex (2,3,8),false,(194851/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 1, 21],⟨areaIndex (2,8,9),true,(143883/500000)⟩⟩, .regular ⟨.polynomial 13,[30],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[18, 2, 42, 44, 46, 37, 34],⟨areaIndex (2,7,9),true,(18681/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,5, false⟩,[17, 24, 5, 41, 46, 8, 30],⟨areaIndex (3,5,7),true,(83753/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,5, false⟩,[2, 0, 38, 40, 2],⟨areaIndex (2,5,7),false,(323247/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[0, 29, 36, 38, 42, 1],⟨areaIndex (3,5,8),true,(12393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[1, 30, 37, 39, 38, 9],⟨areaIndex (5,8,9),true,(28769/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[19, 0, 6, 40, 19],⟨areaIndex (2,8,9),false,(702239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 29, 5, 39, 45, 2, 35],⟨areaIndex (3,5,7),true,(89587/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[1, 30, 6, 40, 41, 2],⟨areaIndex (5,7,9),true,(58199/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 46, 1],⟨areaIndex (2,5,7),false,(317413/500000)⟩⟩, .regular ⟨.polynomial 0,[9, 44, 5],⟨areaIndex (2,3,8),false,(69007/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(69007/100000)⟩, ⟨areaIndex (2,5,7),false,(317413/500000)⟩, ⟨areaIndex (5,7,9),true,(58199/500000)⟩,
   ⟨areaIndex (3,5,7),true,(89587/500000)⟩, ⟨areaIndex (2,8,9),false,(702239/1000000)⟩, ⟨areaIndex (5,8,9),true,(28769/250000)⟩,
   ⟨areaIndex (3,5,8),true,(12393/100000)⟩, ⟨areaIndex (2,5,7),false,(323247/500000)⟩, ⟨areaIndex (3,5,7),true,(83753/500000)⟩,
   ⟨areaIndex (2,7,9),true,(18681/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,8,9),true,(143883/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[43, 9, 33],⟨areaIndex (2,8,9),true,(41931/125000)⟩⟩, .regular ⟨.polynomial 3,[68, 45, 19, 57, 31],⟨areaIndex (1,2,5),true,(105921/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[47, 4, 46, 38, 3],⟨areaIndex (5,8,9),true,(371/3125)⟩⟩, .regular ⟨.polynomial 8,[39, 50, 36, 52, 0, 51, 3],⟨areaIndex (5,7,9),true,(61031/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 42, 48, 58, 60, 7, 31],⟨areaIndex (2,3,7),true,(93439/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 0, 8],⟨areaIndex (2,5,7),false,(634387/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [67, 0] ⟨areaIndex (0,2,5),true,(21197/200000)⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 43, 50, 52, 56, 10],⟨areaIndex (3,5,8),true,(25601/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 44, 51, 53, 52, 4],⟨areaIndex (5,8,9),true,(119633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[33, 0, 8, 54, 19, 56],⟨areaIndex (2,3,8),false,(685641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[34, 1, 9, 55, 34],⟨areaIndex (2,8,9),false,(348841/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 44, 20, 54, 60, 3, 50],⟨areaIndex (3,5,7),true,(18061/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(18061/100000)⟩, ⟨areaIndex (2,8,9),false,(348841/500000)⟩, ⟨areaIndex (2,3,8),false,(685641/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(119633/1000000)⟩, ⟨areaIndex (3,5,8),true,(25601/200000)⟩, ⟨areaIndex (0,2,5),true,(21197/200000)⟩,
   ⟨areaIndex (2,5,7),false,(634387/1000000)⟩, ⟨areaIndex (2,3,7),true,(93439/1000000)⟩, ⟨areaIndex (5,7,9),true,(61031/500000)⟩,
   ⟨areaIndex (5,8,9),true,(371/3125)⟩, ⟨areaIndex (1,2,5),true,(105921/1000000)⟩, ⟨areaIndex (2,8,9),true,(41931/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 14,[22, 7, 0],⟨areaIndex (2,5,7),false,(632951/1000000)⟩⟩, .regular ⟨.polynomial 3,[80, 57, 6, 69, 43],⟨areaIndex (1,2,5),true,(53601/500000)⟩⟩,
   .regular ⟨.polynomial 7,[59, 10, 58, 50, 1],⟨areaIndex (5,8,9),true,(3747/31250)⟩⟩, .regular ⟨.polynomial 8,[51, 62, 48, 64, 0, 10, 5],⟨areaIndex (5,7,9),true,(7693/62500)⟩⟩,
   .regular ⟨.polynomial 16,[2, 54, 60, 70, 72, 4, 43],⟨areaIndex (2,3,7),true,(93699/1000000)⟩⟩, .regular ⟨.polynomial 17,[27, 0, 5],⟨areaIndex (2,5,7),false,(632691/1000000)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [79, 0] ⟨areaIndex (0,2,5),true,(106447/1000000)⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 55, 62, 64, 68, 7],⟨areaIndex (3,5,8),true,(128559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 56, 63, 65, 64, 4],⟨areaIndex (5,8,9),true,(15013/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[45, 0, 20, 66, 31, 68],⟨areaIndex (2,3,8),false,(685171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[46, 1, 21, 67, 46],⟨areaIndex (2,8,9),false,(697211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 56, 32, 66, 72, 3, 62],⟨areaIndex (3,5,7),true,(45197/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(45197/250000)⟩, ⟨areaIndex (2,8,9),false,(697211/1000000)⟩, ⟨areaIndex (2,3,8),false,(685171/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(15013/125000)⟩, ⟨areaIndex (3,5,8),true,(128559/1000000)⟩, ⟨areaIndex (0,2,5),true,(106447/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(632691/1000000)⟩, ⟨areaIndex (2,3,7),true,(93699/1000000)⟩, ⟨areaIndex (5,7,9),true,(7693/62500)⟩,
   ⟨areaIndex (5,8,9),true,(3747/31250)⟩, ⟨areaIndex (1,2,5),true,(53601/500000)⟩, ⟨areaIndex (2,5,7),false,(632951/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[34, 7, 0],⟨areaIndex (2,5,7),false,(632513/1000000)⟩⟩, .regular ⟨.polynomial 3,[92, 69, 6, 81, 55],⟨areaIndex (1,2,5),true,(1676/15625)⟩⟩,
   .regular ⟨.polynomial 7,[71, 10, 70, 62, 1],⟨areaIndex (5,8,9),true,(60069/500000)⟩⟩, .regular ⟨.polynomial 8,[63, 74, 60, 76, 0, 10, 5],⟨areaIndex (5,7,9),true,(493/4000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 66, 72, 82, 84, 4, 55],⟨areaIndex (2,3,7),true,(46861/500000)⟩⟩, .regular ⟨.polynomial 17,[39, 0, 5],⟨areaIndex (2,5,7),false,(63249/100000)⟩⟩,
   .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [91, 0] ⟨areaIndex (0,2,5),true,(53251/500000)⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[1, 67, 74, 76, 80, 7],⟨areaIndex (3,5,8),true,(64313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 68, 75, 77, 76, 4],⟨areaIndex (5,8,9),true,(60083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,5, false⟩,[57, 5, 42, 79, 64, 62],⟨areaIndex (0,5,7),false,(719279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[58, 1, 33, 79, 44, 81],⟨areaIndex (2,3,8),false,(68511/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[59, 2, 34, 80, 59],⟨areaIndex (2,8,9),false,(697149/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(697149/1000000)⟩, ⟨areaIndex (2,3,8),false,(68511/100000)⟩, ⟨areaIndex (0,5,7),false,(719279/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(60083/500000)⟩, ⟨areaIndex (3,5,8),true,(64313/500000)⟩, ⟨areaIndex (0,2,5),true,(53251/500000)⟩,
   ⟨areaIndex (2,5,7),false,(63249/100000)⟩, ⟨areaIndex (2,3,7),true,(46861/500000)⟩, ⟨areaIndex (5,7,9),true,(493/4000)⟩,
   ⟨areaIndex (5,8,9),true,(60069/500000)⟩, ⟨areaIndex (1,2,5),true,(1676/15625)⟩, ⟨areaIndex (2,5,7),false,(632513/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 69, 45, 79, 85, 4, 75],⟨areaIndex (3,5,7),true,(18081/100000)⟩⟩, .regular ⟨.polynomial 14,[47, 8, 0],⟨areaIndex (2,5,7),false,(158117/250000)⟩⟩,
   .regular ⟨.polynomial 3,[105, 82, 7, 94, 68],⟨areaIndex (1,2,5),true,(107271/1000000)⟩⟩, .regular ⟨.polynomial 7,[84, 11, 83, 75, 1],⟨areaIndex (5,8,9),true,(12017/100000)⟩⟩,
   .regular ⟨.polynomial 8,[76, 87, 73, 89, 0, 11, 5],⟨areaIndex (5,7,9),true,(12327/100000)⟩⟩, .regular ⟨.polynomial 16,[2, 79, 85, 95, 97, 4, 68],⟨areaIndex (2,3,7),true,(23431/250000)⟩⟩,
   .regular ⟨.polynomial 17,[52, 0, 5],⟨areaIndex (2,5,7),false,(316233/500000)⟩⟩, .support 18 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [104, 0] ⟨areaIndex (0,2,5),true,(106509/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,1,2, false⟩,[10, 80, 102, 104, 111, 5, 101],⟨areaIndex (1,2,8),true,(18969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[2, 81, 88, 90, 94, 8],⟨areaIndex (3,5,8),true,(25727/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 82, 89, 91, 90, 5],⟨areaIndex (5,8,9),true,(60087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[71, 0, 46, 92, 57, 94],⟨areaIndex (2,3,8),false,(342551/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(342551/500000)⟩, ⟨areaIndex (5,8,9),true,(60087/500000)⟩, ⟨areaIndex (3,5,8),true,(25727/200000)⟩,
   ⟨areaIndex (1,2,8),true,(18969/200000)⟩, ⟨areaIndex (0,2,5),true,(106509/1000000)⟩, ⟨areaIndex (2,5,7),false,(316233/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23431/250000)⟩, ⟨areaIndex (5,7,9),true,(12327/100000)⟩, ⟨areaIndex (5,8,9),true,(12017/100000)⟩,
   ⟨areaIndex (1,2,5),true,(107271/1000000)⟩, ⟨areaIndex (2,5,7),false,(158117/250000)⟩, ⟨areaIndex (3,5,7),true,(18081/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[72, 1, 47, 93, 72],⟨areaIndex (2,8,9),false,(697141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 82, 58, 92, 98, 3, 88],⟨areaIndex (3,5,7),true,(180813/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 8, 0],⟨areaIndex (2,5,7),false,(632463/1000000)⟩⟩, .regular ⟨.polynomial 3,[118, 95, 7, 107, 81],⟨areaIndex (1,2,5),true,(13409/125000)⟩⟩,
   .regular ⟨.polynomial 6,[101, 88, 97, 2, 1],⟨areaIndex (3,5,8),true,(32159/250000)⟩⟩, .regular ⟨.polynomial 8,[89, 100, 86, 102, 6, 11, 5],⟨areaIndex (5,7,9),true,(15409/125000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 92, 98, 108, 110, 4, 81],⟨areaIndex (2,3,7),true,(3749/40000)⟩⟩, .regular ⟨.polynomial 19,[117, 115, 2],⟨areaIndex (0,3,5),true,(78659/250000)⟩⟩,
   .regular ⟨.polynomial 17,[66, 1, 6],⟨areaIndex (2,5,7),false,(316231/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[0, 93, 100, 102, 101, 3],⟨areaIndex (5,8,9),true,(4807/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,9, true⟩,[82, 0, 57, 103, 82],⟨areaIndex (2,8,9),false,(34857/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,5, false⟩,[0, 92, 68, 102, 108, 6, 98],⟨areaIndex (3,5,7),true,(90407/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(90407/500000)⟩, ⟨areaIndex (2,8,9),false,(34857/50000)⟩, ⟨areaIndex (5,8,9),true,(4807/40000)⟩,
   ⟨areaIndex (2,5,7),false,(316231/500000)⟩, ⟨areaIndex (0,3,5),true,(78659/250000)⟩, ⟨areaIndex (2,3,7),true,(3749/40000)⟩,
   ⟨areaIndex (5,7,9),true,(15409/125000)⟩, ⟨areaIndex (3,5,8),true,(32159/250000)⟩, ⟨areaIndex (1,2,5),true,(13409/125000)⟩,
   ⟨areaIndex (2,5,7),false,(632463/1000000)⟩, ⟨areaIndex (3,5,7),true,(180813/1000000)⟩, ⟨areaIndex (2,8,9),false,(697141/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(78659/250000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(18969/200000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(90407/500000)⟩, ⟨areaIndex (5,8,9),true,(4807/40000)⟩]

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
  have hsub : exported.all (state6.contains) = true := by decide +kernel
  intro e he
  exact hb7 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmpmStage0
