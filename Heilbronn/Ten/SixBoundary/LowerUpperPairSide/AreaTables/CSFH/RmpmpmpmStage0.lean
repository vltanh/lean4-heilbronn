module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(168467/200000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((249829/1000000),(907/1000)), ((119863/1000000),(807987/1000000)), ((21133/200000),(907/1000)), ((4883/20000),(907/1000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(5234489787859/6280000000000)⟩,
   ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5234489787859/6280000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 3 5 0 2 4 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .affine (0,2,4,8)

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (2,4,5,8)

def clause3 : Clause := [(relation3.index facts true).getD []]

def terms4 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause4 : Clause := [(terms4.index facts).getD []]

theorem clause4_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause4).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms4 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms4,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms5 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation6 : Relation := .fan (0,1,3) 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .fan (0,2,4) 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .fan (0,4,7) 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .fan (2,3,4) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,4,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,8,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 2 3 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   clause4_holds S hs,
   clause5_holds S hs,
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[27, 13, 23, 15, 0],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[46, 16, 22, 44, 40, 28, 1],⟨areaIndex (0,2,8),true,(125473/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[0, 41, 23],⟨areaIndex (0,2,4),true,(311473/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 2, 16],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩,
   .regular ⟨.polynomial 4,[22],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,1,9, true⟩,[13, 27, 45, 4, 14, 40, 8],⟨areaIndex (1,8,9),false,(783739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,3, true⟩,[11, 18, 43, 46, 16, 10, 38],⟨areaIndex (1,3,8),false,(788521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, true⟩,[12, 19, 44, 47, 14, 9],⟨areaIndex (2,8,9),false,(91001/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[1, 23, 39, 41, 43, 33, 28],⟨areaIndex (2,7,9),true,(114937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[3, 20, 39, 40, 43, 27, 26],⟨areaIndex (3,4,7),true,(115071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 0, 33, 37, 61, 60, 59],⟨areaIndex (0,1,7),true,(14909/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(14909/125000)⟩, ⟨areaIndex (3,4,7),true,(115071/1000000)⟩, ⟨areaIndex (2,7,9),true,(114937/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(91001/125000)⟩, ⟨areaIndex (1,3,8),false,(788521/1000000)⟩, ⟨areaIndex (1,8,9),false,(783739/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩,
   ⟨areaIndex (0,2,4),true,(311473/1000000)⟩, ⟨areaIndex (0,2,8),true,(125473/1000000)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 22, 2, 32, 40, 29, 28],⟨areaIndex (3,4,7),true,(2919/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[13, 26, 28, 30, 62, 61, 60],⟨areaIndex (0,1,8),true,(124639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[14, 27, 29, 31, 60, 11, 58],⟨areaIndex (0,2,8),true,(157407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[15, 28, 30, 32, 57, 55, 53],⟨areaIndex (0,7,8),true,(61309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[16, 29, 31, 33, 10, 11],⟨areaIndex (2,3,8),false,(301689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[17, 30, 32, 34, 44, 13],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩,
   .regular ⟨.polynomial 6,[6, 60, 50],⟨areaIndex (0,1,3),true,(38159/125000)⟩⟩, .regular ⟨.polynomial 7,[4, 58, 40],⟨areaIndex (0,2,4),true,(343407/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[59, 4, 32],⟨areaIndex (0,4,7),true,(154309/500000)⟩⟩, .regular ⟨.polynomial 9,[47, 43, 8],⟨areaIndex (2,3,4),true,(7569/25000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 4, 35],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩, .regular ⟨.polynomial 11,[43, 13, 33],⟨areaIndex (2,8,9),true,(300937/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(300937/1000000)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (2,3,4),true,(7569/25000)⟩,
   ⟨areaIndex (0,4,7),true,(154309/500000)⟩, ⟨areaIndex (0,2,4),true,(343407/1000000)⟩, ⟨areaIndex (0,1,3),true,(38159/125000)⟩,
   ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (2,3,8),false,(301689/500000)⟩, ⟨areaIndex (0,7,8),true,(61309/500000)⟩,
   ⟨areaIndex (0,2,8),true,(157407/1000000)⟩, ⟨areaIndex (0,1,8),true,(124639/1000000)⟩, ⟨areaIndex (3,4,7),true,(2919/25000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 0,[51, 37, 1, 39, 24],⟨areaIndex (2,5,8),true,(28481/250000)⟩⟩, .regular ⟨.polynomial 12,[5, 57, 47, 6, 4, 60, 28],⟨areaIndex (0,2,7),true,(1991/20000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 68, 52],⟨areaIndex (0,2,3),true,(5711/20000)⟩⟩, .regular ⟨.polynomial 3,[48, 2, 40],⟨areaIndex (2,4,5),true,(74981/250000)⟩⟩,
   .regular ⟨.polynomial 5,[0],⟨areaIndex (2,3,4),false,(175019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[21, 43, 59, 61, 63, 53, 5],⟨areaIndex (2,7,9),true,(29381/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 44, 50, 56, 80, 11, 16],⟨areaIndex (0,1,7),true,(65297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[22, 41, 1, 51, 9, 48, 47],⟨areaIndex (3,4,7),true,(23959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[32, 45, 47, 49, 13, 80, 79],⟨areaIndex (0,1,8),true,(128823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[33, 46, 48, 50, 6, 13, 77],⟨areaIndex (0,2,8),true,(32707/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[34, 47, 49, 51, 76, 13, 72],⟨areaIndex (0,7,8),true,(63667/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[35, 48, 50, 52, 6, 30],⟨areaIndex (2,3,8),false,(602859/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(602859/1000000)⟩, ⟨areaIndex (0,7,8),true,(63667/500000)⟩, ⟨areaIndex (0,2,8),true,(32707/200000)⟩,
   ⟨areaIndex (0,1,8),true,(128823/1000000)⟩, ⟨areaIndex (3,4,7),true,(23959/200000)⟩, ⟨areaIndex (0,1,7),true,(65297/500000)⟩,
   ⟨areaIndex (2,7,9),true,(29381/250000)⟩, ⟨areaIndex (2,3,4),false,(175019/250000)⟩, ⟨areaIndex (2,4,5),true,(74981/250000)⟩,
   ⟨areaIndex (0,2,3),true,(5711/20000)⟩, ⟨areaIndex (0,2,7),true,(1991/20000)⟩, ⟨areaIndex (2,5,8),true,(28481/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 6,[5, 78, 68],⟨areaIndex (0,1,3),true,(158297/500000)⟩⟩, .regular ⟨.polynomial 7,[3, 76, 58],⟨areaIndex (0,2,4),true,(69907/200000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 3, 50],⟨areaIndex (0,4,7),true,(156667/500000)⟩⟩, .regular ⟨.polynomial 9,[65, 61, 7],⟨areaIndex (2,3,4),true,(61159/200000)⟩⟩,
   .regular ⟨.polynomial 11,[60, 10, 50],⟨areaIndex (2,8,9),true,(75881/250000)⟩⟩, .regular ⟨.polynomial 14,[68, 80, 56, 3, 66, 82, 46],⟨areaIndex (2,5,8),true,(28609/250000)⟩⟩,
   .regular ⟨.polynomial 12,[4, 74, 64, 5, 3, 77, 45],⟨areaIndex (0,2,7),true,(20371/200000)⟩⟩, .regular ⟨.polynomial 13,[0, 85, 69],⟨areaIndex (0,2,3),true,(57571/200000)⟩⟩,
   .regular ⟨.polynomial 3,[65, 2, 57],⟨areaIndex (2,4,5),true,(75109/250000)⟩⟩, .regular ⟨.polynomial 5,[5],⟨areaIndex (2,4,5),false,(138841/200000)⟩⟩,
   .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(174891/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[39, 61, 77, 79, 81, 71, 6],⟨areaIndex (2,7,9),true,(117829/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(117829/1000000)⟩, ⟨areaIndex (2,3,4),false,(174891/250000)⟩, ⟨areaIndex (2,4,5),false,(138841/200000)⟩,
   ⟨areaIndex (2,4,5),true,(75109/250000)⟩, ⟨areaIndex (0,2,3),true,(57571/200000)⟩, ⟨areaIndex (0,2,7),true,(20371/200000)⟩,
   ⟨areaIndex (2,5,8),true,(28609/250000)⟩, ⟨areaIndex (2,8,9),true,(75881/250000)⟩, ⟨areaIndex (2,3,4),true,(61159/200000)⟩,
   ⟨areaIndex (0,4,7),true,(156667/500000)⟩, ⟨areaIndex (0,2,4),true,(69907/200000)⟩, ⟨areaIndex (0,1,3),true,(158297/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 62, 68, 74, 98, 11, 15],⟨areaIndex (0,1,7),true,(66509/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[3, 62, 7, 70, 3],⟨areaIndex (2,5,8),false,(101641/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[41, 60, 2, 70, 10, 67, 66],⟨areaIndex (3,4,7),true,(120183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[51, 64, 66, 68, 14, 99, 98],⟨areaIndex (0,1,8),true,(209/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[52, 65, 67, 69, 8, 14, 96],⟨areaIndex (0,2,8),true,(82439/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[53, 66, 68, 70, 95, 14, 91],⟨areaIndex (0,7,8),true,(25617/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[54, 67, 69, 71, 7, 49],⟨areaIndex (2,3,8),false,(602777/1000000)⟩⟩, .regular ⟨.polynomial 6,[6, 97, 87],⟨areaIndex (0,1,3),true,(159509/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 95, 77],⟨areaIndex (0,2,4),true,(175439/500000)⟩⟩, .regular ⟨.polynomial 8,[96, 3, 69],⟨areaIndex (0,4,7),true,(62817/200000)⟩⟩,
   .regular ⟨.polynomial 9,[84, 80, 7],⟨areaIndex (2,3,4),true,(306183/1000000)⟩⟩, .regular ⟨.polynomial 11,[79, 11, 69],⟨areaIndex (2,8,9),true,(303829/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(303829/1000000)⟩, ⟨areaIndex (2,3,4),true,(306183/1000000)⟩, ⟨areaIndex (0,4,7),true,(62817/200000)⟩,
   ⟨areaIndex (0,2,4),true,(175439/500000)⟩, ⟨areaIndex (0,1,3),true,(159509/500000)⟩, ⟨areaIndex (2,3,8),false,(602777/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(25617/200000)⟩, ⟨areaIndex (0,2,8),true,(82439/500000)⟩, ⟨areaIndex (0,1,8),true,(209/1600)⟩,
   ⟨areaIndex (3,4,7),true,(120183/1000000)⟩, ⟨areaIndex (2,5,8),false,(101641/200000)⟩, ⟨areaIndex (0,1,7),true,(66509/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[104, 75, 97, 87, 10],⟨areaIndex (0,3,5),true,(93139/1000000)⟩⟩, .regular ⟨.polynomial 14,[88, 100, 76, 4, 86, 102, 66],⟨areaIndex (2,5,8),true,(114583/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 94, 84, 6, 4, 97, 65],⟨areaIndex (0,2,7),true,(4093/40000)⟩⟩, .regular ⟨.polynomial 13,[0, 105, 89],⟨areaIndex (0,2,3),true,(11533/40000)⟩⟩,
   .regular ⟨.polynomial 3,[85, 2, 77],⟨areaIndex (2,4,5),true,(300583/1000000)⟩⟩, .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(693817/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(699417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[59, 81, 97, 99, 101, 91, 7],⟨areaIndex (2,7,9),true,(23573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 82, 88, 94, 118, 12, 16],⟨areaIndex (0,1,7),true,(33419/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 83, 89, 95, 113, 8, 106],⟨areaIndex (0,5,7),true,(93021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 83, 8, 91, 4],⟨areaIndex (2,5,8),false,(507817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[62, 81, 3, 91, 12, 88, 87],⟨areaIndex (3,4,7),true,(120233/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(120233/1000000)⟩, ⟨areaIndex (2,5,8),false,(507817/1000000)⟩, ⟨areaIndex (0,5,7),true,(93021/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(33419/250000)⟩, ⟨areaIndex (2,7,9),true,(23573/200000)⟩, ⟨areaIndex (2,3,4),false,(699417/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(693817/1000000)⟩, ⟨areaIndex (2,4,5),true,(300583/1000000)⟩, ⟨areaIndex (0,2,3),true,(11533/40000)⟩,
   ⟨areaIndex (0,2,7),true,(4093/40000)⟩, ⟨areaIndex (2,5,8),true,(114583/1000000)⟩, ⟨areaIndex (0,3,5),true,(93139/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[72, 85, 87, 89, 16, 120, 119],⟨areaIndex (0,1,8),true,(131011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[73, 86, 88, 90, 9, 16, 117],⟨areaIndex (0,2,8),true,(82583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[74, 87, 89, 91, 116, 16, 4],⟨areaIndex (0,7,8),true,(8013/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[75, 88, 90, 92, 8, 70],⟨areaIndex (2,3,8),false,(301377/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 118, 108],⟨areaIndex (0,1,3),true,(79919/250000)⟩⟩, .regular ⟨.polynomial 7,[3, 116, 98],⟨areaIndex (0,2,4),true,(175583/500000)⟩⟩,
   .regular ⟨.polynomial 8,[117, 3, 90],⟨areaIndex (0,4,7),true,(9819/31250)⟩⟩, .regular ⟨.polynomial 9,[105, 101, 7],⟨areaIndex (2,3,4),true,(306233/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[100, 12, 90],⟨areaIndex (2,8,9),true,(60773/200000)⟩⟩, .regular ⟨.polynomial 15,[125, 96, 118, 108, 10],⟨areaIndex (0,3,5),true,(9321/100000)⟩⟩,
   .regular ⟨.polynomial 14,[109, 121, 97, 4, 107, 123, 87],⟨areaIndex (2,5,8),true,(22923/200000)⟩⟩, .regular ⟨.polynomial 12,[5, 115, 105, 6, 4, 118, 86],⟨areaIndex (0,2,7),true,(25609/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(25609/250000)⟩, ⟨areaIndex (2,5,8),true,(22923/200000)⟩, ⟨areaIndex (0,3,5),true,(9321/100000)⟩,
   ⟨areaIndex (2,8,9),true,(60773/200000)⟩, ⟨areaIndex (2,3,4),true,(306233/1000000)⟩, ⟨areaIndex (0,4,7),true,(9819/31250)⟩,
   ⟨areaIndex (0,2,4),true,(175583/500000)⟩, ⟨areaIndex (0,1,3),true,(79919/250000)⟩, ⟨areaIndex (2,3,8),false,(301377/500000)⟩,
   ⟨areaIndex (0,7,8),true,(8013/62500)⟩, ⟨areaIndex (0,2,8),true,(82583/500000)⟩, ⟨areaIndex (0,1,8),true,(131011/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[0, 126, 110],⟨areaIndex (0,2,3),true,(72109/250000)⟩⟩, .regular ⟨.polynomial 3,[106, 2, 98],⟨areaIndex (2,4,5),true,(60123/200000)⟩⟩,
   .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(693767/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(139877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[80, 102, 118, 120, 122, 112, 7],⟨areaIndex (2,7,9),true,(117869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 103, 109, 115, 139, 12, 16],⟨areaIndex (0,1,7),true,(133839/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 104, 110, 116, 134, 8, 127],⟨areaIndex (0,5,7),true,(11629/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 104, 8, 112, 4],⟨areaIndex (2,5,8),false,(507767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[83, 102, 3, 112, 12, 109, 108],⟨areaIndex (3,4,7),true,(120239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[93, 106, 108, 110, 16, 141, 140],⟨areaIndex (0,1,8),true,(32779/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[94, 107, 109, 111, 9, 16, 138],⟨areaIndex (0,2,8),true,(16523/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 108, 110, 112, 137, 16, 4],⟨areaIndex (0,7,8),true,(128229/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(128229/1000000)⟩, ⟨areaIndex (0,2,8),true,(16523/100000)⟩, ⟨areaIndex (0,1,8),true,(32779/250000)⟩,
   ⟨areaIndex (3,4,7),true,(120239/1000000)⟩, ⟨areaIndex (2,5,8),false,(507767/1000000)⟩, ⟨areaIndex (0,5,7),true,(11629/125000)⟩,
   ⟨areaIndex (0,1,7),true,(133839/1000000)⟩, ⟨areaIndex (2,7,9),true,(117869/1000000)⟩, ⟨areaIndex (2,3,4),false,(139877/200000)⟩,
   ⟨areaIndex (2,4,5),false,(693767/1000000)⟩, ⟨areaIndex (2,4,5),true,(60123/200000)⟩, ⟨areaIndex (0,2,3),true,(72109/250000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[96, 109, 111, 113, 8, 91],⟨areaIndex (2,3,8),false,(602749/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 139, 129],⟨areaIndex (0,1,3),true,(319839/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 137, 119],⟨areaIndex (0,2,4),true,(35123/100000)⟩⟩, .regular ⟨.polynomial 8,[138, 3, 111],⟨areaIndex (0,4,7),true,(314229/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[126, 122, 7],⟨areaIndex (2,3,4),true,(306239/1000000)⟩⟩, .regular ⟨.polynomial 11,[121, 12, 111],⟨areaIndex (2,8,9),true,(303869/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[146, 117, 139, 129, 10],⟨areaIndex (0,3,5),true,(93219/1000000)⟩⟩, .regular ⟨.polynomial 14,[130, 142, 118, 4, 128, 144, 108],⟨areaIndex (2,5,8),true,(57311/500000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 136, 126, 6, 4, 139, 107],⟨areaIndex (0,2,7),true,(51231/500000)⟩⟩, .regular ⟨.polynomial 13,[0, 147, 131],⟨areaIndex (0,2,3),true,(144231/500000)⟩⟩,
   .regular ⟨.polynomial 3,[127, 2, 119],⟨areaIndex (2,4,5),true,(150311/500000)⟩⟩, .regular ⟨.polynomial 5,[6],⟨areaIndex (2,4,5),false,(693761/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(693761/1000000)⟩, ⟨areaIndex (2,4,5),true,(150311/500000)⟩, ⟨areaIndex (0,2,3),true,(144231/500000)⟩,
   ⟨areaIndex (0,2,7),true,(51231/500000)⟩, ⟨areaIndex (2,5,8),true,(57311/500000)⟩, ⟨areaIndex (0,3,5),true,(93219/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(303869/1000000)⟩, ⟨areaIndex (2,3,4),true,(306239/1000000)⟩, ⟨areaIndex (0,4,7),true,(314229/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(35123/100000)⟩, ⟨areaIndex (0,1,3),true,(319839/1000000)⟩, ⟨areaIndex (2,3,8),false,(602749/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 5,[1],⟨areaIndex (2,3,4),false,(349689/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[101, 123, 139, 141, 143, 133, 7],⟨areaIndex (2,7,9),true,(11787/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 124, 130, 136, 160, 12, 16],⟨areaIndex (0,1,7),true,(3347/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[14, 125, 131, 137, 155, 8, 148],⟨areaIndex (0,5,7),true,(93033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[4, 125, 8, 133, 4],⟨areaIndex (2,5,8),false,(507761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[104, 123, 3, 133, 12, 130, 129],⟨areaIndex (3,4,7),true,(1503/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[114, 127, 129, 131, 16, 162, 161],⟨areaIndex (0,1,8),true,(65571/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[115, 128, 130, 132, 9, 16, 159],⟨areaIndex (0,2,8),true,(41311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[116, 129, 131, 133, 158, 16, 4],⟨areaIndex (0,7,8),true,(128233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[117, 130, 132, 134, 8, 112],⟨areaIndex (2,3,8),false,(150687/250000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 160, 150],⟨areaIndex (0,1,3),true,(7997/25000)⟩⟩, .regular ⟨.polynomial 7,[3, 158, 140],⟨areaIndex (0,2,4),true,(87811/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(87811/250000)⟩, ⟨areaIndex (0,1,3),true,(7997/25000)⟩, ⟨areaIndex (2,3,8),false,(150687/250000)⟩,
   ⟨areaIndex (0,7,8),true,(128233/1000000)⟩, ⟨areaIndex (0,2,8),true,(41311/250000)⟩, ⟨areaIndex (0,1,8),true,(65571/500000)⟩,
   ⟨areaIndex (3,4,7),true,(1503/12500)⟩, ⟨areaIndex (2,5,8),false,(507761/1000000)⟩, ⟨areaIndex (0,5,7),true,(93033/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3347/25000)⟩, ⟨areaIndex (2,7,9),true,(11787/100000)⟩, ⟨areaIndex (2,3,4),false,(349689/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[159, 3, 132],⟨areaIndex (0,4,7),true,(314233/1000000)⟩⟩, .regular ⟨.polynomial 9,[147, 143, 7],⟨areaIndex (2,3,4),true,(957/3125)⟩⟩,
   .regular ⟨.polynomial 15,[166, 137, 159, 149, 9],⟨areaIndex (0,3,5),true,(4661/50000)⟩⟩, .regular ⟨.polynomial 12,[3, 155, 145, 4, 2, 158, 126],⟨areaIndex (0,2,7),true,(25617/250000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 166, 150],⟨areaIndex (0,2,3),true,(72117/250000)⟩⟩, .regular ⟨.polynomial 5,[3],⟨areaIndex (2,4,5),false,(2168/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[8, 140, 146, 152, 176, 7, 11],⟨areaIndex (0,1,7),true,(133891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[127, 140, 142, 144, 2, 7, 171],⟨areaIndex (0,2,8),true,(165247/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 170, 160],⟨areaIndex (0,1,3),true,(319891/1000000)⟩⟩, .regular ⟨.polynomial 7,[1, 168, 150],⟨areaIndex (0,2,4),true,(351247/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[0, 162, 152, 1, 9, 165, 133],⟨areaIndex (0,2,7),true,(10247/100000)⟩⟩, .regular ⟨.polynomial 13,[0, 173, 157],⟨areaIndex (0,2,3),true,(28847/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(28847/100000)⟩, ⟨areaIndex (0,2,7),true,(10247/100000)⟩, ⟨areaIndex (0,2,4),true,(351247/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(319891/1000000)⟩, ⟨areaIndex (0,2,8),true,(165247/1000000)⟩, ⟨areaIndex (0,1,7),true,(133891/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(2168/3125)⟩, ⟨areaIndex (0,2,3),true,(72117/250000)⟩, ⟨areaIndex (0,2,7),true,(25617/250000)⟩,
   ⟨areaIndex (0,3,5),true,(4661/50000)⟩, ⟨areaIndex (2,3,4),true,(957/3125)⟩, ⟨areaIndex (0,4,7),true,(314233/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[132, 145, 147, 149, 0, 2, 176],⟨areaIndex (0,2,8),true,(2582/15625)⟩⟩, .regular ⟨.polynomial 7,[0, 172, 154],⟨areaIndex (0,2,4),true,(21953/62500)⟩⟩,
   .regular ⟨.polynomial 16,[11, 155, 149, 0, 171, 12, 8],⟨areaIndex (0,3,8),true,(50317/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(50317/500000)⟩, ⟨areaIndex (0,2,4),true,(21953/62500)⟩, ⟨areaIndex (0,2,8),true,(2582/15625)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(50317/500000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmpmStage0
