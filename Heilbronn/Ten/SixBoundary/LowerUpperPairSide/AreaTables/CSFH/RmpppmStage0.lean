module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,8,9),false,(24232024183/31400000000)⟩, ⟨areaIndex (1,8,9),false,(25470342433/31400000000)⟩,
   ⟨areaIndex (1,3,8),false,(162232369/200000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83193/200000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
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
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (24232024183/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (25470342433/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (162232369/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83193/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .six 1 3 2 4 5 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def terms1 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms2 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause2 : Clause := [(terms2.index facts).getD []]

theorem clause2_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause2).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms2 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms2,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation3 : Relation := .fan (0,1,3) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,3,4) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (2,3,4) 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .fan (2,8,9) 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 7 0 2 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 4 8 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,4,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (4,5,7) 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 0 2 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 2 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   clause1_holds S hs,
   clause2_holds S hs,
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[22, 32, 13, 37, 21, 33, 5],⟨areaIndex (2,5,7),true,(101283/1000000)⟩⟩, .regular ⟨.polynomial 1,[41],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 2,[24],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[9, 15, 41, 42, 49, 37, 36],⟨areaIndex (1,3,8),true,(36927/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[10, 16, 42, 43, 46, 25, 3],⟨areaIndex (2,7,8),true,(11749/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 20, 33, 37, 40, 28, 24],⟨areaIndex (2,7,9),true,(28581/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[8, 16, 33, 34, 40, 23, 22],⟨areaIndex (3,4,7),true,(4573/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 0, 28, 31, 54, 53, 52],⟨areaIndex (0,1,7),true,(118629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[5, 1, 29, 32, 44, 4, 37],⟨areaIndex (1,7,8),true,(119109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 19, 3, 4, 35, 26, 25],⟨areaIndex (3,4,7),true,(57707/500000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 51, 42],⟨areaIndex (0,1,3),true,(304629/1000000)⟩⟩, .regular ⟨.polynomial 4,[43, 41, 1],⟨areaIndex (1,3,4),true,(150707/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(150707/500000)⟩, ⟨areaIndex (0,1,3),true,(304629/1000000)⟩, ⟨areaIndex (3,4,7),true,(57707/500000)⟩,
   ⟨areaIndex (1,7,8),true,(119109/1000000)⟩, ⟨areaIndex (0,1,7),true,(118629/1000000)⟩, ⟨areaIndex (3,4,7),true,(4573/40000)⟩,
   ⟨areaIndex (2,7,9),true,(28581/250000)⟩, ⟨areaIndex (2,7,8),true,(11749/125000)⟩, ⟨areaIndex (1,3,8),true,(36927/125000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(101283/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 5,[36, 33, 2],⟨areaIndex (2,3,4),true,(150707/500000)⟩⟩, .regular ⟨.polynomial 6,[8, 7, 23],⟨areaIndex (2,8,9),true,(75329/250000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 45, 58, 2, 18],⟨areaIndex (0,1,4),true,(3567/31250)⟩⟩, .regular ⟨.polynomial 8,[37, 56, 55, 39, 13, 5, 23],⟨areaIndex (3,5,7),true,(9539/100000)⟩⟩,
   .regular ⟨.polynomial 9,[59, 28, 41, 55, 14, 33, 23],⟨areaIndex (2,4,8),true,(51457/500000)⟩⟩, .regular ⟨.polynomial 10,[0, 37, 29],⟨areaIndex (2,4,5),true,(144457/500000)⟩⟩,
   .regular ⟨.polynomial 2,[0],⟨areaIndex (2,3,4),false,(355543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 43, 60, 61, 58, 2, 36],⟨areaIndex (4,7,8),true,(3761/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[26, 32, 58, 59, 9, 8, 53],⟨areaIndex (1,3,8),true,(315529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[27, 33, 59, 60, 62, 11, 5],⟨areaIndex (3,7,8),true,(23993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[25, 0, 13, 54, 57, 45, 8],⟨areaIndex (2,7,9),true,(116883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[25, 33, 50, 14, 11, 40, 39],⟨areaIndex (3,4,7),true,(58447/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(58447/500000)⟩, ⟨areaIndex (2,7,9),true,(116883/1000000)⟩, ⟨areaIndex (3,7,8),true,(23993/250000)⟩,
   ⟨areaIndex (1,3,8),true,(315529/1000000)⟩, ⟨areaIndex (4,7,8),true,(3761/40000)⟩, ⟨areaIndex (2,3,4),false,(355543/500000)⟩,
   ⟨areaIndex (2,4,5),true,(144457/500000)⟩, ⟨areaIndex (2,4,8),true,(51457/500000)⟩, ⟨areaIndex (3,5,7),true,(9539/100000)⟩,
   ⟨areaIndex (0,1,4),true,(3567/31250)⟩, ⟨areaIndex (2,8,9),true,(75329/250000)⟩, ⟨areaIndex (2,3,4),true,(150707/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 0, 45, 48, 71, 13, 9],⟨areaIndex (0,1,7),true,(123443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[6, 1, 46, 49, 61, 4, 54],⟨areaIndex (1,7,8),true,(122103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[27, 36, 3, 21, 13, 43, 42],⟨areaIndex (3,4,7),true,(23623/200000)⟩⟩, .regular ⟨.polynomial 3,[2, 68, 59],⟨areaIndex (0,1,3),true,(309443/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 58, 1],⟨areaIndex (1,3,4),true,(60823/200000)⟩⟩, .regular ⟨.polynomial 5,[53, 50, 2],⟨areaIndex (2,3,4),true,(60823/200000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 7, 40],⟨areaIndex (2,8,9),true,(2431/8000)⟩⟩, .regular ⟨.polynomial 11,[43, 11, 42],⟨areaIndex (4,5,7),true,(11201/40000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 63, 76, 3, 36],⟨areaIndex (0,1,4),true,(23151/200000)⟩⟩, .regular ⟨.polynomial 0,[15, 65, 1, 70, 54, 66, 38],⟨areaIndex (2,5,7),true,(102421/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[16, 75, 74, 58, 32, 7, 42],⟨areaIndex (3,5,7),true,(97291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[41, 47, 73, 74, 7, 6, 68],⟨areaIndex (1,3,8),true,(318159/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(318159/1000000)⟩, ⟨areaIndex (3,5,7),true,(97291/1000000)⟩, ⟨areaIndex (2,5,7),true,(102421/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(23151/200000)⟩, ⟨areaIndex (4,5,7),true,(11201/40000)⟩, ⟨areaIndex (2,8,9),true,(2431/8000)⟩,
   ⟨areaIndex (2,3,4),true,(60823/200000)⟩, ⟨areaIndex (1,3,4),true,(60823/200000)⟩, ⟨areaIndex (0,1,3),true,(309443/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(23623/200000)⟩, ⟨areaIndex (1,7,8),true,(122103/1000000)⟩, ⟨areaIndex (0,1,7),true,(123443/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[42, 48, 74, 75, 78, 57, 2],⟨areaIndex (2,7,8),true,(94129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[43, 49, 75, 76, 78, 10, 2],⟨areaIndex (3,7,8),true,(24131/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[41, 0, 12, 70, 73, 61, 7],⟨areaIndex (2,7,9),true,(14647/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[20, 12, 60, 63, 86, 11, 6],⟨areaIndex (0,1,7),true,(124283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[21, 13, 61, 64, 76, 4, 69],⟨areaIndex (1,7,8),true,(122447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 51, 2, 4, 11, 58, 57],⟨areaIndex (3,4,7),true,(118441/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 83, 74],⟨areaIndex (0,1,3),true,(310283/1000000)⟩⟩, .regular ⟨.polynomial 4,[75, 73, 1],⟨areaIndex (1,3,4),true,(304441/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[68, 65, 2],⟨areaIndex (2,3,4),true,(304441/1000000)⟩⟩, .regular ⟨.polynomial 6,[8, 6, 55],⟨areaIndex (2,8,9),true,(60861/200000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 77, 90, 2, 50],⟨areaIndex (0,1,4),true,(58011/500000)⟩⟩, .regular ⟨.polynomial 8,[29, 88, 87, 71, 45, 5, 55],⟨areaIndex (3,5,7),true,(48697/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(48697/500000)⟩, ⟨areaIndex (0,1,4),true,(58011/500000)⟩, ⟨areaIndex (2,8,9),true,(60861/200000)⟩,
   ⟨areaIndex (2,3,4),true,(304441/1000000)⟩, ⟨areaIndex (1,3,4),true,(304441/1000000)⟩, ⟨areaIndex (0,1,3),true,(310283/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(118441/1000000)⟩, ⟨areaIndex (1,7,8),true,(122447/1000000)⟩, ⟨areaIndex (0,1,7),true,(124283/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(14647/125000)⟩, ⟨areaIndex (3,7,8),true,(24131/250000)⟩, ⟨areaIndex (2,7,8),true,(94129/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[54, 60, 86, 87, 5, 4, 81],⟨areaIndex (1,3,8),true,(79627/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[55, 61, 87, 88, 90, 7, 1],⟨areaIndex (3,7,8),true,(1509/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[53, 0, 9, 82, 85, 73, 4],⟨areaIndex (2,7,9),true,(58613/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[32, 9, 72, 75, 98, 8, 4],⟨areaIndex (0,1,7),true,(31107/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[33, 10, 73, 76, 88, 3, 81],⟨areaIndex (1,7,8),true,(122493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[54, 63, 2, 16, 8, 70, 69],⟨areaIndex (3,4,7),true,(1481/12500)⟩⟩,
   .regular ⟨.polynomial 3,[2, 95, 86],⟨areaIndex (0,1,3),true,(77607/250000)⟩⟩, .regular ⟨.polynomial 4,[87, 85, 1],⟨areaIndex (1,3,4),true,(1903/6250)⟩⟩,
   .regular ⟨.polynomial 5,[80, 77, 2],⟨areaIndex (2,3,4),true,(1903/6250)⟩⟩, .regular ⟨.polynomial 6,[20, 6, 67],⟨areaIndex (2,8,9),true,(60871/200000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 89, 102, 2, 62],⟨areaIndex (0,1,4),true,(58033/500000)⟩⟩, .regular ⟨.polynomial 8,[41, 100, 99, 83, 57, 5, 67],⟨areaIndex (3,5,7),true,(97407/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(97407/1000000)⟩, ⟨areaIndex (0,1,4),true,(58033/500000)⟩, ⟨areaIndex (2,8,9),true,(60871/200000)⟩,
   ⟨areaIndex (2,3,4),true,(1903/6250)⟩, ⟨areaIndex (1,3,4),true,(1903/6250)⟩, ⟨areaIndex (0,1,3),true,(77607/250000)⟩,
   ⟨areaIndex (3,4,7),true,(1481/12500)⟩, ⟨areaIndex (1,7,8),true,(122493/1000000)⟩, ⟨areaIndex (0,1,7),true,(31107/250000)⟩,
   ⟨areaIndex (2,7,9),true,(58613/500000)⟩, ⟨areaIndex (3,7,8),true,(1509/15625)⟩, ⟨areaIndex (1,3,8),true,(79627/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[66, 72, 98, 99, 5, 4, 93],⟨areaIndex (1,3,8),true,(63711/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[67, 73, 99, 100, 102, 7, 1],⟨areaIndex (3,7,8),true,(48291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[65, 0, 9, 94, 97, 85, 4],⟨areaIndex (2,7,9),true,(117231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[44, 9, 84, 87, 110, 8, 4],⟨areaIndex (0,1,7),true,(124453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[45, 10, 85, 88, 100, 3, 93],⟨areaIndex (1,7,8),true,(122499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[66, 75, 2, 28, 8, 82, 81],⟨areaIndex (3,4,7),true,(23697/200000)⟩⟩,
   .regular ⟨.polynomial 3,[2, 107, 98],⟨areaIndex (0,1,3),true,(310453/1000000)⟩⟩, .regular ⟨.polynomial 4,[99, 97, 1],⟨areaIndex (1,3,4),true,(60897/200000)⟩⟩,
   .regular ⟨.polynomial 5,[92, 89, 2],⟨areaIndex (2,3,4),true,(60897/200000)⟩⟩, .regular ⟨.polynomial 6,[32, 6, 79],⟨areaIndex (2,8,9),true,(7609/25000)⟩⟩,
   .regular ⟨.polynomial 12,[52, 3, 110, 107, 68, 2, 74],⟨areaIndex (0,2,4),true,(202583/1000000)⟩⟩, .regular ⟨.polynomial 2,[2],⟨areaIndex (2,4,5),false,(139103/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(139103/200000)⟩, ⟨areaIndex (0,2,4),true,(202583/1000000)⟩, ⟨areaIndex (2,8,9),true,(7609/25000)⟩,
   ⟨areaIndex (2,3,4),true,(60897/200000)⟩, ⟨areaIndex (1,3,4),true,(60897/200000)⟩, ⟨areaIndex (0,1,3),true,(310453/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(23697/200000)⟩, ⟨areaIndex (1,7,8),true,(122499/1000000)⟩, ⟨areaIndex (0,1,7),true,(124453/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(117231/1000000)⟩, ⟨areaIndex (3,7,8),true,(48291/500000)⟩, ⟨areaIndex (1,3,8),true,(63711/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[75, 10, 7, 104, 107, 95, 2],⟨areaIndex (2,7,9),true,(7327/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[54, 7, 94, 97, 1, 73],⟨areaIndex (4,5,7),false,(147493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[75, 84, 1, 37, 5, 91, 90],⟨areaIndex (3,4,7),true,(59243/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[1, 86, 55, 87, 4, 73, 117],⟨areaIndex (0,2,8),true,(139917/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[100, 97, 1],⟨areaIndex (2,3,4),true,(152243/500000)⟩⟩, .regular ⟨.polynomial 13,[75, 95, 117, 102, 5],⟨areaIndex (0,3,5),true,(204167/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 116, 96, 2, 103, 117, 6],⟨areaIndex (0,3,8),true,(115043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[60, 4, 100, 103, 77, 1, 119],⟨areaIndex (0,5,7),true,(226423/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(226423/1000000)⟩, ⟨areaIndex (0,3,8),true,(115043/1000000)⟩, ⟨areaIndex (0,3,5),true,(204167/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(152243/500000)⟩, ⟨areaIndex (0,2,8),true,(139917/1000000)⟩, ⟨areaIndex (3,4,7),true,(59243/500000)⟩,
   ⟨areaIndex (4,5,7),false,(147493/250000)⟩, ⟨areaIndex (2,7,9),true,(7327/62500)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(115043/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(226423/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppmStage0
