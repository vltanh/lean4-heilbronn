module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rpmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(116807/200000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(75584938217/100000000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83193/200000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (75584938217/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .six 0 3 2 4 5 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .six 4 7 0 2 3 5

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .affine (0,3,4,7)

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .affine (2,4,5,8)

def clause4 : Clause := [(relation4.index facts true).getD []]

def terms5 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause5 : Clause := [(terms5.index facts).getD []]

theorem clause5_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause5).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms5 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms5,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms6 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause6 : Clause := [(terms6.index facts).getD []]

theorem clause6_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause6).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms6 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms6,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms7 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause7 : Clause := [(terms7.index facts).getD []]

theorem clause7_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause7).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms7 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms7,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation8 : Relation := .fan (0,3,5) 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .fan (2,3,4) 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .fan (2,4,5) 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .fan (2,8,9) 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 8 0 2 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 2 3 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (0,4,5) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 8 0 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .fan (0,3,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (0,3,8) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   clause5_holds S hs,
   clause6_holds S hs,
   clause7_holds S hs,
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[27, 10, 24, 15, 0],⟨areaIndex (2,5,8),true,(13833/125000)⟩⟩, .regular ⟨.polynomial 1,[25, 36, 12, 41, 24, 37, 8],⟨areaIndex (2,5,7),true,(4273/31250)⟩⟩,
   .regular ⟨.polynomial 2,[42, 13, 38, 25, 41, 21, 3],⟨areaIndex (0,4,7),true,(102309/1000000)⟩⟩, .regular ⟨.polynomial 3,[38, 0, 22],⟨areaIndex (0,3,4),true,(288309/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 3, 14],⟨areaIndex (2,4,5),true,(37083/125000)⟩⟩, .regular ⟨.polynomial 5,[39],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 6,[26],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 7,[35],⟨areaIndex (2,4,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 7,[3],⟨areaIndex (2,3,4),false,(87917/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[14, 22, 40, 44, 46, 34, 30],⟨areaIndex (2,7,9),true,(23177/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[14, 20, 42, 43, 13, 12],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[15, 21, 43, 44, 49, 34, 9],⟨areaIndex (2,7,8),true,(49121/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(49121/500000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (2,7,9),true,(23177/200000)⟩,
   ⟨areaIndex (2,3,4),false,(87917/125000)⟩, ⟨areaIndex (2,4,5),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(37083/125000)⟩, ⟨areaIndex (0,3,4),true,(288309/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(102309/1000000)⟩, ⟨areaIndex (2,5,7),true,(4273/31250)⟩, ⟨areaIndex (2,5,8),true,(13833/125000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[1, 20, 42, 43, 8, 30, 29],⟨areaIndex (3,4,7),true,(116447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 36, 39, 7, 49, 47],⟨areaIndex (0,5,7),true,(279/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[6, 24, 13, 36, 54, 21, 20],⟨areaIndex (0,3,8),false,(366069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 25, 14, 37, 52, 18, 17],⟨areaIndex (0,8,9),false,(150923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[16, 26, 31, 34, 43, 11],⟨areaIndex (2,5,8),true,(28369/250000)⟩⟩, .regular ⟨.polynomial 8,[52, 3, 33],⟨areaIndex (0,3,5),true,(93/200)⟩⟩,
   .regular ⟨.polynomial 9,[44, 41, 5],⟨areaIndex (2,3,4),true,(302447/1000000)⟩⟩, .regular ⟨.polynomial 10,[41, 2, 29],⟨areaIndex (2,4,5),true,(74869/250000)⟩⟩,
   .regular ⟨.polynomial 11,[8, 10, 28],⟨areaIndex (2,8,9),true,(307127/1000000)⟩⟩, .regular ⟨.polynomial 12,[61, 1, 15, 2, 14],⟨areaIndex (0,2,4),true,(106287/500000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 32, 56, 37, 22],⟨areaIndex (0,5,8),true,(14809/125000)⟩⟩, .regular ⟨.polynomial 0,[50, 33, 3, 38, 23],⟨areaIndex (2,5,8),true,(28481/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28481/250000)⟩, ⟨areaIndex (0,5,8),true,(14809/125000)⟩, ⟨areaIndex (0,2,4),true,(106287/500000)⟩,
   ⟨areaIndex (2,8,9),true,(307127/1000000)⟩, ⟨areaIndex (2,4,5),true,(74869/250000)⟩, ⟨areaIndex (2,3,4),true,(302447/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93/200)⟩, ⟨areaIndex (2,5,8),true,(28369/250000)⟩, ⟨areaIndex (0,8,9),false,(150923/200000)⟩,
   ⟨areaIndex (0,3,8),false,(366069/500000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(116447/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[4, 59, 35, 64, 47, 6, 31],⟨areaIndex (2,5,7),true,(79679/500000)⟩⟩, .regular ⟨.polynomial 2,[65, 36, 7, 48, 19, 12, 18],⟨areaIndex (0,4,7),true,(97023/500000)⟩⟩,
   .regular ⟨.polynomial 14,[66, 36, 53, 59, 20, 44, 32],⟨areaIndex (2,4,8),true,(48869/500000)⟩⟩, .regular ⟨.polynomial 15,[67, 36, 9, 15, 21, 40, 20],⟨areaIndex (0,7,8),true,(16127/125000)⟩⟩,
   .regular ⟨.polynomial 3,[63, 2, 15],⟨areaIndex (0,3,4),true,(403493/1000000)⟩⟩, .regular ⟨.polynomial 16,[62, 6, 39],⟨areaIndex (0,4,5),true,(38059/125000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 6, 40],⟨areaIndex (2,4,5),true,(152331/500000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(38059/125000)⟩⟩,
   .regular ⟨.polynomial 7,[13],⟨areaIndex (2,4,5),false,(697553/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(347669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[40, 50, 20, 69, 74, 2],⟨areaIndex (0,2,7),true,(21017/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[20, 48, 7, 70, 72, 60, 14],⟨areaIndex (2,7,9),true,(120199/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(120199/1000000)⟩, ⟨areaIndex (0,2,7),true,(21017/200000)⟩, ⟨areaIndex (2,3,4),false,(347669/500000)⟩,
   ⟨areaIndex (2,4,5),false,(697553/1000000)⟩, ⟨areaIndex (0,2,5),true,(38059/125000)⟩, ⟨areaIndex (2,4,5),true,(152331/500000)⟩,
   ⟨areaIndex (0,4,5),true,(38059/125000)⟩, ⟨areaIndex (0,3,4),true,(403493/1000000)⟩, ⟨areaIndex (0,7,8),true,(16127/125000)⟩,
   ⟨areaIndex (2,4,8),true,(48869/500000)⟩, ⟨areaIndex (0,4,7),true,(97023/500000)⟩, ⟨areaIndex (2,5,7),true,(79679/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[40, 46, 13, 69, 1, 59, 11],⟨areaIndex (2,7,8),true,(51201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[21, 45, 67, 9, 8, 55, 54],⟨areaIndex (3,4,7),true,(26253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 61, 64, 6, 20, 8],⟨areaIndex (0,5,7),true,(162971/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[6, 49, 15, 12, 79, 46, 45],⟨areaIndex (0,3,8),false,(727017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 50, 16, 13, 77, 43, 42],⟨areaIndex (0,8,9),false,(187599/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[41, 51, 56, 59, 81, 19, 9],⟨areaIndex (0,2,8),true,(7187/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[42, 52, 57, 60, 24, 12],⟨areaIndex (0,5,8),true,(3829/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[43, 53, 58, 61, 9, 36],⟨areaIndex (2,3,8),false,(75263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[44, 54, 59, 62, 71, 13],⟨areaIndex (2,5,8),true,(459/4000)⟩⟩, .regular ⟨.polynomial 8,[80, 6, 61],⟨areaIndex (0,3,5),true,(255971/500000)⟩⟩,
   .regular ⟨.polynomial 17,[79, 3, 56],⟨areaIndex (0,4,5),true,(19283/62500)⟩⟩, .regular ⟨.polynomial 9,[73, 70, 9],⟨areaIndex (2,3,4),true,(63453/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(63453/200000)⟩, ⟨areaIndex (0,4,5),true,(19283/62500)⟩, ⟨areaIndex (0,3,5),true,(255971/500000)⟩,
   ⟨areaIndex (2,5,8),true,(459/4000)⟩, ⟨areaIndex (2,3,8),false,(75263/125000)⟩, ⟨areaIndex (0,5,8),true,(3829/31250)⟩,
   ⟨areaIndex (0,2,8),true,(7187/31250)⟩, ⟨areaIndex (0,8,9),false,(187599/250000)⟩, ⟨areaIndex (0,3,8),false,(727017/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(162971/500000)⟩, ⟨areaIndex (3,4,7),true,(26253/200000)⟩, ⟨areaIndex (2,7,8),true,(51201/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 10,[21, 3, 58],⟨areaIndex (2,4,5),true,(19093/62500)⟩⟩, .regular ⟨.polynomial 11,[12, 13, 57],⟨areaIndex (2,8,9),true,(315601/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[90, 1, 18, 2, 43],⟨areaIndex (0,2,4),true,(115717/500000)⟩⟩, .regular ⟨.polynomial 18,[91, 65, 5, 76, 44],⟨areaIndex (0,3,9),true,(47851/500000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 62, 5, 67, 52],⟨areaIndex (0,5,8),true,(130649/1000000)⟩⟩, .regular ⟨.polynomial 0,[80, 63, 4, 68, 53],⟨areaIndex (2,5,8),true,(57441/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 89, 65, 94, 77, 8, 61],⟨areaIndex (2,5,7),true,(4129/25000)⟩⟩, .regular ⟨.polynomial 19,[90, 5, 67, 13, 3, 18, 11],⟨areaIndex (0,7,9),true,(50273/500000)⟩⟩,
   .regular ⟨.polynomial 2,[96, 67, 10, 79, 24, 18, 49],⟨areaIndex (0,4,7),true,(26309/125000)⟩⟩, .regular ⟨.polynomial 14,[97, 67, 84, 90, 25, 75, 63],⟨areaIndex (2,4,8),true,(100429/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[98, 67, 12, 21, 26, 71, 51],⟨areaIndex (0,7,8),true,(141651/1000000)⟩⟩, .regular ⟨.polynomial 3,[94, 2, 21],⟨areaIndex (0,3,4),true,(434737/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(434737/1000000)⟩, ⟨areaIndex (0,7,8),true,(141651/1000000)⟩, ⟨areaIndex (2,4,8),true,(100429/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(26309/125000)⟩, ⟨areaIndex (0,7,9),true,(50273/500000)⟩, ⟨areaIndex (2,5,7),true,(4129/25000)⟩,
   ⟨areaIndex (2,5,8),true,(57441/500000)⟩, ⟨areaIndex (0,5,8),true,(130649/1000000)⟩, ⟨areaIndex (0,3,9),true,(47851/500000)⟩,
   ⟨areaIndex (0,2,4),true,(115717/500000)⟩, ⟨areaIndex (2,8,9),true,(315601/1000000)⟩, ⟨areaIndex (2,4,5),true,(19093/62500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 20,[95, 1, 73],⟨areaIndex (0,3,8),true,(327651/1000000)⟩⟩, .regular ⟨.polynomial 16,[94, 8, 71],⟨areaIndex (0,4,5),true,(316649/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 8, 72],⟨areaIndex (2,4,5),true,(308311/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(316649/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[16],⟨areaIndex (2,4,5),false,(136547/200000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(691689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[72, 82, 27, 101, 106, 2],⟨areaIndex (0,2,7),true,(118639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[27, 80, 8, 102, 104, 92, 17],⟨areaIndex (2,7,9),true,(4859/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[72, 78, 15, 101, 1, 91, 13],⟨areaIndex (2,7,8),true,(52361/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[28, 77, 13, 10, 9, 87, 86],⟨areaIndex (3,4,7),true,(135353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 93, 96, 6, 24, 8],⟨areaIndex (0,5,7),true,(171453/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 94, 97, 29, 10, 104],⟨areaIndex (0,7,8),true,(30271/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(30271/200000)⟩, ⟨areaIndex (0,5,7),true,(171453/500000)⟩, ⟨areaIndex (3,4,7),true,(135353/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52361/500000)⟩, ⟨areaIndex (2,7,9),true,(4859/40000)⟩, ⟨areaIndex (0,2,7),true,(118639/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(691689/1000000)⟩, ⟨areaIndex (2,4,5),false,(136547/200000)⟩, ⟨areaIndex (0,2,5),true,(316649/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(308311/1000000)⟩, ⟨areaIndex (0,4,5),true,(316649/1000000)⟩, ⟨areaIndex (0,3,8),true,(327651/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 82, 18, 14, 112, 79, 78],⟨areaIndex (0,3,8),false,(14473/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 83, 19, 15, 110, 76, 75],⟨areaIndex (0,8,9),false,(37379/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[74, 84, 89, 92, 114, 23, 10],⟨areaIndex (0,2,8),true,(122017/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[75, 85, 90, 93, 29, 13],⟨areaIndex (0,5,8),true,(65971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[76, 86, 91, 94, 10, 69],⟨areaIndex (2,3,8),false,(601523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[77, 87, 92, 95, 104, 14],⟨areaIndex (2,5,8),true,(115331/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[113, 21, 8],⟨areaIndex (0,3,4),true,(17553/40000)⟩⟩, .regular ⟨.polynomial 8,[114, 8, 95],⟨areaIndex (0,3,5),true,(264453/500000)⟩⟩,
   .regular ⟨.polynomial 22,[115, 8, 93],⟨areaIndex (0,3,8),true,(67471/200000)⟩⟩, .regular ⟨.polynomial 17,[114, 5, 91],⟨areaIndex (0,4,5),true,(158971/500000)⟩⟩,
   .regular ⟨.polynomial 9,[108, 105, 12],⟨areaIndex (2,3,4),true,(321353/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 5, 93],⟨areaIndex (2,4,5),true,(7719/25000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(7719/25000)⟩, ⟨areaIndex (2,3,4),true,(321353/1000000)⟩, ⟨areaIndex (0,4,5),true,(158971/500000)⟩,
   ⟨areaIndex (0,3,8),true,(67471/200000)⟩, ⟨areaIndex (0,3,5),true,(264453/500000)⟩, ⟨areaIndex (0,3,4),true,(17553/40000)⟩,
   ⟨areaIndex (2,5,8),true,(115331/1000000)⟩, ⟨areaIndex (2,3,8),false,(601523/1000000)⟩, ⟨areaIndex (0,5,8),true,(65971/500000)⟩,
   ⟨areaIndex (0,2,8),true,(122017/500000)⟩, ⟨areaIndex (0,8,9),false,(37379/50000)⟩, ⟨areaIndex (0,3,8),false,(14473/20000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[15, 16, 92],⟨areaIndex (2,8,9),true,(319197/1000000)⟩⟩, .regular ⟨.polynomial 23,[125, 3, 21, 6, 91],⟨areaIndex (0,2,4),true,(240967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[126, 100, 6, 111, 79],⟨areaIndex (0,3,9),true,(97891/1000000)⟩⟩, .regular ⟨.polynomial 24,[114, 104, 112, 107, 21],⟨areaIndex (3,5,9),true,(292/3125)⟩⟩,
   .regular ⟨.polynomial 13,[8, 98, 6, 103, 88],⟨areaIndex (0,5,8),true,(134849/1000000)⟩⟩, .regular ⟨.polynomial 0,[116, 99, 5, 104, 89],⟨areaIndex (2,5,8),true,(115403/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 125, 101, 130, 113, 10, 97],⟨areaIndex (2,5,7),true,(167377/1000000)⟩⟩, .regular ⟨.polynomial 19,[126, 6, 103, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(52061/500000)⟩⟩,
   .regular ⟨.polynomial 2,[132, 103, 12, 115, 28, 22, 85],⟨areaIndex (0,4,7),true,(216673/1000000)⟩⟩, .regular ⟨.polynomial 14,[133, 103, 120, 126, 29, 111, 99],⟨areaIndex (2,4,8),true,(25429/250000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 1, 24],⟨areaIndex (0,3,4),true,(222513/500000)⟩⟩, .regular ⟨.polynomial 16,[128, 6, 105],⟨areaIndex (0,4,5),true,(320849/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(320849/1000000)⟩, ⟨areaIndex (0,3,4),true,(222513/500000)⟩, ⟨areaIndex (2,4,8),true,(25429/250000)⟩,
   ⟨areaIndex (0,4,7),true,(216673/1000000)⟩, ⟨areaIndex (0,7,9),true,(52061/500000)⟩, ⟨areaIndex (2,5,7),true,(167377/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(115403/1000000)⟩, ⟨areaIndex (0,5,8),true,(134849/1000000)⟩, ⟨areaIndex (3,5,9),true,(292/3125)⟩,
   ⟨areaIndex (0,3,9),true,(97891/1000000)⟩, ⟨areaIndex (0,2,4),true,(240967/1000000)⟩, ⟨areaIndex (2,8,9),true,(319197/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 4,[2, 6, 106],⟨areaIndex (2,4,5),true,(310119/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(320849/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(678647/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(689881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[106, 116, 29, 135, 140, 2],⟨areaIndex (0,2,7),true,(30879/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 114, 29, 136, 138, 126, 16],⟨areaIndex (2,7,9),true,(122069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[106, 112, 13, 135, 1, 125, 11],⟨areaIndex (2,7,8),true,(26393/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 111, 11, 31, 8, 121, 120],⟨areaIndex (3,4,7),true,(17099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 127, 130, 6, 24, 8],⟨areaIndex (0,5,7),true,(10903/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 128, 131, 30, 24, 138],⟨areaIndex (0,7,8),true,(9743/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 116, 16, 12, 146, 113, 112],⟨areaIndex (0,3,8),false,(180671/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 117, 17, 13, 144, 110, 109],⟨areaIndex (0,8,9),false,(746781/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(746781/1000000)⟩, ⟨areaIndex (0,3,8),false,(180671/250000)⟩, ⟨areaIndex (0,7,8),true,(9743/62500)⟩,
   ⟨areaIndex (0,5,7),true,(10903/31250)⟩, ⟨areaIndex (3,4,7),true,(17099/125000)⟩, ⟨areaIndex (2,7,8),true,(26393/250000)⟩,
   ⟨areaIndex (2,7,9),true,(122069/1000000)⟩, ⟨areaIndex (0,2,7),true,(30879/250000)⟩, ⟨areaIndex (2,3,4),false,(689881/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(678647/1000000)⟩, ⟨areaIndex (0,2,5),true,(320849/1000000)⟩, ⟨areaIndex (2,4,5),true,(310119/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[108, 118, 123, 126, 148, 22, 10],⟨areaIndex (0,2,8),true,(246221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[109, 119, 124, 127, 29, 13],⟨areaIndex (0,5,8),true,(8457/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[110, 120, 125, 128, 10, 103],⟨areaIndex (2,3,8),false,(120247/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[111, 121, 126, 129, 138, 14],⟨areaIndex (2,5,8),true,(115619/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[147, 19, 8],⟨areaIndex (0,3,4),true,(89293/200000)⟩⟩, .regular ⟨.polynomial 8,[148, 8, 129],⟨areaIndex (0,3,5),true,(33431/62500)⟩⟩,
   .regular ⟨.polynomial 22,[149, 8, 127],⟨areaIndex (0,3,8),true,(5342/15625)⟩⟩, .regular ⟨.polynomial 17,[148, 5, 125],⟨areaIndex (0,4,5),true,(10041/31250)⟩⟩,
   .regular ⟨.polynomial 9,[142, 139, 12],⟨areaIndex (2,3,4),true,(40349/125000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 127],⟨areaIndex (2,4,5),true,(62067/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 16, 126],⟨areaIndex (2,8,9),true,(320641/1000000)⟩⟩, .regular ⟨.polynomial 23,[159, 3, 21, 6, 125],⟨areaIndex (0,2,4),true,(246727/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(246727/1000000)⟩, ⟨areaIndex (2,8,9),true,(320641/1000000)⟩, ⟨areaIndex (2,4,5),true,(62067/200000)⟩,
   ⟨areaIndex (2,3,4),true,(40349/125000)⟩, ⟨areaIndex (0,4,5),true,(10041/31250)⟩, ⟨areaIndex (0,3,8),true,(5342/15625)⟩,
   ⟨areaIndex (0,3,5),true,(33431/62500)⟩, ⟨areaIndex (0,3,4),true,(89293/200000)⟩, ⟨areaIndex (2,5,8),true,(115619/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(120247/200000)⟩, ⟨areaIndex (0,5,8),true,(8457/62500)⟩, ⟨areaIndex (0,2,8),true,(246221/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 18,[160, 32, 6, 145, 113],⟨areaIndex (0,3,9),true,(24701/250000)⟩⟩, .regular ⟨.polynomial 24,[148, 138, 146, 141, 21],⟨areaIndex (3,5,9),true,(18737/200000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 132, 6, 137, 122],⟨areaIndex (0,5,8),true,(6817/50000)⟩⟩, .regular ⟨.polynomial 0,[150, 133, 5, 138, 123],⟨areaIndex (2,5,8),true,(115653/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 159, 135, 164, 147, 10, 131],⟨areaIndex (2,5,7),true,(84103/500000)⟩⟩, .regular ⟨.polynomial 19,[160, 6, 137, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(13129/125000)⟩⟩,
   .regular ⟨.polynomial 2,[166, 137, 12, 149, 28, 22, 119],⟨areaIndex (0,4,7),true,(109437/500000)⟩⟩, .regular ⟨.polynomial 14,[167, 137, 154, 160, 29, 145, 133],⟨areaIndex (2,4,8),true,(1277/12500)⟩⟩,
   .regular ⟨.polynomial 3,[163, 1, 24],⟨areaIndex (0,3,4),true,(224333/500000)⟩⟩, .regular ⟨.polynomial 16,[162, 6, 139],⟨areaIndex (0,4,5),true,(16117/50000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 140],⟨areaIndex (2,4,5),true,(310813/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(16117/50000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(16117/50000)⟩, ⟨areaIndex (2,4,5),true,(310813/1000000)⟩, ⟨areaIndex (0,4,5),true,(16117/50000)⟩,
   ⟨areaIndex (0,3,4),true,(224333/500000)⟩, ⟨areaIndex (2,4,8),true,(1277/12500)⟩, ⟨areaIndex (0,4,7),true,(109437/500000)⟩,
   ⟨areaIndex (0,7,9),true,(13129/125000)⟩, ⟨areaIndex (2,5,7),true,(84103/500000)⟩, ⟨areaIndex (2,5,8),true,(115653/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(6817/50000)⟩, ⟨areaIndex (3,5,9),true,(18737/200000)⟩, ⟨areaIndex (0,3,9),true,(24701/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(84651/125000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(689187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[140, 150, 29, 169, 174, 2],⟨areaIndex (0,2,7),true,(125239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 148, 29, 170, 172, 160, 16],⟨areaIndex (2,7,9),true,(61147/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[140, 146, 13, 169, 1, 159, 11],⟨areaIndex (2,7,8),true,(52939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 145, 11, 31, 8, 155, 154],⟨areaIndex (3,4,7),true,(34323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 161, 164, 6, 24, 8],⟨areaIndex (0,5,7),true,(175511/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 162, 165, 30, 24, 172],⟨areaIndex (0,7,8),true,(39277/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 150, 16, 12, 180, 147, 146],⟨areaIndex (0,3,8),false,(722337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 151, 17, 13, 178, 144, 143],⟨areaIndex (0,8,9),false,(373249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[142, 152, 157, 160, 182, 22, 10],⟨areaIndex (0,2,8),true,(15461/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[143, 153, 158, 161, 29, 13],⟨areaIndex (0,5,8),true,(136503/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(136503/1000000)⟩, ⟨areaIndex (0,2,8),true,(15461/62500)⟩, ⟨areaIndex (0,8,9),false,(373249/500000)⟩,
   ⟨areaIndex (0,3,8),false,(722337/1000000)⟩, ⟨areaIndex (0,7,8),true,(39277/250000)⟩, ⟨areaIndex (0,5,7),true,(175511/500000)⟩,
   ⟨areaIndex (3,4,7),true,(34323/250000)⟩, ⟨areaIndex (2,7,8),true,(52939/500000)⟩, ⟨areaIndex (2,7,9),true,(61147/500000)⟩,
   ⟨areaIndex (0,2,7),true,(125239/1000000)⟩, ⟨areaIndex (2,3,4),false,(689187/1000000)⟩, ⟨areaIndex (2,4,5),false,(84651/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[144, 154, 159, 162, 10, 137],⟨areaIndex (2,3,8),false,(4809/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[145, 155, 160, 163, 172, 14],⟨areaIndex (2,5,8),true,(115729/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[181, 19, 8],⟨areaIndex (0,3,4),true,(224583/500000)⟩⟩, .regular ⟨.polynomial 8,[182, 8, 163],⟨areaIndex (0,3,5),true,(268511/500000)⟩⟩,
   .regular ⟨.polynomial 22,[183, 8, 161],⟨areaIndex (0,3,8),true,(85777/250000)⟩⟩, .regular ⟨.polynomial 17,[182, 5, 159],⟨areaIndex (0,4,5),true,(322503/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[176, 173, 12],⟨areaIndex (2,3,4),true,(80823/250000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 161],⟨areaIndex (2,4,5),true,(310889/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 16, 160],⟨areaIndex (2,8,9),true,(80293/250000)⟩⟩, .regular ⟨.polynomial 23,[193, 3, 21, 6, 159],⟨areaIndex (0,2,4),true,(15549/62500)⟩⟩,
   .regular ⟨.polynomial 18,[194, 32, 6, 179, 147],⟨areaIndex (0,3,9),true,(24789/250000)⟩⟩, .regular ⟨.polynomial 24,[182, 172, 180, 175, 21],⟨areaIndex (3,5,9),true,(93779/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(93779/1000000)⟩, ⟨areaIndex (0,3,9),true,(24789/250000)⟩, ⟨areaIndex (0,2,4),true,(15549/62500)⟩,
   ⟨areaIndex (2,8,9),true,(80293/250000)⟩, ⟨areaIndex (2,4,5),true,(310889/1000000)⟩, ⟨areaIndex (2,3,4),true,(80823/250000)⟩,
   ⟨areaIndex (0,4,5),true,(322503/1000000)⟩, ⟨areaIndex (0,3,8),true,(85777/250000)⟩, ⟨areaIndex (0,3,5),true,(268511/500000)⟩,
   ⟨areaIndex (0,3,4),true,(224583/500000)⟩, ⟨areaIndex (2,5,8),true,(115729/1000000)⟩, ⟨areaIndex (2,3,8),false,(4809/8000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[8, 166, 6, 171, 156],⟨areaIndex (0,5,8),true,(34217/250000)⟩⟩, .regular ⟨.polynomial 0,[184, 167, 5, 172, 157],⟨areaIndex (2,5,8),true,(57871/500000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 193, 169, 198, 181, 10, 165],⟨areaIndex (2,5,7),true,(168499/1000000)⟩⟩, .regular ⟨.polynomial 19,[194, 6, 171, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(6589/62500)⟩⟩,
   .regular ⟨.polynomial 2,[200, 171, 12, 183, 28, 22, 153],⟨areaIndex (0,4,7),true,(43931/200000)⟩⟩, .regular ⟨.polynomial 14,[201, 171, 188, 194, 29, 179, 167],⟨areaIndex (2,4,8),true,(102317/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[197, 1, 24],⟨areaIndex (0,3,4),true,(449947/1000000)⟩⟩, .regular ⟨.polynomial 16,[196, 6, 173],⟨areaIndex (0,4,5),true,(80717/250000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 174],⟨areaIndex (2,4,5),true,(311059/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(80717/250000)⟩⟩,
   .regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(169177/250000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(688941/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(688941/1000000)⟩, ⟨areaIndex (2,4,5),false,(169177/250000)⟩, ⟨areaIndex (0,2,5),true,(80717/250000)⟩,
   ⟨areaIndex (2,4,5),true,(311059/1000000)⟩, ⟨areaIndex (0,4,5),true,(80717/250000)⟩, ⟨areaIndex (0,3,4),true,(449947/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(102317/1000000)⟩, ⟨areaIndex (0,4,7),true,(43931/200000)⟩, ⟨areaIndex (0,7,9),true,(6589/62500)⟩,
   ⟨areaIndex (2,5,7),true,(168499/1000000)⟩, ⟨areaIndex (2,5,8),true,(57871/500000)⟩, ⟨areaIndex (0,5,8),true,(34217/250000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[174, 184, 29, 203, 208, 2],⟨areaIndex (0,2,7),true,(125851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 182, 29, 204, 206, 194, 16],⟨areaIndex (2,7,9),true,(15297/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[174, 180, 13, 203, 1, 193, 11],⟨areaIndex (2,7,8),true,(52993/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 179, 11, 31, 8, 189, 188],⟨areaIndex (3,4,7),true,(137469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 195, 198, 6, 24, 8],⟨areaIndex (0,5,7),true,(10993/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 196, 199, 30, 24, 206],⟨areaIndex (0,7,8),true,(31513/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 184, 16, 12, 214, 181, 180],⟨areaIndex (0,3,8),false,(722217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 185, 17, 13, 212, 178, 177],⟨areaIndex (0,8,9),false,(746399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[176, 186, 191, 194, 216, 22, 10],⟨areaIndex (0,2,8),true,(247787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[177, 187, 192, 195, 29, 13],⟨areaIndex (0,5,8),true,(68463/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[178, 188, 193, 196, 10, 171],⟨areaIndex (2,3,8),false,(300543/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[179, 189, 194, 197, 206, 14],⟨areaIndex (2,5,8),true,(115769/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115769/1000000)⟩, ⟨areaIndex (2,3,8),false,(300543/500000)⟩, ⟨areaIndex (0,5,8),true,(68463/500000)⟩,
   ⟨areaIndex (0,2,8),true,(247787/1000000)⟩, ⟨areaIndex (0,8,9),false,(746399/1000000)⟩, ⟨areaIndex (0,3,8),false,(722217/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(31513/200000)⟩, ⟨areaIndex (0,5,7),true,(10993/31250)⟩, ⟨areaIndex (3,4,7),true,(137469/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(52993/500000)⟩, ⟨areaIndex (2,7,9),true,(15297/125000)⟩, ⟨areaIndex (0,2,7),true,(125851/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 21,[215, 19, 8],⟨areaIndex (0,3,4),true,(112531/250000)⟩⟩, .regular ⟨.polynomial 8,[216, 8, 197],⟨areaIndex (0,3,5),true,(33611/62500)⟩⟩,
   .regular ⟨.polynomial 22,[217, 8, 195],⟨areaIndex (0,3,8),true,(68713/200000)⟩⟩, .regular ⟨.polynomial 17,[216, 5, 193],⟨areaIndex (0,4,5),true,(161463/500000)⟩⟩,
   .regular ⟨.polynomial 9,[210, 207, 12],⟨areaIndex (2,3,4),true,(323469/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 195],⟨areaIndex (2,4,5),true,(155543/500000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 16, 194],⟨areaIndex (2,8,9),true,(160681/500000)⟩⟩, .regular ⟨.polynomial 23,[227, 3, 21, 6, 193],⟨areaIndex (0,2,4),true,(49903/200000)⟩⟩,
   .regular ⟨.polynomial 18,[228, 32, 6, 213, 181],⟨areaIndex (0,3,9),true,(99283/1000000)⟩⟩, .regular ⟨.polynomial 24,[216, 206, 214, 209, 21],⟨areaIndex (3,5,9),true,(93813/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 200, 6, 205, 190],⟨areaIndex (0,5,8),true,(27411/200000)⟩⟩, .regular ⟨.polynomial 0,[218, 201, 5, 206, 191],⟨areaIndex (2,5,8),true,(115773/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(115773/1000000)⟩, ⟨areaIndex (0,5,8),true,(27411/200000)⟩, ⟨areaIndex (3,5,9),true,(93813/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(99283/1000000)⟩, ⟨areaIndex (0,2,4),true,(49903/200000)⟩, ⟨areaIndex (2,8,9),true,(160681/500000)⟩,
   ⟨areaIndex (2,4,5),true,(155543/500000)⟩, ⟨areaIndex (2,3,4),true,(323469/1000000)⟩, ⟨areaIndex (0,4,5),true,(161463/500000)⟩,
   ⟨areaIndex (0,3,8),true,(68713/200000)⟩, ⟨areaIndex (0,3,5),true,(33611/62500)⟩, ⟨areaIndex (0,3,4),true,(112531/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 1,[6, 227, 203, 232, 215, 10, 199],⟨areaIndex (2,5,7),true,(168603/1000000)⟩⟩, .regular ⟨.polynomial 19,[228, 6, 205, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(26391/250000)⟩⟩,
   .regular ⟨.polynomial 2,[234, 205, 12, 217, 28, 22, 187],⟨areaIndex (0,4,7),true,(54983/250000)⟩⟩, .regular ⟨.polynomial 14,[235, 205, 222, 228, 29, 213, 201],⟨areaIndex (2,4,8),true,(102373/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[231, 1, 24],⟨areaIndex (0,3,4),true,(450401/1000000)⟩⟩, .regular ⟨.polynomial 16,[230, 6, 207],⟨areaIndex (0,4,5),true,(64611/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 208],⟨areaIndex (2,4,5),true,(155573/500000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(64611/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(676531/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(344427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[208, 218, 29, 237, 242, 2],⟨areaIndex (0,2,7),true,(31517/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 216, 29, 238, 240, 228, 16],⟨areaIndex (2,7,9),true,(61203/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(61203/500000)⟩, ⟨areaIndex (0,2,7),true,(31517/250000)⟩, ⟨areaIndex (2,3,4),false,(344427/500000)⟩,
   ⟨areaIndex (2,4,5),false,(676531/1000000)⟩, ⟨areaIndex (0,2,5),true,(64611/200000)⟩, ⟨areaIndex (2,4,5),true,(155573/500000)⟩,
   ⟨areaIndex (0,4,5),true,(64611/200000)⟩, ⟨areaIndex (0,3,4),true,(450401/1000000)⟩, ⟨areaIndex (2,4,8),true,(102373/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(54983/250000)⟩, ⟨areaIndex (0,7,9),true,(26391/250000)⟩, ⟨areaIndex (2,5,7),true,(168603/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[208, 214, 13, 237, 1, 227, 11],⟨areaIndex (2,7,8),true,(4241/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 213, 11, 31, 8, 223, 222],⟨areaIndex (3,4,7),true,(137531/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 229, 232, 6, 24, 8],⟨areaIndex (0,5,7),true,(352043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 230, 233, 30, 24, 240],⟨areaIndex (0,7,8),true,(157731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 218, 16, 12, 248, 215, 214],⟨areaIndex (0,3,8),false,(361087/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 219, 17, 13, 246, 212, 211],⟨areaIndex (0,8,9),false,(186591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[210, 220, 225, 228, 250, 22, 10],⟨areaIndex (0,2,8),true,(123967/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[211, 221, 226, 229, 29, 13],⟨areaIndex (0,5,8),true,(34269/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[212, 222, 227, 230, 10, 205],⟨areaIndex (2,3,8),false,(37567/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[213, 223, 228, 231, 240, 14],⟨areaIndex (2,5,8),true,(57891/500000)⟩⟩,
   .regular ⟨.polynomial 21,[249, 19, 8],⟨areaIndex (0,3,4),true,(450463/1000000)⟩⟩, .regular ⟨.polynomial 8,[250, 8, 231],⟨areaIndex (0,3,5),true,(538043/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(538043/1000000)⟩, ⟨areaIndex (0,3,4),true,(450463/1000000)⟩, ⟨areaIndex (2,5,8),true,(57891/500000)⟩,
   ⟨areaIndex (2,3,8),false,(37567/62500)⟩, ⟨areaIndex (0,5,8),true,(34269/250000)⟩, ⟨areaIndex (0,2,8),true,(123967/500000)⟩,
   ⟨areaIndex (0,8,9),false,(186591/250000)⟩, ⟨areaIndex (0,3,8),false,(361087/500000)⟩, ⟨areaIndex (0,7,8),true,(157731/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(352043/1000000)⟩, ⟨areaIndex (3,4,7),true,(137531/1000000)⟩, ⟨areaIndex (2,7,8),true,(4241/40000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 22,[251, 8, 229],⟨areaIndex (0,3,8),true,(343731/1000000)⟩⟩, .regular ⟨.polynomial 17,[250, 5, 227],⟨areaIndex (0,4,5),true,(80769/250000)⟩⟩,
   .regular ⟨.polynomial 9,[244, 241, 12],⟨areaIndex (2,3,4),true,(323531/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 229],⟨areaIndex (2,4,5),true,(62231/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 16, 228],⟨areaIndex (2,8,9),true,(321431/1000000)⟩⟩, .regular ⟨.polynomial 23,[261, 3, 21, 6, 227],⟨areaIndex (0,2,4),true,(124887/500000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 32, 6, 247, 215],⟨areaIndex (0,3,9),true,(1552/15625)⟩⟩, .regular ⟨.polynomial 24,[250, 240, 248, 243, 21],⟨areaIndex (3,5,9),true,(3753/40000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 234, 6, 239, 224],⟨areaIndex (0,5,8),true,(68561/500000)⟩⟩, .regular ⟨.polynomial 0,[252, 235, 5, 240, 225],⟨areaIndex (2,5,8),true,(14473/125000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 261, 237, 266, 249, 10, 233],⟨areaIndex (2,5,7),true,(527/3125)⟩⟩, .regular ⟨.polynomial 19,[262, 6, 239, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(52807/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(52807/500000)⟩, ⟨areaIndex (2,5,7),true,(527/3125)⟩, ⟨areaIndex (2,5,8),true,(14473/125000)⟩,
   ⟨areaIndex (0,5,8),true,(68561/500000)⟩, ⟨areaIndex (3,5,9),true,(3753/40000)⟩, ⟨areaIndex (0,3,9),true,(1552/15625)⟩,
   ⟨areaIndex (0,2,4),true,(124887/500000)⟩, ⟨areaIndex (2,8,9),true,(321431/1000000)⟩, ⟨areaIndex (2,4,5),true,(62231/200000)⟩,
   ⟨areaIndex (2,3,4),true,(323531/1000000)⟩, ⟨areaIndex (0,4,5),true,(80769/250000)⟩, ⟨areaIndex (0,3,8),true,(343731/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[268, 239, 12, 251, 28, 22, 221],⟨areaIndex (0,4,7),true,(22003/100000)⟩⟩, .regular ⟨.polynomial 14,[269, 239, 256, 262, 29, 247, 235],⟨areaIndex (2,4,8),true,(102393/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[265, 1, 24],⟨areaIndex (0,3,4),true,(450561/1000000)⟩⟩, .regular ⟨.polynomial 16,[264, 6, 241],⟨areaIndex (0,4,5),true,(161561/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 242],⟨areaIndex (2,4,5),true,(311177/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(161561/500000)⟩⟩,
   .regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(676469/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(688823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[242, 252, 29, 271, 276, 2],⟨areaIndex (0,2,7),true,(1971/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 250, 29, 272, 274, 262, 16],⟨areaIndex (2,7,9),true,(7651/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[242, 248, 13, 271, 1, 261, 11],⟨areaIndex (2,7,8),true,(53019/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 247, 11, 31, 8, 257, 256],⟨areaIndex (3,4,7),true,(137553/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(137553/1000000)⟩, ⟨areaIndex (2,7,8),true,(53019/500000)⟩, ⟨areaIndex (2,7,9),true,(7651/62500)⟩,
   ⟨areaIndex (0,2,7),true,(1971/15625)⟩, ⟨areaIndex (2,3,4),false,(688823/1000000)⟩, ⟨areaIndex (2,4,5),false,(676469/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(161561/500000)⟩, ⟨areaIndex (2,4,5),true,(311177/1000000)⟩, ⟨areaIndex (0,4,5),true,(161561/500000)⟩,
   ⟨areaIndex (0,3,4),true,(450561/1000000)⟩, ⟨areaIndex (2,4,8),true,(102393/1000000)⟩, ⟨areaIndex (0,4,7),true,(22003/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 263, 266, 6, 24, 8],⟨areaIndex (0,5,7),true,(352139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 264, 267, 30, 24, 274],⟨areaIndex (0,7,8),true,(157791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,3, true⟩,[7, 252, 16, 12, 282, 249, 248],⟨areaIndex (0,3,8),false,(722159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[8, 253, 17, 13, 280, 246, 245],⟨areaIndex (0,8,9),false,(46647/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[244, 254, 259, 262, 284, 22, 10],⟨areaIndex (0,2,8),true,(123993/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[245, 255, 260, 263, 29, 13],⟨areaIndex (0,5,8),true,(137129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[246, 256, 261, 264, 10, 239],⟨areaIndex (2,3,8),false,(601067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[247, 257, 262, 265, 274, 14],⟨areaIndex (2,5,8),true,(115787/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[283, 19, 8],⟨areaIndex (0,3,4),true,(450583/1000000)⟩⟩, .regular ⟨.polynomial 8,[284, 8, 265],⟨areaIndex (0,3,5),true,(538139/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[285, 8, 263],⟨areaIndex (0,3,8),true,(343791/1000000)⟩⟩, .regular ⟨.polynomial 17,[284, 5, 261],⟨areaIndex (0,4,5),true,(323129/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(323129/1000000)⟩, ⟨areaIndex (0,3,8),true,(343791/1000000)⟩, ⟨areaIndex (0,3,5),true,(538139/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(450583/1000000)⟩, ⟨areaIndex (2,5,8),true,(115787/1000000)⟩, ⟨areaIndex (2,3,8),false,(601067/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(137129/1000000)⟩, ⟨areaIndex (0,2,8),true,(123993/500000)⟩, ⟨areaIndex (0,8,9),false,(46647/62500)⟩,
   ⟨areaIndex (0,3,8),false,(722159/1000000)⟩, ⟨areaIndex (0,7,8),true,(157791/1000000)⟩, ⟨areaIndex (0,5,7),true,(352139/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 9,[278, 275, 12],⟨areaIndex (2,3,4),true,(323553/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 5, 263],⟨areaIndex (2,4,5),true,(15559/50000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 16, 262],⟨areaIndex (2,8,9),true,(160727/500000)⟩⟩, .regular ⟨.polynomial 23,[295, 3, 21, 6, 261],⟨areaIndex (0,2,4),true,(124933/500000)⟩⟩,
   .regular ⟨.polynomial 18,[296, 32, 6, 281, 249],⟨areaIndex (0,3,9),true,(19869/200000)⟩⟩, .regular ⟨.polynomial 24,[284, 274, 282, 277, 21],⟨areaIndex (3,5,9),true,(93829/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 268, 6, 273, 258],⟨areaIndex (0,5,8),true,(27429/200000)⟩⟩, .regular ⟨.polynomial 0,[286, 269, 5, 274, 259],⟨areaIndex (2,5,8),true,(28947/250000)⟩⟩,
   .regular ⟨.polynomial 1,[6, 295, 271, 300, 283, 10, 267],⟨areaIndex (2,5,7),true,(168653/1000000)⟩⟩, .regular ⟨.polynomial 19,[296, 6, 273, 16, 4, 22, 14],⟨areaIndex (0,7,9),true,(3301/31250)⟩⟩,
   .regular ⟨.polynomial 2,[302, 273, 12, 285, 28, 22, 255],⟨areaIndex (0,4,7),true,(44013/200000)⟩⟩, .regular ⟨.polynomial 14,[303, 273, 290, 296, 29, 281, 269],⟨areaIndex (2,4,8),true,(64/625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(64/625)⟩, ⟨areaIndex (0,4,7),true,(44013/200000)⟩, ⟨areaIndex (0,7,9),true,(3301/31250)⟩,
   ⟨areaIndex (2,5,7),true,(168653/1000000)⟩, ⟨areaIndex (2,5,8),true,(28947/250000)⟩, ⟨areaIndex (0,5,8),true,(27429/200000)⟩,
   ⟨areaIndex (3,5,9),true,(93829/1000000)⟩, ⟨areaIndex (0,3,9),true,(19869/200000)⟩, ⟨areaIndex (0,2,4),true,(124933/500000)⟩,
   ⟨areaIndex (2,8,9),true,(160727/500000)⟩, ⟨areaIndex (2,4,5),true,(15559/50000)⟩, ⟨areaIndex (2,3,4),true,(323553/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 3,[299, 1, 24],⟨areaIndex (0,3,4),true,(225309/500000)⟩⟩, .regular ⟨.polynomial 16,[298, 6, 275],⟨areaIndex (0,4,5),true,(64629/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 6, 276],⟨areaIndex (2,4,5),true,(77797/250000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(64629/200000)⟩⟩,
   .regular ⟨.polynomial 7,[15],⟨areaIndex (2,4,5),false,(676447/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(172203/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,2, false⟩,[276, 286, 29, 305, 310, 2],⟨areaIndex (0,2,7),true,(31543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,2,9, false⟩,[28, 284, 29, 306, 308, 296, 16],⟨areaIndex (2,7,9),true,(6121/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[276, 282, 13, 305, 1, 295, 11],⟨areaIndex (2,7,8),true,(106043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[29, 281, 11, 31, 8, 291, 290],⟨areaIndex (3,4,7),true,(137561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[4, 0, 297, 300, 6, 24, 8],⟨areaIndex (0,5,7),true,(88043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[5, 1, 298, 301, 30, 24, 308],⟨areaIndex (0,7,8),true,(39453/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(39453/250000)⟩, ⟨areaIndex (0,5,7),true,(88043/250000)⟩, ⟨areaIndex (3,4,7),true,(137561/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106043/1000000)⟩, ⟨areaIndex (2,7,9),true,(6121/50000)⟩, ⟨areaIndex (0,2,7),true,(31543/250000)⟩,
   ⟨areaIndex (2,3,4),false,(172203/250000)⟩, ⟨areaIndex (2,4,5),false,(676447/1000000)⟩, ⟨areaIndex (0,2,5),true,(64629/200000)⟩,
   ⟨areaIndex (2,4,5),true,(77797/250000)⟩, ⟨areaIndex (0,4,5),true,(64629/200000)⟩, ⟨areaIndex (0,3,4),true,(225309/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,9, true⟩,[7, 286, 16, 12, 313, 279, 278],⟨areaIndex (0,8,9),false,(186587/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[277, 287, 292, 295, 317, 21, 9],⟨areaIndex (0,2,8),true,(62001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[278, 288, 293, 296, 28, 12],⟨areaIndex (0,5,8),true,(34287/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[279, 289, 294, 297, 9, 272],⟨areaIndex (2,3,8),false,(120213/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[280, 290, 295, 298, 307, 13],⟨areaIndex (2,5,8),true,(115789/1000000)⟩⟩, .regular ⟨.polynomial 8,[316, 6, 297],⟨areaIndex (0,3,5),true,(134543/250000)⟩⟩,
   .regular ⟨.polynomial 17,[315, 3, 292],⟨areaIndex (0,4,5),true,(80787/250000)⟩⟩, .regular ⟨.polynomial 9,[309, 306, 9],⟨areaIndex (2,3,4),true,(323561/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 12, 292],⟨areaIndex (2,8,9),true,(321463/1000000)⟩⟩, .regular ⟨.polynomial 18,[325, 27, 3, 310, 278],⟨areaIndex (0,3,9),true,(1987/20000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 296, 3, 301, 286],⟨areaIndex (0,5,8),true,(68577/500000)⟩⟩, .regular ⟨.polynomial 19,[322, 2, 299, 9, 1, 14, 7],⟨areaIndex (0,7,9),true,(52819/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(52819/500000)⟩, ⟨areaIndex (0,5,8),true,(68577/500000)⟩, ⟨areaIndex (0,3,9),true,(1987/20000)⟩,
   ⟨areaIndex (2,8,9),true,(321463/1000000)⟩, ⟨areaIndex (2,3,4),true,(323561/1000000)⟩, ⟨areaIndex (0,4,5),true,(80787/250000)⟩,
   ⟨areaIndex (0,3,5),true,(134543/250000)⟩, ⟨areaIndex (2,5,8),true,(115789/1000000)⟩, ⟨areaIndex (2,3,8),false,(120213/200000)⟩,
   ⟨areaIndex (0,5,8),true,(34287/250000)⟩, ⟨areaIndex (0,2,8),true,(62001/250000)⟩, ⟨areaIndex (0,8,9),false,(186587/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 2,[328, 299, 6, 311, 20, 14, 281],⟨areaIndex (0,4,7),true,(220077/1000000)⟩⟩, .regular ⟨.polynomial 14,[329, 299, 316, 322, 21, 307, 295],⟨areaIndex (2,4,8),true,(51201/500000)⟩⟩,
   .regular ⟨.polynomial 3,[325, 1, 16],⟨areaIndex (0,3,4),true,(225319/500000)⟩⟩, .regular ⟨.polynomial 16,[324, 4, 301],⟨areaIndex (0,4,5),true,(161577/500000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 11, 302],⟨areaIndex (2,4,5),true,(311191/1000000)⟩⟩, .regular ⟨.polynomial 5,[1],⟨areaIndex (0,2,5),true,(161577/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10],⟨areaIndex (2,4,5),false,(676439/1000000)⟩⟩, .regular ⟨.polynomial 7,[2],⟨areaIndex (2,3,4),false,(688809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,4, false⟩,[19, 304, 8, 20, 5, 314, 313],⟨areaIndex (3,4,7),true,(34391/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[1, 0, 320, 323, 3, 15, 5],⟨areaIndex (0,5,7),true,(44023/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(44023/125000)⟩, ⟨areaIndex (3,4,7),true,(34391/250000)⟩, ⟨areaIndex (2,3,4),false,(688809/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(676439/1000000)⟩, ⟨areaIndex (0,2,5),true,(161577/500000)⟩, ⟨areaIndex (2,4,5),true,(311191/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(161577/500000)⟩, ⟨areaIndex (0,3,4),true,(225319/500000)⟩, ⟨areaIndex (2,4,8),true,(51201/500000)⟩,
   ⟨areaIndex (0,4,7),true,(220077/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(161577/500000)⟩,
   ⟨areaIndex (0,3,5),true,(134543/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(161577/500000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(44023/125000)⟩, ⟨areaIndex (0,5,8),true,(68577/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(676439/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩]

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
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hsub : exported.all (state24.contains) = true := by decide +kernel
  intro e he
  exact hb25 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RpmpmmStage0
