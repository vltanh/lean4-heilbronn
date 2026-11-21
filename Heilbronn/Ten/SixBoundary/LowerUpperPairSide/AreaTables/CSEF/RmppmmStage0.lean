module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(344603/500000)), ((105659/1000000),(299233/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(299233/1000000)), ((86121/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((153741/500000),(907/1000)), ((119811/1000000),(667053/1000000)), ((121787/500000),(893993/1000000)), ((120971/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(286891177123/500000000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(213108822877/500000000000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (286891177123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (440094394341/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (213108822877/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 2 8 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 1 2 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,7,8)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (2,8,9) 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 7 2 3 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 8 0 2 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 24, 14],⟨areaIndex (1,4,7),false,(522341/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 24, 14],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 21, 16],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 4,[45, 30, 44, 34, 11],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 5,[27, 22, 26, 23, 1],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 20, 30, 28, 9],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 22, 39, 29, 13],⟨areaIndex (2,4,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 22, 34, 2, 9],⟨areaIndex (1,4,7),true,(118183/1000000)⟩⟩, .regular ⟨.polynomial 9,[35, 18, 0, 22, 6],⟨areaIndex (1,4,8),true,(55709/500000)⟩⟩,
   .regular ⟨.polynomial 10,[32, 19, 4, 23, 7],⟨areaIndex (2,4,8),true,(21797/200000)⟩⟩, .regular ⟨.polynomial 11,[50, 26, 43, 36, 13],⟨areaIndex (0,3,5),true,(219177/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(219177/1000000)⟩, ⟨areaIndex (2,4,8),true,(21797/200000)⟩, ⟨areaIndex (1,4,8),true,(55709/500000)⟩,
   ⟨areaIndex (1,4,7),true,(118183/1000000)⟩, ⟨areaIndex (2,4,5),true,(137961/1000000)⟩, ⟨areaIndex (2,3,7),true,(101179/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (2,3,8),false,(170893/250000)⟩,
   ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩, ⟨areaIndex (1,4,7),false,(522341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[21, 42, 29, 38, 1, 36, 10],⟨areaIndex (2,4,7),true,(29631/250000)⟩⟩, .regular ⟨.polynomial 13,[39, 30, 27, 41, 37, 2, 9],⟨areaIndex (1,4,7),true,(37031/250000)⟩⟩,
   .regular ⟨.polynomial 14,[44, 23, 40, 31, 9, 25, 15],⟨areaIndex (1,7,8),true,(3821/40000)⟩⟩, .regular ⟨.polynomial 15,[18, 5, 28],⟨areaIndex (1,3,8),false,(689923/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 33, 27],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 17,[32],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 18,[40],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (2,3,4),false,(862039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[23, 34, 6, 44, 59, 8, 52],⟨areaIndex (0,5,7),true,(113897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 32, 6, 45, 48, 41, 37],⟨areaIndex (2,7,9),true,(14759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[2, 36, 9, 15, 2],⟨areaIndex (3,4,7),false,(20073/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[3, 36, 12, 6, 3],⟨areaIndex (2,3,8),false,(330027/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(330027/500000)⟩, ⟨areaIndex (3,4,7),false,(20073/31250)⟩, ⟨areaIndex (2,7,9),true,(14759/125000)⟩,
   ⟨areaIndex (0,5,7),true,(113897/1000000)⟩, ⟨areaIndex (2,3,4),false,(862039/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,8),true,(287179/1000000)⟩, ⟨areaIndex (1,3,8),false,(689923/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(3821/40000)⟩, ⟨areaIndex (1,4,7),true,(37031/250000)⟩, ⟨areaIndex (2,4,7),true,(29631/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[0, 35, 41, 17, 19, 50, 14],⟨areaIndex (1,4,7),true,(2906/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 34, 36, 38, 51, 0],⟨areaIndex (1,4,8),true,(128387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[3, 35, 37, 39, 48, 13],⟨areaIndex (2,4,8),true,(2941/25000)⟩⟩, .regular ⟨.polynomial 0,[30, 51, 2],⟨areaIndex (3,4,7),false,(615357/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[31, 2, 41],⟨areaIndex (1,3,8),false,(336477/500000)⟩⟩, .regular ⟨.polynomial 19,[46, 7, 37],⟨areaIndex (2,8,9),true,(38009/125000)⟩⟩,
   .regular ⟨.polynomial 20,[60, 22, 59, 52, 12],⟨areaIndex (1,2,4),true,(6707/62500)⟩⟩, .regular ⟨.polynomial 21,[69, 41, 63, 4, 12],⟨areaIndex (0,4,8),true,(93023/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[58, 41, 7, 45, 4],⟨areaIndex (1,4,8),true,(2094/15625)⟩⟩, .regular ⟨.polynomial 10,[55, 42, 20, 46, 5],⟨areaIndex (2,4,8),true,(61399/500000)⟩⟩,
   .regular ⟨.polynomial 22,[56, 13, 49, 70, 26, 68, 16],⟨areaIndex (0,4,7),true,(81707/500000)⟩⟩, .regular ⟨.polynomial 12,[44, 65, 52, 61, 1, 59, 6],⟨areaIndex (2,4,7),true,(63333/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(63333/500000)⟩, ⟨areaIndex (0,4,7),true,(81707/500000)⟩, ⟨areaIndex (2,4,8),true,(61399/500000)⟩,
   ⟨areaIndex (1,4,8),true,(2094/15625)⟩, ⟨areaIndex (0,4,8),true,(93023/1000000)⟩, ⟨areaIndex (1,2,4),true,(6707/62500)⟩,
   ⟨areaIndex (2,8,9),true,(38009/125000)⟩, ⟨areaIndex (1,3,8),false,(336477/500000)⟩, ⟨areaIndex (3,4,7),false,(615357/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(2941/25000)⟩, ⟨areaIndex (1,4,8),true,(128387/1000000)⟩, ⟨areaIndex (1,4,7),true,(2906/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[74, 48, 68, 19, 73, 49, 17],⟨areaIndex (0,3,8),true,(86407/500000)⟩⟩, .regular ⟨.polynomial 14,[67, 46, 63, 54, 6, 48, 17],⟨areaIndex (1,7,8),true,(97211/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 5, 51],⟨areaIndex (1,3,8),false,(26693/40000)⟩⟩, .regular ⟨.polynomial 24,[63, 1, 50],⟨areaIndex (1,3,8),true,(283211/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 6, 53],⟨areaIndex (2,3,8),false,(646241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[47, 54, 9, 4, 82, 71, 10],⟨areaIndex (1,2,8),true,(95913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[45, 56, 17, 66, 81, 30, 74],⟨areaIndex (0,5,7),true,(119239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[46, 56, 10, 3, 46],⟨areaIndex (1,4,8),false,(51813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 55, 6, 68, 71, 64, 14],⟨areaIndex (2,7,9),true,(24483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,9, true⟩,[25, 58, 11, 28, 80, 50, 49],⟨areaIndex (0,8,9),false,(15239/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[26, 59, 12, 29, 76, 49],⟨areaIndex (1,3,8),false,(82553/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 58, 64, 40, 16, 73, 14],⟨areaIndex (1,4,7),true,(6153/31250)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(6153/31250)⟩, ⟨areaIndex (1,3,8),false,(82553/125000)⟩, ⟨areaIndex (0,8,9),false,(15239/20000)⟩,
   ⟨areaIndex (2,7,9),true,(24483/200000)⟩, ⟨areaIndex (1,4,8),false,(51813/100000)⟩, ⟨areaIndex (0,5,7),true,(119239/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(95913/1000000)⟩, ⟨areaIndex (2,3,8),false,(646241/1000000)⟩, ⟨areaIndex (1,3,8),true,(283211/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(26693/40000)⟩, ⟨areaIndex (1,7,8),true,(97211/1000000)⟩, ⟨areaIndex (0,3,8),true,(86407/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[48, 58, 60, 61, 82, 13, 5],⟨areaIndex (0,7,8),true,(21733/200000)⟩⟩, .regular ⟨.polynomial 0,[52, 73, 1],⟨areaIndex (3,4,7),false,(120889/200000)⟩⟩,
   .regular ⟨.polynomial 19,[67, 5, 58],⟨areaIndex (2,8,9),true,(61683/200000)⟩⟩, .regular ⟨.polynomial 9,[77, 60, 3, 64, 1],⟨areaIndex (1,4,8),true,(69057/500000)⟩⟩,
   .regular ⟨.polynomial 10,[74, 61, 16, 65, 2],⟨areaIndex (2,4,8),true,(126267/1000000)⟩⟩, .regular ⟨.polynomial 12,[62, 83, 70, 79, 0, 77, 6],⟨areaIndex (2,4,7),true,(129557/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 1, 67],⟨areaIndex (2,3,8),false,(160693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 63, 86, 6, 96, 13, 82],⟨areaIndex (1,2,7),true,(18671/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[9, 67, 18, 80, 83, 76, 5],⟨areaIndex (2,7,9),true,(61667/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[37, 70, 4, 40, 87, 60],⟨areaIndex (1,3,8),false,(26273/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[3, 69, 75, 51, 27, 84, 6],⟨areaIndex (1,4,7),true,(7921/40000)⟩⟩, .regular ⟨.polynomial 0,[62, 83, 0],⟨areaIndex (3,4,7),false,(150829/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(150829/250000)⟩, ⟨areaIndex (1,4,7),true,(7921/40000)⟩, ⟨areaIndex (1,3,8),false,(26273/40000)⟩,
   ⟨areaIndex (2,7,9),true,(61667/500000)⟩, ⟨areaIndex (1,2,7),true,(18671/200000)⟩, ⟨areaIndex (2,3,8),false,(160693/250000)⟩,
   ⟨areaIndex (2,4,7),true,(129557/1000000)⟩, ⟨areaIndex (2,4,8),true,(126267/1000000)⟩, ⟨areaIndex (1,4,8),true,(69057/500000)⟩,
   ⟨areaIndex (2,8,9),true,(61683/200000)⟩, ⟨areaIndex (3,4,7),false,(120889/200000)⟩, ⟨areaIndex (0,7,8),true,(21733/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 19,[77, 3, 68],⟨areaIndex (2,8,9),true,(154667/500000)⟩⟩, .regular ⟨.polynomial 9,[87, 70, 2, 74, 1],⟨areaIndex (1,4,8),true,(138547/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 71, 8, 75, 2],⟨areaIndex (2,4,8),true,(126949/1000000)⟩⟩, .regular ⟨.polynomial 12,[72, 93, 80, 89, 0, 87, 5],⟨areaIndex (2,4,7),true,(32591/250000)⟩⟩,
   .regular ⟨.polynomial 25,[44, 1, 77],⟨areaIndex (2,3,8),false,(64209/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 76, 27, 89, 92, 85, 4],⟨areaIndex (2,7,9),true,(12363/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[46, 79, 3, 49, 96, 69],⟨areaIndex (1,3,8),false,(656117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 78, 84, 60, 36, 93, 5],⟨areaIndex (1,4,7),true,(198189/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[71, 92, 0],⟨areaIndex (3,4,7),false,(37697/62500)⟩⟩, .regular ⟨.polynomial 19,[86, 3, 77],⟨areaIndex (2,8,9),true,(30963/100000)⟩⟩,
   .regular ⟨.polynomial 9,[96, 79, 2, 83, 1],⟨areaIndex (1,4,8),true,(13861/100000)⟩⟩, .regular ⟨.polynomial 10,[93, 80, 7, 84, 2],⟨areaIndex (2,4,8),true,(31777/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31777/250000)⟩, ⟨areaIndex (1,4,8),true,(13861/100000)⟩, ⟨areaIndex (2,8,9),true,(30963/100000)⟩,
   ⟨areaIndex (3,4,7),false,(37697/62500)⟩, ⟨areaIndex (1,4,7),true,(198189/1000000)⟩, ⟨areaIndex (1,3,8),false,(656117/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(12363/100000)⟩, ⟨areaIndex (2,3,8),false,(64209/100000)⟩, ⟨areaIndex (2,4,7),true,(32591/250000)⟩,
   ⟨areaIndex (2,4,8),true,(126949/1000000)⟩, ⟨areaIndex (1,4,8),true,(138547/1000000)⟩, ⟨areaIndex (2,8,9),true,(154667/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 12,[81, 102, 89, 98, 0, 96, 5],⟨areaIndex (2,4,7),true,(130527/1000000)⟩⟩, .regular ⟨.polynomial 25,[53, 1, 86],⟨areaIndex (2,3,8),false,(641931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 85, 36, 98, 101, 94, 4],⟨areaIndex (2,7,9),true,(24741/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[55, 88, 3, 58, 105, 78],⟨areaIndex (1,3,8),false,(655953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 87, 93, 69, 45, 102, 5],⟨areaIndex (1,4,7),true,(99111/500000)⟩⟩, .regular ⟨.polynomial 0,[80, 101, 0],⟨areaIndex (3,4,7),false,(603119/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[95, 3, 86],⟨areaIndex (2,8,9),true,(61941/200000)⟩⟩, .regular ⟨.polynomial 9,[105, 88, 2, 92, 1],⟨areaIndex (1,4,8),true,(69311/500000)⟩⟩,
   .regular ⟨.polynomial 10,[102, 89, 7, 93, 2],⟨areaIndex (2,4,8),true,(6357/50000)⟩⟩, .regular ⟨.polynomial 12,[90, 111, 98, 107, 0, 105, 5],⟨areaIndex (2,4,7),true,(32641/250000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 1, 95],⟨areaIndex (2,3,8),false,(641899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 94, 45, 107, 110, 103, 4],⟨areaIndex (2,7,9),true,(30931/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(30931/250000)⟩, ⟨areaIndex (2,3,8),false,(641899/1000000)⟩, ⟨areaIndex (2,4,7),true,(32641/250000)⟩,
   ⟨areaIndex (2,4,8),true,(6357/50000)⟩, ⟨areaIndex (1,4,8),true,(69311/500000)⟩, ⟨areaIndex (2,8,9),true,(61941/200000)⟩,
   ⟨areaIndex (3,4,7),false,(603119/1000000)⟩, ⟨areaIndex (1,4,7),true,(99111/500000)⟩, ⟨areaIndex (1,3,8),false,(655953/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24741/200000)⟩, ⟨areaIndex (2,3,8),false,(641931/1000000)⟩, ⟨areaIndex (2,4,7),true,(130527/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[64, 97, 3, 67, 114, 87],⟨areaIndex (1,3,8),false,(655919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 96, 102, 78, 54, 111, 5],⟨areaIndex (1,4,7),true,(49557/250000)⟩⟩,
   .regular ⟨.polynomial 0,[89, 110, 0],⟨areaIndex (3,4,7),false,(603113/1000000)⟩⟩, .regular ⟨.polynomial 19,[104, 3, 95],⟨areaIndex (2,8,9),true,(77431/250000)⟩⟩,
   .regular ⟨.polynomial 9,[114, 97, 2, 101, 1],⟨areaIndex (1,4,8),true,(2166/15625)⟩⟩, .regular ⟨.polynomial 10,[111, 98, 7, 102, 2],⟨areaIndex (2,4,8),true,(127147/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 120, 107, 116, 0, 114, 5],⟨areaIndex (2,4,7),true,(32643/250000)⟩⟩, .regular ⟨.polynomial 25,[71, 1, 104],⟨areaIndex (2,3,8),false,(160473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[7, 103, 54, 116, 119, 112, 4],⟨areaIndex (2,7,9),true,(7733/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[73, 106, 3, 76, 123, 96],⟨areaIndex (1,3,8),false,(81989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[2, 105, 111, 87, 63, 120, 5],⟨areaIndex (1,4,7),true,(198229/1000000)⟩⟩, .regular ⟨.polynomial 0,[98, 119, 0],⟨areaIndex (3,4,7),false,(75389/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(75389/125000)⟩, ⟨areaIndex (1,4,7),true,(198229/1000000)⟩, ⟨areaIndex (1,3,8),false,(81989/125000)⟩,
   ⟨areaIndex (2,7,9),true,(7733/62500)⟩, ⟨areaIndex (2,3,8),false,(160473/250000)⟩, ⟨areaIndex (2,4,7),true,(32643/250000)⟩,
   ⟨areaIndex (2,4,8),true,(127147/1000000)⟩, ⟨areaIndex (1,4,8),true,(2166/15625)⟩, ⟨areaIndex (2,8,9),true,(77431/250000)⟩,
   ⟨areaIndex (3,4,7),false,(603113/1000000)⟩, ⟨areaIndex (1,4,7),true,(49557/250000)⟩, ⟨areaIndex (1,3,8),false,(655919/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[113, 3, 104],⟨areaIndex (2,8,9),true,(9679/31250)⟩⟩, .regular ⟨.polynomial 10,[119, 106, 6, 110, 1],⟨areaIndex (2,4,8),true,(127149/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[107, 128, 115, 124, 0, 122, 4],⟨areaIndex (2,4,7),true,(65287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 110, 61, 123, 126, 119, 2],⟨areaIndex (2,7,9),true,(123729/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[117, 0, 108],⟨areaIndex (2,8,9),true,(309729/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(309729/1000000)⟩, ⟨areaIndex (2,7,9),true,(123729/1000000)⟩, ⟨areaIndex (2,4,7),true,(65287/500000)⟩,
   ⟨areaIndex (2,4,8),true,(127149/1000000)⟩, ⟨areaIndex (2,8,9),true,(9679/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(86407/500000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(18671/200000)⟩, ⟨areaIndex (1,2,8),true,(95913/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,7),false,(522341/1000000)⟩, ⟨areaIndex (1,4,8),false,(51813/100000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(65287/500000)⟩,
   ⟨areaIndex (2,4,8),true,(127149/1000000)⟩, ⟨areaIndex (2,8,9),true,(309729/1000000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hb9 := replay_sound hs hx hr hb8 steps8_checked
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmStage0
