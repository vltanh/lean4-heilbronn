module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(179868435341/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179868435341/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def terms11 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,3,4) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,3,4)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,4,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 5 1 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 1 3 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26]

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
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 34, 19],⟨areaIndex (0,4,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 31, 19],⟨areaIndex (0,2,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 35, 32],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 2,[3, 22, 20],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 19, 23, 20, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩, .regular ⟨.polynomial 4,[36, 23, 35, 25, 11],⟨areaIndex (4,5,8),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 5,[38, 24, 36, 28, 4],⟨areaIndex (3,4,8),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 37, 16, 43, 22, 38, 6],⟨areaIndex (2,5,8),true,(119291/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[44, 17, 26, 37, 38, 3, 4],⟨areaIndex (0,2,8),true,(901/6250)⟩⟩, .regular ⟨.polynomial 8,[15, 0, 39],⟨areaIndex (2,4,8),false,(644417/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 40, 3],⟨areaIndex (0,3,4),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 10,[11, 30, 6],⟨areaIndex (4,5,7),false,(341677/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(341677/500000)⟩, ⟨areaIndex (0,3,4),true,(287837/1000000)⟩, ⟨areaIndex (2,4,8),false,(644417/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(901/6250)⟩, ⟨areaIndex (2,5,8),true,(119291/1000000)⟩, ⟨areaIndex (3,4,8),true,(101837/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(25661/250000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (0,2,8),false,(509577/1000000)⟩, ⟨areaIndex (0,4,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[40],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 12,[26],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 13,[34],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[21, 33, 45, 6, 22, 0],⟨areaIndex (2,3,8),false,(353721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[22, 34, 46, 7, 5, 40],⟨areaIndex (3,4,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[20, 40, 42, 44, 54, 8, 49],⟨areaIndex (0,7,8),true,(19971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 29, 33, 41, 59, 58, 55],⟨areaIndex (0,1,7),true,(20129/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[9, 29, 34, 38, 55, 10],⟨areaIndex (0,2,7),true,(378/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[8, 29, 30, 14, 59, 58, 1],⟨areaIndex (0,1,8),true,(23969/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[9, 30, 31, 15, 57, 56, 1],⟨areaIndex (0,2,8),true,(178991/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 37],⟨areaIndex (0,2,4),true,(139941/200000)⟩⟩, .regular ⟨.polynomial 0,[29, 3, 42],⟨areaIndex (0,4,7),false,(667617/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(667617/1000000)⟩, ⟨areaIndex (0,2,4),true,(139941/200000)⟩, ⟨areaIndex (0,2,8),true,(178991/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(23969/250000)⟩, ⟨areaIndex (0,2,7),true,(378/3125)⟩, ⟨areaIndex (0,1,7),true,(20129/200000)⟩,
   ⟨areaIndex (0,7,8),true,(19971/200000)⟩, ⟨areaIndex (3,4,8),true,(51793/500000)⟩, ⟨areaIndex (2,3,8),false,(353721/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 1,[30, 2, 54],⟨areaIndex (2,4,8),false,(304793/500000)⟩⟩, .regular ⟨.polynomial 15,[57, 55, 8],⟨areaIndex (0,3,4),true,(144793/500000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 41, 4, 45, 1],⟨areaIndex (0,2,7),true,(16757/125000)⟩⟩, .regular ⟨.polynomial 3,[47, 42, 46, 19, 2],⟨areaIndex (2,5,7),true,(124077/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 46, 58, 52, 34],⟨areaIndex (3,4,8),true,(5207/50000)⟩⟩, .regular ⟨.polynomial 18,[67, 49, 60, 16, 30],⟨areaIndex (0,2,5),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 60, 39, 7, 45, 61, 6],⟨areaIndex (2,5,8),true,(127709/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 5, 16],⟨areaIndex (0,2,3),false,(897991/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[38, 5, 51],⟨areaIndex (0,4,7),false,(654521/1000000)⟩⟩, .regular ⟨.polynomial 9,[65, 63, 4],⟨areaIndex (0,3,4),true,(14507/50000)⟩⟩,
   .regular ⟨.polynomial 10,[34, 53, 6],⟨areaIndex (4,5,7),false,(1329/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[41, 53, 65, 13, 3, 20],⟨areaIndex (2,3,8),false,(136613/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(136613/200000)⟩, ⟨areaIndex (4,5,7),false,(1329/2000)⟩, ⟨areaIndex (0,3,4),true,(14507/50000)⟩,
   ⟨areaIndex (0,4,7),false,(654521/1000000)⟩, ⟨areaIndex (0,2,3),false,(897991/1000000)⟩, ⟨areaIndex (2,5,8),true,(127709/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(25661/250000)⟩, ⟨areaIndex (3,4,8),true,(5207/50000)⟩, ⟨areaIndex (2,5,7),true,(124077/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(16757/125000)⟩, ⟨areaIndex (0,3,4),true,(144793/500000)⟩, ⟨areaIndex (2,4,8),false,(304793/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[42, 54, 66, 14, 2, 60],⟨areaIndex (3,4,8),true,(20863/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[40, 60, 62, 64, 16, 15, 69],⟨areaIndex (0,7,8),true,(26227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 49, 53, 61, 79, 78, 17],⟨areaIndex (0,1,7),true,(10131/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 48, 49, 33, 78, 77, 0],⟨areaIndex (0,1,8),true,(4803/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 49, 50, 34, 17, 10, 13],⟨areaIndex (0,2,8),true,(191057/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 56],⟨areaIndex (0,2,4),true,(352379/500000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 1, 72],⟨areaIndex (2,4,8),false,(7469/12500)⟩⟩, .regular ⟨.polynomial 15,[75, 73, 6],⟨areaIndex (0,3,4),true,(58063/200000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 59, 3, 63, 1],⟨areaIndex (0,2,7),true,(139427/1000000)⟩⟩, .regular ⟨.polynomial 3,[65, 60, 64, 14, 2],⟨areaIndex (2,5,7),true,(127893/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[2, 64, 76, 70, 52],⟨areaIndex (3,4,8),true,(104371/1000000)⟩⟩, .regular ⟨.polynomial 6,[1, 77, 56, 5, 62, 78, 14],⟨areaIndex (2,5,8),true,(32881/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(32881/250000)⟩, ⟨areaIndex (3,4,8),true,(104371/1000000)⟩, ⟨areaIndex (2,5,7),true,(127893/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(139427/1000000)⟩, ⟨areaIndex (0,3,4),true,(58063/200000)⟩, ⟨areaIndex (2,4,8),false,(7469/12500)⟩,
   ⟨areaIndex (0,2,4),true,(352379/500000)⟩, ⟨areaIndex (0,2,8),true,(191057/1000000)⟩, ⟨areaIndex (0,1,8),true,(4803/50000)⟩,
   ⟨areaIndex (0,1,7),true,(10131/100000)⟩, ⟨areaIndex (0,7,8),true,(26227/250000)⟩, ⟨areaIndex (3,4,8),true,(20863/200000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[54, 4, 33],⟨areaIndex (0,2,3),false,(448631/500000)⟩⟩, .regular ⟨.polynomial 20,[55, 4, 68],⟨areaIndex (0,4,7),false,(12983/20000)⟩⟩,
   .regular ⟨.polynomial 9,[82, 80, 3],⟨areaIndex (0,3,4),true,(290371/1000000)⟩⟩, .regular ⟨.polynomial 10,[51, 70, 5],⟨areaIndex (4,5,7),false,(165171/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[58, 70, 82, 11, 3, 37],⟨areaIndex (2,3,8),false,(168617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[59, 71, 83, 12, 2, 77],⟨areaIndex (3,4,8),true,(26097/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[57, 77, 79, 81, 14, 13, 86],⟨areaIndex (0,7,8),true,(2131/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 66, 70, 78, 96, 95, 15],⟨areaIndex (0,1,7),true,(101441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 65, 66, 50, 95, 94, 0],⟨areaIndex (0,1,8),true,(48049/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 66, 67, 51, 15, 27, 12],⟨areaIndex (0,2,8),true,(96557/500000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 73],⟨areaIndex (0,2,4),true,(883/1250)⟩⟩, .regular ⟨.polynomial 1,[65, 1, 89],⟨areaIndex (2,4,8),false,(595463/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(595463/1000000)⟩, ⟨areaIndex (0,2,4),true,(883/1250)⟩, ⟨areaIndex (0,2,8),true,(96557/500000)⟩,
   ⟨areaIndex (0,1,8),true,(48049/500000)⟩, ⟨areaIndex (0,1,7),true,(101441/1000000)⟩, ⟨areaIndex (0,7,8),true,(2131/20000)⟩,
   ⟨areaIndex (3,4,8),true,(26097/250000)⟩, ⟨areaIndex (2,3,8),false,(168617/250000)⟩, ⟨areaIndex (4,5,7),false,(165171/250000)⟩,
   ⟨areaIndex (0,3,4),true,(290371/1000000)⟩, ⟨areaIndex (0,4,7),false,(12983/20000)⟩, ⟨areaIndex (0,2,3),false,(448631/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[92, 90, 6],⟨areaIndex (0,3,4),true,(72597/250000)⟩⟩, .regular ⟨.polynomial 16,[2, 76, 3, 80, 1],⟨areaIndex (0,2,7),true,(70243/500000)⟩⟩,
   .regular ⟨.polynomial 3,[82, 77, 81, 14, 2],⟨areaIndex (2,5,7),true,(128931/1000000)⟩⟩, .regular ⟨.polynomial 17,[2, 81, 93, 87, 69],⟨areaIndex (3,4,8),true,(52197/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 94, 73, 5, 79, 95, 14],⟨areaIndex (2,5,8),true,(33249/250000)⟩⟩, .regular ⟨.polynomial 19,[71, 4, 50],⟨areaIndex (0,2,3),false,(897189/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 4, 85],⟨areaIndex (0,4,7),false,(648091/1000000)⟩⟩, .regular ⟨.polynomial 9,[99, 97, 3],⟨areaIndex (0,3,4),true,(145197/500000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 87, 5],⟨areaIndex (4,5,7),false,(329823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[75, 87, 99, 11, 3, 54],⟨areaIndex (2,3,8),false,(8413/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[76, 88, 100, 12, 2, 94],⟨areaIndex (3,4,8),true,(26099/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[74, 94, 96, 98, 14, 13, 103],⟨areaIndex (0,7,8),true,(106831/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(106831/1000000)⟩, ⟨areaIndex (3,4,8),true,(26099/250000)⟩, ⟨areaIndex (2,3,8),false,(8413/12500)⟩,
   ⟨areaIndex (4,5,7),false,(329823/500000)⟩, ⟨areaIndex (0,3,4),true,(145197/500000)⟩, ⟨areaIndex (0,4,7),false,(648091/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(897189/1000000)⟩, ⟨areaIndex (2,5,8),true,(33249/250000)⟩, ⟨areaIndex (3,4,8),true,(52197/500000)⟩,
   ⟨areaIndex (2,5,7),true,(128931/1000000)⟩, ⟨areaIndex (0,2,7),true,(70243/500000)⟩, ⟨areaIndex (0,3,4),true,(72597/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 83, 87, 95, 113, 112, 15],⟨areaIndex (0,1,7),true,(12683/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[4, 82, 83, 67, 112, 111, 0],⟨areaIndex (0,1,8),true,(48053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[5, 83, 84, 68, 15, 44, 12],⟨areaIndex (0,2,8),true,(48413/250000)⟩⟩, .regular ⟨.polynomial 14,[3, 90],⟨areaIndex (0,2,4),true,(706681/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[82, 1, 106],⟨areaIndex (2,4,8),false,(23797/40000)⟩⟩, .regular ⟨.polynomial 15,[109, 107, 6],⟨areaIndex (0,3,4),true,(72599/250000)⟩⟩,
   .regular ⟨.polynomial 16,[2, 93, 3, 97, 1],⟨areaIndex (0,2,7),true,(70371/500000)⟩⟩, .regular ⟨.polynomial 3,[99, 94, 98, 14, 2],⟨areaIndex (2,5,7),true,(129277/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[84, 65, 4, 92, 2],⟨areaIndex (2,4,9),false,(350557/500000)⟩⟩, .regular ⟨.polynomial 6,[1, 111, 90, 5, 96, 112, 14],⟨areaIndex (2,5,8),true,(133303/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 4, 67],⟨areaIndex (0,2,3),false,(897181/1000000)⟩⟩, .regular ⟨.polynomial 20,[89, 4, 102],⟨areaIndex (0,4,7),false,(129567/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(129567/200000)⟩, ⟨areaIndex (0,2,3),false,(897181/1000000)⟩, ⟨areaIndex (2,5,8),true,(133303/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(350557/500000)⟩, ⟨areaIndex (2,5,7),true,(129277/1000000)⟩, ⟨areaIndex (0,2,7),true,(70371/500000)⟩,
   ⟨areaIndex (0,3,4),true,(72599/250000)⟩, ⟨areaIndex (2,4,8),false,(23797/40000)⟩, ⟨areaIndex (0,2,4),true,(706681/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(48413/250000)⟩, ⟨areaIndex (0,1,8),true,(48053/500000)⟩, ⟨areaIndex (0,1,7),true,(12683/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[84, 103, 4],⟨areaIndex (4,5,7),false,(6593/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[91, 103, 115, 10, 2, 70],⟨areaIndex (2,3,8),false,(672673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[92, 104, 116, 11, 91, 5],⟨areaIndex (2,8,9),false,(624901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[90, 110, 112, 114, 13, 12, 119],⟨areaIndex (0,7,8),true,(13363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 99, 103, 111, 129, 128, 14],⟨areaIndex (0,1,7),true,(10147/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 97, 103, 104, 113, 18, 101],⟨areaIndex (3,4,7),true,(98479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[5, 99, 100, 84, 129, 128, 1],⟨areaIndex (0,1,8),true,(96109/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 100, 101, 85, 15, 61, 12],⟨areaIndex (0,2,8),true,(9689/50000)⟩⟩,
   .regular ⟨.polynomial 14,[4, 107],⟨areaIndex (0,2,4),true,(353377/500000)⟩⟩, .regular ⟨.polynomial 1,[99, 1, 123],⟨areaIndex (2,4,8),false,(594797/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[1, 109, 2, 113, 0],⟨areaIndex (0,2,7),true,(140803/1000000)⟩⟩, .regular ⟨.polynomial 3,[115, 110, 114, 13, 1],⟨areaIndex (2,5,7),true,(129353/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(129353/1000000)⟩, ⟨areaIndex (0,2,7),true,(140803/1000000)⟩, ⟨areaIndex (2,4,8),false,(594797/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(353377/500000)⟩, ⟨areaIndex (0,2,8),true,(9689/50000)⟩, ⟨areaIndex (0,1,8),true,(96109/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(98479/1000000)⟩, ⟨areaIndex (0,1,7),true,(10147/100000)⟩, ⟨areaIndex (0,7,8),true,(13363/125000)⟩,
   ⟨areaIndex (2,8,9),false,(624901/1000000)⟩, ⟨areaIndex (2,3,8),false,(672673/1000000)⟩, ⟨areaIndex (4,5,7),false,(6593/10000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 6,[0, 126, 105, 3, 111, 127, 12],⟨areaIndex (2,5,8),true,(66689/500000)⟩⟩, .regular ⟨.polynomial 22,[123, 1, 7, 84, 122, 117, 83],⟨areaIndex (1,4,7),true,(12221/100000)⟩⟩,
   .regular ⟨.polynomial 20,[104, 3, 117],⟨areaIndex (0,4,7),false,(323887/500000)⟩⟩, .regular ⟨.polynomial 10,[99, 118, 3],⟨areaIndex (4,5,7),false,(82403/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[106, 118, 130, 8, 17, 85],⟨areaIndex (2,3,8),false,(168147/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[104, 124, 126, 128, 10, 9, 133],⟨areaIndex (0,7,8),true,(106921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[104, 121, 4, 129, 140, 72, 133],⟨areaIndex (0,5,7),true,(94519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 114, 118, 126, 144, 143, 12],⟨areaIndex (0,1,7),true,(101471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 113, 114, 98, 11, 74, 9],⟨areaIndex (0,2,8),true,(19381/100000)⟩⟩, .regular ⟨.polynomial 14,[3, 120],⟨areaIndex (0,2,4),true,(706771/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[112, 1, 136],⟨areaIndex (2,4,8),false,(594767/1000000)⟩⟩, .regular ⟨.polynomial 16,[1, 122, 2, 126, 0],⟨areaIndex (0,2,7),true,(70409/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(70409/500000)⟩, ⟨areaIndex (2,4,8),false,(594767/1000000)⟩, ⟨areaIndex (0,2,4),true,(706771/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(19381/100000)⟩, ⟨areaIndex (0,1,7),true,(101471/1000000)⟩, ⟨areaIndex (0,5,7),true,(94519/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(106921/1000000)⟩, ⟨areaIndex (2,3,8),false,(168147/250000)⟩, ⟨areaIndex (4,5,7),false,(82403/125000)⟩,
   ⟨areaIndex (0,4,7),false,(323887/500000)⟩, ⟨areaIndex (1,4,7),true,(12221/100000)⟩, ⟨areaIndex (2,5,8),true,(66689/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 3,[128, 123, 127, 11, 1],⟨areaIndex (2,5,7),true,(129371/1000000)⟩⟩, .regular ⟨.polynomial 6,[0, 139, 118, 3, 124, 140, 10],⟨areaIndex (2,5,8),true,(26679/200000)⟩⟩,
   .regular ⟨.polynomial 23,[150, 129, 135, 4, 6, 134, 112],⟨areaIndex (0,3,7),true,(59161/500000)⟩⟩, .regular ⟨.polynomial 10,[111, 130, 2],⟨areaIndex (4,5,7),false,(329603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[115, 135, 137, 139, 21, 7, 144],⟨areaIndex (0,7,8),true,(4277/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[1, 122, 123, 107, 152, 151, 9],⟨areaIndex (0,1,8),true,(9611/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 123, 124, 108, 8, 84, 6],⟨areaIndex (0,2,8),true,(193817/1000000)⟩⟩, .regular ⟨.polynomial 14,[2, 130],⟨areaIndex (0,2,4),true,(28271/40000)⟩⟩,
   .regular ⟨.polynomial 1,[122, 1, 146],⟨areaIndex (2,4,8),false,(14869/25000)⟩⟩, .regular ⟨.polynomial 16,[1, 132, 2, 136, 0],⟨areaIndex (0,2,7),true,(140821/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[138, 133, 137, 8, 1],⟨areaIndex (2,5,7),true,(4043/31250)⟩⟩, .regular ⟨.polynomial 22,[145, 0, 29, 106, 144, 139, 105],⟨areaIndex (1,4,7),true,(61107/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(61107/500000)⟩, ⟨areaIndex (2,5,7),true,(4043/31250)⟩, ⟨areaIndex (0,2,7),true,(140821/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(14869/25000)⟩, ⟨areaIndex (0,2,4),true,(28271/40000)⟩, ⟨areaIndex (0,2,8),true,(193817/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(9611/100000)⟩, ⟨areaIndex (0,7,8),true,(4277/40000)⟩, ⟨areaIndex (4,5,7),false,(329603/500000)⟩,
   ⟨areaIndex (0,3,7),true,(59161/500000)⟩, ⟨areaIndex (2,5,8),true,(26679/200000)⟩, ⟨areaIndex (2,5,7),true,(129371/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[2, 9, 143],⟨areaIndex (0,2,3),true,(352143/1000000)⟩⟩, .regular ⟨.polynomial 25,[148, 1, 140],⟨areaIndex (1,2,4),true,(154107/500000)⟩⟩,
   .regular ⟨.polynomial 10,[122, 141, 3],⟨areaIndex (4,5,7),false,(659201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,2,3, true⟩,[129, 141, 153, 8, 40, 108],⟨areaIndex (2,3,8),false,(672563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[0, 135, 139, 147, 165, 164, 10],⟨areaIndex (0,1,7),true,(3171/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 134, 135, 119, 9, 95, 7],⟨areaIndex (0,2,8),true,(193819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 135, 136, 120, 4, 113, 153],⟨areaIndex (1,2,8),true,(149603/1000000)⟩⟩, .regular ⟨.polynomial 26,[6, 139, 49, 148, 112],⟨areaIndex (0,3,9),true,(195281/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[131, 151, 153, 155, 14, 2, 160],⟨areaIndex (0,7,8),true,(106927/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 144],⟨areaIndex (0,2,4),true,(706777/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[170, 149, 155, 0, 5, 154, 132],⟨areaIndex (0,3,7),true,(118323/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(118323/1000000)⟩, ⟨areaIndex (0,2,4),true,(706777/1000000)⟩, ⟨areaIndex (0,7,8),true,(106927/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(195281/1000000)⟩, ⟨areaIndex (1,2,8),true,(149603/1000000)⟩, ⟨areaIndex (0,2,8),true,(193819/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(3171/31250)⟩, ⟨areaIndex (2,3,8),false,(672563/1000000)⟩, ⟨areaIndex (4,5,7),false,(659201/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(154107/500000)⟩, ⟨areaIndex (0,2,3),true,(352143/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(118323/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(195281/1000000)⟩, ⟨areaIndex (0,5,7),true,(94519/1000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(154107/500000)⟩, ⟨areaIndex (1,2,8),true,(149603/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(25661/250000)⟩]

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
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmmpStage0
