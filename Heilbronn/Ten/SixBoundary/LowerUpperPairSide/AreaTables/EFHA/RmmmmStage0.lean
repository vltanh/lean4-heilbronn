module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((153363/500000),(907/1000)), ((21133/200000),(69567/100000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(26065194889/31400000000)⟩, ⟨areaIndex (2,3,4),false,(173907727/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(37522456427/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(14375809/62500000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (26065194889/31400000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (173907727/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (37522456427/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (14375809/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 4 0 3 7 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 8 0 1 3 4

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 2 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,3,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def terms14 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(3,7,8)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (3,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (1,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,4)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 0 7 1 3 4 8

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 3 8 0 1 2 4

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 8 0 1 2 3

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,4,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   clause14_holds S hbox hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 18, 7],⟨areaIndex (0,4,7),false,(662841/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 18, 17],⟨areaIndex (3,4,8),false,(662841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 12, 9],⟨areaIndex (2,4,7),false,(683539/1000000)⟩⟩, .regular ⟨.polynomial 3,[22, 18, 21, 19, 2],⟨areaIndex (0,3,8),true,(5521/50000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 10, 0, 16, 7],⟨areaIndex (1,3,8),true,(139961/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 11, 1, 16, 8],⟨areaIndex (2,3,8),true,(165879/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[25, 11, 2, 13, 4],⟨areaIndex (0,3,7),true,(3527/31250)⟩⟩, .regular ⟨.polynomial 7,[19, 12, 2, 14, 5],⟨areaIndex (1,3,7),true,(117009/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[19, 13, 2, 15, 6],⟨areaIndex (2,3,7),true,(24129/200000)⟩⟩, .regular ⟨.polynomial 9,[29, 15, 28, 17, 10],⟨areaIndex (0,4,8),true,(67211/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 18, 15, 30, 25, 21, 7],⟨areaIndex (0,3,8),true,(27061/200000)⟩⟩, .regular ⟨.polynomial 11,[34, 15, 23, 26, 33, 16, 14],⟨areaIndex (1,7,8),true,(6511/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(6511/62500)⟩, ⟨areaIndex (0,3,8),true,(27061/200000)⟩, ⟨areaIndex (0,4,8),true,(67211/500000)⟩,
   ⟨areaIndex (2,3,7),true,(24129/200000)⟩, ⟨areaIndex (1,3,7),true,(117009/1000000)⟩, ⟨areaIndex (0,3,7),true,(3527/31250)⟩,
   ⟨areaIndex (2,3,8),true,(165879/1000000)⟩, ⟨areaIndex (1,3,8),true,(139961/1000000)⟩, ⟨areaIndex (0,3,8),true,(5521/50000)⟩,
   ⟨areaIndex (2,4,7),false,(683539/1000000)⟩, ⟨areaIndex (3,4,8),false,(662841/1000000)⟩, ⟨areaIndex (0,4,7),false,(662841/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[33, 16, 23, 27, 32, 17, 15],⟨areaIndex (2,7,8),true,(121791/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 6, 20],⟨areaIndex (0,4,7),false,(642977/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[33],⟨areaIndex (0,1,3),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[1, 19, 30, 5, 38, 27, 7],⟨areaIndex (1,3,8),true,(51351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[2, 20, 31, 6, 37, 27, 7],⟨areaIndex (2,3,8),true,(219393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[18, 23, 25, 0, 38, 20],⟨areaIndex (0,3,8),false,(205947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[19, 24, 26, 1, 19],⟨areaIndex (3,4,8),false,(278573/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[0, 23, 24, 26, 38, 8],⟨areaIndex (0,3,7),true,(138429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, false⟩,[1, 24, 25, 27, 31, 3],⟨areaIndex (2,3,7),true,(30493/200000)⟩⟩, .regular ⟨.polynomial 15,[9, 26],⟨areaIndex (1,3,4),true,(352013/500000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 27],⟨areaIndex (2,3,4),true,(721641/1000000)⟩⟩, .regular ⟨.polynomial 0,[26, 3, 30],⟨areaIndex (0,4,7),false,(154353/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(154353/250000)⟩, ⟨areaIndex (2,3,4),true,(721641/1000000)⟩, ⟨areaIndex (1,3,4),true,(352013/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30493/200000)⟩, ⟨areaIndex (0,3,7),true,(138429/1000000)⟩, ⟨areaIndex (3,4,8),false,(278573/500000)⟩,
   ⟨areaIndex (0,3,8),false,(205947/500000)⟩, ⟨areaIndex (2,3,8),true,(219393/1000000)⟩, ⟨areaIndex (1,3,8),true,(51351/250000)⟩,
   ⟨areaIndex (0,1,3),false,(153/500)⟩, ⟨areaIndex (0,4,7),false,(642977/1000000)⟩, ⟨areaIndex (2,7,8),true,(121791/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 2,[25, 3, 31],⟨areaIndex (2,4,7),false,(312037/500000)⟩⟩, .regular ⟨.polynomial 17,[49, 44, 47, 46, 10],⟨areaIndex (0,2,4),true,(290369/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 4, 48, 40, 11],⟨areaIndex (1,2,4),true,(246091/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 36, 40, 4, 27],⟨areaIndex (1,2,3),true,(108419/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[6, 33, 12, 35, 9],⟨areaIndex (1,3,7),true,(151803/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 34, 12, 36, 10],⟨areaIndex (2,3,7),true,(157079/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 36, 49, 38, 31],⟨areaIndex (0,4,8),true,(167393/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 37, 9, 39, 32],⟨areaIndex (1,4,8),true,(77129/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 37, 47, 38, 14],⟨areaIndex (4,7,8),true,(100789/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 41, 38, 7, 48, 10, 8],⟨areaIndex (0,3,8),true,(171439/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[57, 1, 12, 49, 56, 39, 37],⟨areaIndex (1,7,8),true,(53331/500000)⟩⟩, .regular ⟨.polynomial 12,[56, 2, 12, 50, 9, 40, 38],⟨areaIndex (2,7,8),true,(34547/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(34547/250000)⟩, ⟨areaIndex (1,7,8),true,(53331/500000)⟩, ⟨areaIndex (0,3,8),true,(171439/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(100789/1000000)⟩, ⟨areaIndex (1,4,8),true,(77129/500000)⟩, ⟨areaIndex (0,4,8),true,(167393/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(157079/1000000)⟩, ⟨areaIndex (1,3,7),true,(151803/1000000)⟩, ⟨areaIndex (1,2,3),true,(108419/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(246091/1000000)⟩, ⟨areaIndex (0,2,4),true,(290369/1000000)⟩, ⟨areaIndex (2,4,7),false,(312037/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 22,[43, 41, 3],⟨areaIndex (3,4,8),true,(286789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[13, 4, 52, 6, 60, 15, 8],⟨areaIndex (1,3,8),true,(234611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[14, 5, 53, 7, 59, 15, 8],⟨areaIndex (2,3,8),true,(31753/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[41, 2, 7, 1, 62, 42],⟨areaIndex (0,3,8),false,(381741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[42, 3, 8, 2, 42],⟨areaIndex (3,4,8),false,(126359/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[42, 4, 49, 2, 15, 60],⟨areaIndex (0,4,8),true,(84997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[43, 5, 50, 3, 15, 20],⟨areaIndex (1,4,8),true,(78231/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,3, false⟩,[2, 10, 48, 50, 20, 4],⟨areaIndex (2,3,7),true,(179521/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 49],⟨areaIndex (1,3,4),true,(44157/62500)⟩⟩, .regular ⟨.polynomial 16,[9, 50],⟨areaIndex (2,3,4),true,(369019/500000)⟩⟩,
   .regular ⟨.polynomial 23,[48, 8, 3],⟨areaIndex (3,4,8),false,(7863/15625)⟩⟩, .regular ⟨.polynomial 2,[48, 3, 54],⟨areaIndex (2,4,7),false,(298509/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(298509/500000)⟩, ⟨areaIndex (3,4,8),false,(7863/15625)⟩, ⟨areaIndex (2,3,4),true,(369019/500000)⟩,
   ⟨areaIndex (1,3,4),true,(44157/62500)⟩, ⟨areaIndex (2,3,7),true,(179521/1000000)⟩, ⟨areaIndex (1,4,8),true,(78231/500000)⟩,
   ⟨areaIndex (0,4,8),true,(84997/500000)⟩, ⟨areaIndex (3,4,8),false,(126359/250000)⟩, ⟨areaIndex (0,3,8),false,(381741/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(31753/125000)⟩, ⟨areaIndex (1,3,8),true,(234611/1000000)⟩, ⟨areaIndex (3,4,8),true,(286789/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[72, 3, 70, 20, 33],⟨areaIndex (1,2,4),true,(252173/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 58, 62, 3, 49],⟨areaIndex (1,2,3),true,(110937/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 55, 16, 57, 3],⟨areaIndex (0,3,7),true,(159937/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 56, 13, 58, 4],⟨areaIndex (1,3,7),true,(43481/250000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 57, 13, 59, 5],⟨areaIndex (2,3,7),true,(91669/500000)⟩⟩, .regular ⟨.polynomial 20,[4, 16, 8, 61, 54],⟨areaIndex (1,4,8),true,(79367/500000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 59, 69, 17, 14],⟨areaIndex (4,7,8),true,(111281/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 63, 60, 29, 70, 9, 7],⟨areaIndex (0,3,8),true,(185113/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[79, 1, 11, 71, 78, 61, 59],⟨areaIndex (1,7,8),true,(108803/1000000)⟩⟩, .regular ⟨.polynomial 12,[78, 2, 11, 72, 31, 62, 60],⟨areaIndex (2,7,8),true,(142827/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 7, 65],⟨areaIndex (0,4,7),false,(9311/15625)⟩⟩, .regular ⟨.polynomial 24,[17, 74, 4],⟨areaIndex (0,4,7),true,(14971/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(14971/40000)⟩, ⟨areaIndex (0,4,7),false,(9311/15625)⟩, ⟨areaIndex (2,7,8),true,(142827/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(108803/1000000)⟩, ⟨areaIndex (0,3,8),true,(185113/1000000)⟩, ⟨areaIndex (4,7,8),true,(111281/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(79367/500000)⟩, ⟨areaIndex (2,3,7),true,(91669/500000)⟩, ⟨areaIndex (1,3,7),true,(43481/250000)⟩,
   ⟨areaIndex (0,3,7),true,(159937/1000000)⟩, ⟨areaIndex (1,2,3),true,(110937/1000000)⟩, ⟨areaIndex (1,2,4),true,(252173/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[67, 65, 5],⟨areaIndex (3,4,8),true,(297281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[64, 68, 1, 10, 35, 62],⟨areaIndex (2,4,7),false,(578621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[3, 7, 77, 20, 85, 17, 10],⟨areaIndex (1,3,8),true,(61081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[4, 8, 78, 21, 84, 17, 10],⟨areaIndex (2,3,8),true,(278623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[66, 3, 10, 1, 87, 67],⟨areaIndex (0,3,8),false,(365761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[66, 4, 73, 1, 39, 84],⟨areaIndex (0,4,8),true,(173497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[67, 5, 74, 2, 17, 21],⟨areaIndex (1,4,8),true,(161777/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 72],⟨areaIndex (1,3,4),true,(708653/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 73],⟨areaIndex (2,3,4),true,(742677/1000000)⟩⟩, .regular ⟨.polynomial 23,[71, 6, 2],⟨areaIndex (3,4,8),false,(122051/250000)⟩⟩,
   .regular ⟨.polynomial 18,[94, 2, 92, 20, 55],⟨areaIndex (1,2,4),true,(253693/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 80, 84, 2, 71],⟨areaIndex (1,2,3),true,(111627/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(111627/1000000)⟩, ⟨areaIndex (1,2,4),true,(253693/1000000)⟩, ⟨areaIndex (3,4,8),false,(122051/250000)⟩,
   ⟨areaIndex (2,3,4),true,(742677/1000000)⟩, ⟨areaIndex (1,3,4),true,(708653/1000000)⟩, ⟨areaIndex (1,4,8),true,(161777/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(173497/1000000)⟩, ⟨areaIndex (0,3,8),false,(365761/1000000)⟩, ⟨areaIndex (2,3,8),true,(278623/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(61081/250000)⟩, ⟨areaIndex (2,4,7),false,(578621/1000000)⟩, ⟨areaIndex (3,4,8),true,(297281/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[91, 77, 16, 79, 2],⟨areaIndex (0,3,7),true,(33493/200000)⟩⟩, .regular ⟨.polynomial 7,[5, 78, 10, 80, 3],⟨areaIndex (1,3,7),true,(5673/31250)⟩⟩,
   .regular ⟨.polynomial 8,[5, 79, 10, 81, 4],⟨areaIndex (2,3,7),true,(194551/1000000)⟩⟩, .regular ⟨.polynomial 20,[4, 14, 7, 83, 76],⟨areaIndex (1,4,8),true,(81263/500000)⟩⟩,
   .regular ⟨.polynomial 21,[10, 81, 91, 15, 11],⟨areaIndex (4,7,8),true,(59851/500000)⟩⟩, .regular ⟨.polynomial 10,[4, 85, 82, 51, 92, 8, 15],⟨areaIndex (0,3,8),true,(96477/500000)⟩⟩,
   .regular ⟨.polynomial 12,[99, 1, 9, 93, 52, 83, 81],⟨areaIndex (2,7,8),true,(145617/1000000)⟩⟩, .regular ⟨.polynomial 13,[82, 6, 86],⟨areaIndex (0,4,7),false,(73547/125000)⟩⟩,
   .regular ⟨.polynomial 24,[14, 95, 3],⟨areaIndex (0,4,7),true,(386199/1000000)⟩⟩, .regular ⟨.polynomial 22,[88, 86, 4],⟨areaIndex (3,4,8),true,(152851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[85, 89, 1, 9, 56, 83],⟨areaIndex (2,4,7),false,(57091/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[3, 6, 98, 17, 106, 15, 9],⟨areaIndex (1,3,8),true,(49647/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(49647/200000)⟩, ⟨areaIndex (2,4,7),false,(57091/100000)⟩, ⟨areaIndex (3,4,8),true,(152851/500000)⟩,
   ⟨areaIndex (0,4,7),true,(386199/1000000)⟩, ⟨areaIndex (0,4,7),false,(73547/125000)⟩, ⟨areaIndex (2,7,8),true,(145617/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(96477/500000)⟩, ⟨areaIndex (4,7,8),true,(59851/500000)⟩, ⟨areaIndex (1,4,8),true,(81263/500000)⟩,
   ⟨areaIndex (2,3,7),true,(194551/1000000)⟩, ⟨areaIndex (1,3,7),true,(5673/31250)⟩, ⟨areaIndex (0,3,7),true,(33493/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[4, 7, 99, 18, 105, 15, 9],⟨areaIndex (2,3,8),true,(288403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[87, 3, 9, 1, 108, 88],⟨areaIndex (0,3,8),false,(176373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[87, 4, 94, 1, 60, 105],⟨areaIndex (0,4,8),true,(17631/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[88, 5, 95, 2, 16, 19],⟨areaIndex (1,4,8),true,(164983/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 93],⟨areaIndex (2,3,4),true,(745467/1000000)⟩⟩, .regular ⟨.polynomial 1,[92, 11, 2],⟨areaIndex (3,4,8),false,(479577/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6, 2, 8],⟨areaIndex (1,3,4),true,(17973/25000)⟩⟩, .regular ⟨.polynomial 18,[115, 0, 113, 19, 76],⟨areaIndex (1,2,4),true,(64263/250000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 101, 105, 3, 92],⟨areaIndex (1,2,3),true,(28079/250000)⟩⟩, .regular ⟨.polynomial 6,[112, 98, 15, 100, 3],⟨areaIndex (0,3,7),true,(85999/500000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 99, 10, 101, 4],⟨areaIndex (1,3,7),true,(187551/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 100, 10, 102, 5],⟨areaIndex (2,3,7),true,(25061/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25061/125000)⟩, ⟨areaIndex (1,3,7),true,(187551/1000000)⟩, ⟨areaIndex (0,3,7),true,(85999/500000)⟩,
   ⟨areaIndex (1,2,3),true,(28079/250000)⟩, ⟨areaIndex (1,2,4),true,(64263/250000)⟩, ⟨areaIndex (1,3,4),true,(17973/25000)⟩,
   ⟨areaIndex (3,4,8),false,(479577/1000000)⟩, ⟨areaIndex (2,3,4),true,(745467/1000000)⟩, ⟨areaIndex (1,4,8),true,(164983/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(17631/100000)⟩, ⟨areaIndex (0,3,8),false,(176373/500000)⟩, ⟨areaIndex (2,3,8),true,(288403/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[4, 14, 5, 104, 97],⟨areaIndex (1,4,8),true,(83631/500000)⟩⟩, .regular ⟨.polynomial 21,[10, 102, 112, 15, 11],⟨areaIndex (4,7,8),true,(3177/25000)⟩⟩,
   .regular ⟨.polynomial 10,[4, 106, 103, 72, 113, 9, 15],⟨areaIndex (0,3,8),true,(196753/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 1, 10, 114, 73, 104, 102],⟨areaIndex (2,7,8),true,(73961/500000)⟩⟩,
   .regular ⟨.polynomial 13,[103, 6, 107],⟨areaIndex (0,4,7),false,(583843/1000000)⟩⟩, .regular ⟨.polynomial 24,[14, 116, 3],⟨areaIndex (0,4,7),true,(39639/100000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 5, 20],⟨areaIndex (1,3,4),true,(721199/1000000)⟩⟩, .regular ⟨.polynomial 22,[110, 108, 5],⟨areaIndex (3,4,8),true,(7827/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,4, false⟩,[107, 111, 2, 10, 78, 105],⟨areaIndex (2,4,7),false,(283133/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[4, 7, 120, 18, 128, 2, 10],⟨areaIndex (1,3,8),true,(5059/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[5, 8, 121, 19, 127, 17, 10],⟨areaIndex (2,3,8),true,(293723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[109, 3, 10, 1, 130, 110],⟨areaIndex (0,3,8),false,(17/50)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(17/50)⟩, ⟨areaIndex (2,3,8),true,(293723/1000000)⟩, ⟨areaIndex (1,3,8),true,(5059/20000)⟩,
   ⟨areaIndex (2,4,7),false,(283133/500000)⟩, ⟨areaIndex (3,4,8),true,(7827/25000)⟩, ⟨areaIndex (1,3,4),true,(721199/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(39639/100000)⟩, ⟨areaIndex (0,4,7),false,(583843/1000000)⟩, ⟨areaIndex (2,7,8),true,(73961/500000)⟩,
   ⟨areaIndex (0,3,8),true,(196753/1000000)⟩, ⟨areaIndex (4,7,8),true,(3177/25000)⟩, ⟨areaIndex (1,4,8),true,(83631/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[109, 4, 116, 1, 16, 5],⟨areaIndex (1,4,8),true,(84843/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 114],⟨areaIndex (2,3,4),true,(186943/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 1, 6],⟨areaIndex (1,3,4),true,(183929/250000)⟩⟩, .regular ⟨.polynomial 23,[113, 5, 2],⟨areaIndex (3,4,8),false,(471669/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[136, 1, 134, 19, 97],⟨areaIndex (1,2,4),true,(131197/500000)⟩⟩, .regular ⟨.polynomial 6,[132, 118, 14, 120, 1],⟨areaIndex (0,3,7),true,(175631/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 119, 8, 121, 2],⟨areaIndex (1,3,7),true,(194937/1000000)⟩⟩, .regular ⟨.polynomial 8,[5, 120, 8, 122, 3],⟨areaIndex (2,3,7),true,(205353/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[138, 6, 135, 3, 118],⟨areaIndex (0,2,4),true,(73/250)⟩⟩, .regular ⟨.polynomial 9,[0, 13, 136, 125, 118],⟨areaIndex (0,4,8),true,(179361/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 14, 7, 126, 119],⟨areaIndex (1,4,8),true,(86581/500000)⟩⟩, .regular ⟨.polynomial 21,[1, 124, 134, 15, 11],⟨areaIndex (4,7,8),true,(134697/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(134697/1000000)⟩, ⟨areaIndex (1,4,8),true,(86581/500000)⟩, ⟨areaIndex (0,4,8),true,(179361/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(73/250)⟩, ⟨areaIndex (2,3,7),true,(205353/1000000)⟩, ⟨areaIndex (1,3,7),true,(194937/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(175631/1000000)⟩, ⟨areaIndex (1,2,4),true,(131197/500000)⟩, ⟨areaIndex (3,4,8),false,(471669/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(183929/250000)⟩, ⟨areaIndex (2,3,4),true,(186943/250000)⟩, ⟨areaIndex (1,4,8),true,(84843/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 10,[6, 128, 125, 3, 135, 10, 15],⟨areaIndex (0,3,8),true,(19961/100000)⟩⟩, .regular ⟨.polynomial 12,[142, 1, 11, 136, 4, 126, 124],⟨areaIndex (2,7,8),true,(150417/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[125, 8, 129],⟨areaIndex (0,4,7),false,(58021/100000)⟩⟩, .regular ⟨.polynomial 27,[10, 125, 13],⟨areaIndex (1,2,3),true,(115861/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 5, 20],⟨areaIndex (1,3,4),true,(92399/125000)⟩⟩, .regular ⟨.polynomial 22,[132, 130, 5],⟨areaIndex (3,4,8),true,(320697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[3, 6, 141, 8, 149, 1, 11],⟨areaIndex (1,3,8),true,(129473/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[4, 7, 142, 9, 148, 17, 11],⟨areaIndex (2,3,8),true,(14901/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[130, 2, 9, 1, 151, 131],⟨areaIndex (0,3,8),false,(325883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[131, 3, 10, 2, 16, 130],⟨areaIndex (2,4,8),false,(105927/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[132, 4, 11, 3, 132],⟨areaIndex (3,4,8),false,(462197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[132, 5, 139, 3, 14, 150],⟨areaIndex (0,4,8),true,(90959/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(90959/500000)⟩, ⟨areaIndex (3,4,8),false,(462197/1000000)⟩, ⟨areaIndex (2,4,8),false,(105927/500000)⟩,
   ⟨areaIndex (0,3,8),false,(325883/1000000)⟩, ⟨areaIndex (2,3,8),true,(14901/50000)⟩, ⟨areaIndex (1,3,8),true,(129473/500000)⟩,
   ⟨areaIndex (3,4,8),true,(320697/1000000)⟩, ⟨areaIndex (1,3,4),true,(92399/125000)⟩, ⟨areaIndex (1,2,3),true,(115861/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(58021/100000)⟩, ⟨areaIndex (2,7,8),true,(150417/1000000)⟩, ⟨areaIndex (0,3,8),true,(19961/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[133, 6, 140, 4, 19, 7],⟨areaIndex (1,4,8),true,(175833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, false⟩,[2, 13, 138, 140, 134, 3],⟨areaIndex (2,4,7),false,(281121/500000)⟩⟩,
   .regular ⟨.polynomial 16,[12, 139],⟨areaIndex (2,3,4),true,(750267/1000000)⟩⟩, .regular ⟨.polynomial 1,[14, 3, 9],⟨areaIndex (0,3,4),true,(28089/40000)⟩⟩,
   .regular ⟨.polynomial 23,[9, 3, 10],⟨areaIndex (1,3,4),true,(188869/250000)⟩⟩, .regular ⟨.polynomial 23,[139, 10, 4],⟨areaIndex (3,4,8),false,(229763/500000)⟩⟩,
   .regular ⟨.polynomial 18,[162, 1, 160, 14, 123],⟨areaIndex (1,2,4),true,(33703/125000)⟩⟩, .regular ⟨.polynomial 6,[3, 144, 18, 146, 1],⟨areaIndex (0,3,7),true,(36503/200000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 145, 13, 147, 2],⟨areaIndex (1,3,7),true,(205301/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 146, 13, 148, 3],⟨areaIndex (2,3,7),true,(106077/500000)⟩⟩,
   .regular ⟨.polynomial 26,[164, 7, 6, 3, 144],⟨areaIndex (0,2,4),true,(60077/200000)⟩⟩, .regular ⟨.polynomial 9,[0, 17, 7, 151, 144],⟨areaIndex (0,4,8),true,(185891/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(185891/1000000)⟩, ⟨areaIndex (0,2,4),true,(60077/200000)⟩, ⟨areaIndex (2,3,7),true,(106077/500000)⟩,
   ⟨areaIndex (1,3,7),true,(205301/1000000)⟩, ⟨areaIndex (0,3,7),true,(36503/200000)⟩, ⟨areaIndex (1,2,4),true,(33703/125000)⟩,
   ⟨areaIndex (3,4,8),false,(229763/500000)⟩, ⟨areaIndex (1,3,4),true,(188869/250000)⟩, ⟨areaIndex (0,3,4),true,(28089/40000)⟩,
   ⟨areaIndex (2,3,4),true,(750267/1000000)⟩, ⟨areaIndex (2,4,7),false,(281121/500000)⟩, ⟨areaIndex (1,4,8),true,(175833/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[5, 18, 7, 152, 145],⟨areaIndex (1,4,8),true,(180241/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 150, 160, 19, 16],⟨areaIndex (4,7,8),true,(144569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 154, 151, 3, 161, 11, 12],⟨areaIndex (0,3,8),true,(203977/1000000)⟩⟩, .regular ⟨.polynomial 12,[168, 1, 12, 162, 4, 152, 150],⟨areaIndex (2,7,8),true,(30857/200000)⟩⟩,
   .regular ⟨.polynomial 13,[151, 8, 155],⟨areaIndex (0,4,7),false,(286663/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 5, 23],⟨areaIndex (0,3,4),true,(142113/200000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 152, 15],⟨areaIndex (1,2,3),true,(62793/500000)⟩⟩, .regular ⟨.polynomial 25,[24, 6, 25],⟨areaIndex (1,3,4),true,(189971/250000)⟩⟩,
   .regular ⟨.polynomial 29,[160, 4, 6],⟨areaIndex (2,4,7),true,(195927/500000)⟩⟩, .regular ⟨.polynomial 22,[160, 158, 7],⟨areaIndex (3,4,8),true,(330569/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (0,1,3),false,(57887/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[158, 1, 11, 8, 158],⟨areaIndex (0,4,8),false,(62859/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(62859/200000)⟩, ⟨areaIndex (0,1,3),false,(57887/200000)⟩, ⟨areaIndex (3,4,8),true,(330569/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(195927/500000)⟩, ⟨areaIndex (1,3,4),true,(189971/250000)⟩, ⟨areaIndex (1,2,3),true,(62793/500000)⟩,
   ⟨areaIndex (0,3,4),true,(142113/200000)⟩, ⟨areaIndex (0,4,7),false,(286663/500000)⟩, ⟨areaIndex (2,7,8),true,(30857/200000)⟩,
   ⟨areaIndex (0,3,8),true,(203977/1000000)⟩, ⟨areaIndex (4,7,8),true,(144569/1000000)⟩, ⟨areaIndex (1,4,8),true,(180241/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[159, 2, 12, 9, 178, 158],⟨areaIndex (1,4,8),false,(289967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[8, 11, 172, 13, 180, 5, 16],⟨areaIndex (1,3,8),true,(53491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[9, 12, 173, 14, 179, 23, 16],⟨areaIndex (2,3,8),true,(60789/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[161, 5, 14, 1, 182, 162],⟨areaIndex (0,3,8),false,(493/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[162, 6, 15, 2, 21, 161],⟨areaIndex (2,4,8),false,(188413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[163, 7, 16, 3, 163],⟨areaIndex (3,4,8),false,(446609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[163, 169, 9, 20, 186, 185, 184],⟨areaIndex (0,1,7),true,(61153/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[164, 9, 171, 4, 20, 13],⟨areaIndex (0,4,8),true,(190193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[165, 10, 172, 5, 25, 12],⟨areaIndex (1,4,8),true,(183773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,4, false⟩,[3, 19, 170, 172, 168, 9],⟨areaIndex (0,4,7),false,(56077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,2,4, false⟩,[4, 20, 171, 173, 167, 5],⟨areaIndex (2,4,7),false,(109327/200000)⟩⟩, .regular ⟨.polynomial 16,[19, 172],⟨areaIndex (2,3,4),true,(150827/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(150827/200000)⟩, ⟨areaIndex (2,4,7),false,(109327/200000)⟩, ⟨areaIndex (0,4,7),false,(56077/100000)⟩,
   ⟨areaIndex (1,4,8),true,(183773/1000000)⟩, ⟨areaIndex (0,4,8),true,(190193/1000000)⟩, ⟨areaIndex (0,1,7),true,(61153/500000)⟩,
   ⟨areaIndex (3,4,8),false,(446609/1000000)⟩, ⟨areaIndex (2,4,8),false,(188413/1000000)⟩, ⟨areaIndex (0,3,8),false,(493/1600)⟩,
   ⟨areaIndex (2,3,8),true,(60789/200000)⟩, ⟨areaIndex (1,3,8),true,(53491/200000)⟩, ⟨areaIndex (1,4,8),false,(289967/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 1,[21, 4, 14],⟨areaIndex (0,3,4),true,(724739/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 4, 15],⟨areaIndex (1,3,4),true,(781797/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[172, 5, 16],⟨areaIndex (1,3,8),false,(379963/1000000)⟩⟩, .regular ⟨.polynomial 23,[173, 13, 6],⟨areaIndex (3,4,8),false,(443077/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[196, 2, 194, 21, 17],⟨areaIndex (1,2,4),true,(37133/125000)⟩⟩, .regular ⟨.polynomial 6,[4, 178, 26, 180, 1],⟨areaIndex (0,3,7),true,(194933/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[4, 179, 16, 181, 2],⟨areaIndex (1,3,7),true,(220233/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 180, 16, 182, 3],⟨areaIndex (2,3,7),true,(111043/500000)⟩⟩,
   .regular ⟨.polynomial 26,[198, 8, 7, 3, 178],⟨areaIndex (0,2,4),true,(329867/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 23, 8, 185, 178],⟨areaIndex (0,4,8),true,(202917/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 24, 8, 186, 179],⟨areaIndex (1,4,8),true,(196549/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 184, 194, 25, 19],⟨areaIndex (4,7,8),true,(161019/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(161019/1000000)⟩, ⟨areaIndex (1,4,8),true,(196549/1000000)⟩, ⟨areaIndex (0,4,8),true,(202917/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(329867/1000000)⟩, ⟨areaIndex (2,3,7),true,(111043/500000)⟩, ⟨areaIndex (1,3,7),true,(220233/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(194933/1000000)⟩, ⟨areaIndex (1,2,4),true,(37133/125000)⟩, ⟨areaIndex (3,4,8),false,(443077/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(379963/1000000)⟩, ⟨areaIndex (1,3,4),true,(781797/1000000)⟩, ⟨areaIndex (0,3,4),true,(724739/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[10, 195, 26, 17, 1, 6, 14],⟨areaIndex (1,3,8),true,(270077/1000000)⟩⟩, .regular ⟨.polynomial 10,[7, 189, 186, 4, 196, 13, 14],⟨areaIndex (0,3,8),true,(217587/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[206, 28, 9, 0, 204, 23, 11],⟨areaIndex (0,2,4),true,(335573/1000000)⟩⟩, .regular ⟨.polynomial 32,[207, 29, 32, 5, 206, 191, 26],⟨areaIndex (0,2,3),true,(242387/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 6, 30],⟨areaIndex (0,3,4),true,(751073/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 187, 17],⟨areaIndex (1,2,3),true,(78447/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 7, 32],⟨areaIndex (1,3,4),true,(159439/200000)⟩⟩, .regular ⟨.polynomial 22,[194, 192, 7],⟨areaIndex (3,4,8),true,(347019/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (0,1,3),false,(248927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[192, 1, 11, 7, 192],⟨areaIndex (0,4,8),false,(56847/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[24, 10, 205, 12, 213, 3, 15],⟨areaIndex (1,3,8),true,(141647/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[25, 11, 206, 13, 7, 23, 15],⟨areaIndex (2,3,8),true,(39519/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(39519/125000)⟩, ⟨areaIndex (1,3,8),true,(141647/500000)⟩, ⟨areaIndex (0,4,8),false,(56847/200000)⟩,
   ⟨areaIndex (0,1,3),false,(248927/1000000)⟩, ⟨areaIndex (3,4,8),true,(347019/1000000)⟩, ⟨areaIndex (1,3,4),true,(159439/200000)⟩,
   ⟨areaIndex (1,2,3),true,(78447/500000)⟩, ⟨areaIndex (0,3,4),true,(751073/1000000)⟩, ⟨areaIndex (0,2,3),true,(242387/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(335573/1000000)⟩, ⟨areaIndex (0,3,8),true,(217587/1000000)⟩, ⟨areaIndex (1,3,8),true,(270077/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[194, 4, 13, 1, 194],⟨areaIndex (1,3,8),false,(350737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[195, 5, 14, 2, 195],⟨areaIndex (3,4,8),false,(207231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[195, 6, 202, 2, 218, 217, 216],⟨areaIndex (0,1,8),true,(25959/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[196, 7, 203, 3, 12, 10],⟨areaIndex (0,4,8),true,(214251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[197, 8, 204, 4, 23, 9],⟨areaIndex (1,4,8),true,(25477/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,3, false⟩,[3, 17, 202, 204, 12, 15],⟨areaIndex (0,3,7),true,(108677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,4, false⟩,[4, 18, 203, 205, 201, 8],⟨areaIndex (0,4,7),false,(265841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,1,8, false⟩,[5, 19, 204, 206, 6, 2],⟨areaIndex (1,7,8),false,(73801/500000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 4, 12],⟨areaIndex (0,3,4),true,(778857/1000000)⟩⟩, .regular ⟨.polynomial 33,[2, 216, 21],⟨areaIndex (0,4,8),false,(277663/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11, 5, 14],⟨areaIndex (1,3,4),true,(834129/1000000)⟩⟩, .regular ⟨.polynomial 23,[205, 6, 15],⟨areaIndex (1,3,8),false,(34347/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(34347/100000)⟩, ⟨areaIndex (1,3,4),true,(834129/1000000)⟩, ⟨areaIndex (0,4,8),false,(277663/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(778857/1000000)⟩, ⟨areaIndex (1,7,8),false,(73801/500000)⟩, ⟨areaIndex (0,4,7),false,(265841/500000)⟩,
   ⟨areaIndex (0,3,7),true,(108677/500000)⟩, ⟨areaIndex (1,4,8),true,(25477/125000)⟩, ⟨areaIndex (0,4,8),true,(214251/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(25959/250000)⟩, ⟨areaIndex (3,4,8),false,(207231/500000)⟩, ⟨areaIndex (1,3,8),false,(350737/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 3,[3, 219, 6, 8, 5],⟨areaIndex (0,3,8),true,(223821/1000000)⟩⟩, .regular ⟨.polynomial 18,[229, 2, 227, 19, 16],⟨areaIndex (1,2,4),true,(378251/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 18, 3, 214, 207],⟨areaIndex (1,4,8),true,(120083/500000)⟩⟩, .regular ⟨.polynomial 34,[12, 19, 2, 0, 5],⟨areaIndex (1,3,8),true,(323367/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 4, 13, 20, 1],⟨areaIndex (0,3,8),false,(123531/500000)⟩⟩, .regular ⟨.polynomial 35,[14, 214, 224, 1, 9],⟨areaIndex (0,3,8),true,(16823/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(16823/62500)⟩, ⟨areaIndex (0,3,8),false,(123531/500000)⟩, ⟨areaIndex (1,3,8),true,(323367/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(120083/500000)⟩, ⟨areaIndex (1,2,4),true,(378251/1000000)⟩, ⟨areaIndex (0,3,8),true,(223821/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,3,8)) (low := (16823/62500))
    (high := (123531/500000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmmStage0
