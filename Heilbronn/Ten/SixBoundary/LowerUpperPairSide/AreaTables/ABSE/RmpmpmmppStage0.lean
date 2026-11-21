module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((257769/1000000),(7689/10000)), ((125297/1000000),(201211/500000)), ((476781/1000000),(440689/500000)), ((619643/1000000),(907/1000)), ((125297/1000000),(435611/500000)), ((619153/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8957/50000),(322067/500000)), ((172933/1000000),(319891/500000)), ((421501/1000000),(440689/500000)), ((187669/1000000),(677677/1000000)), ((65027/100000),(1)), ((61499/500000),(567279/1000000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true, Bracket.fact (1,3,7) true,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(385932665383/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(793686848899/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(205102371219/500000000000)⟩,
   ⟨areaIndex (2,3,5),false,(955659367/1000000000)⟩, ⟨areaIndex (1,5,9),false,(945781356863/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(342884450703/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(4453091509/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(61921439553/100000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (385932665383/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (793686848899/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (205102371219/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (955659367/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (945781356863/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (342884450703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453091509/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (61921439553/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨8,0,1,2,3⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .six 1 3 5 7 8 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 8 9 2 3 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .affine (1,2,3,8)

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .affine (2,3,5,9)

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (2,5,7,9)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (5,7,8,9)

def clause9 : Clause := [(relation9.index facts false).getD []]

def terms10 : SignedPoly := [((1),[(3,7,9),(5,7,9)]), ((-1023/1000),[(3,7,9)]), ((1023/1000),[(3,5,9)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms13 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (1,2,3) 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (1,5,8) 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .fan (2,3,7) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,5,9) 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,1,5,7,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 1 7 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 8 2 5 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 1 2 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 9 1 2 3 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,3,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,3,9) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 5 1 3 7 9

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,2,5,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,5) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,5,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨7,1,5,8,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨9,1,5,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (1,5,7,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,5,8,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,8,9)

def clause45 : Clause := [(relation45.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   clause10_holds S hs,
   clause11_holds S hs,
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 7],⟨areaIndex (2,7,8),false,(193837/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 27, 18],⟨areaIndex (0,3,8),false,(518619/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 16, 18, 17, 5],⟨areaIndex (2,7,9),true,(10583/50000)⟩⟩, .regular ⟨.polynomial 3,[30, 20, 29, 25, 1],⟨areaIndex (1,2,8),true,(100061/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 28, 12, 27, 13, 26, 9],⟨areaIndex (5,7,8),true,(67211/500000)⟩⟩, .regular ⟨.polynomial 5,[24, 12, 20, 15, 23, 13, 5],⟨areaIndex (3,5,7),true,(256879/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 28, 23],⟨areaIndex (1,2,3),true,(286061/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 9, 21],⟨areaIndex (3,5,9),false,(134373/200000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 9, 5],⟨areaIndex (5,7,9),false,(489027/1000000)⟩⟩, .regular ⟨.polynomial 9,[4, 17, 16],⟨areaIndex (5,7,9),true,(160211/500000)⟩⟩,
   .support 10 ⟨areaIndex (3,7,9), areaIndex (5,7,9), areaIndex (3,5,9), (1023/1000)⟩ [21, 1] ⟨areaIndex (3,5,9),true,(145629/1000000)⟩, .regular ⟨.polynomial 11,[4],⟨areaIndex (1,2,5),true,(286061/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(286061/1000000)⟩, ⟨areaIndex (3,5,9),true,(145629/1000000)⟩, ⟨areaIndex (5,7,9),true,(160211/500000)⟩,
   ⟨areaIndex (5,7,9),false,(489027/1000000)⟩, ⟨areaIndex (3,5,9),false,(134373/200000)⟩, ⟨areaIndex (1,2,3),true,(286061/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(256879/1000000)⟩, ⟨areaIndex (5,7,8),true,(67211/500000)⟩, ⟨areaIndex (1,2,8),true,(100061/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(10583/50000)⟩, ⟨areaIndex (0,3,8),false,(518619/1000000)⟩, ⟨areaIndex (2,7,8),false,(193837/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[25],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[0, 7, 28, 31, 6, 1],⟨areaIndex (1,2,7),true,(58663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[1, 8, 29, 32, 30, 28],⟨areaIndex (2,7,9),true,(44603/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[2, 9, 30, 33, 2],⟨areaIndex (3,5,7),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[3, 10, 31, 34, 17, 5],⟨areaIndex (5,7,9),false,(45323/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[18, 7, 2, 32, 5, 38],⟨areaIndex (1,5,7),true,(39361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[19, 8, 3, 33, 5, 34],⟨areaIndex (2,3,7),false,(211829/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[20, 9, 4, 34, 20],⟨areaIndex (2,7,9),false,(76053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[21, 10, 5, 35, 22, 12],⟨areaIndex (3,7,9),false,(30469/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,7, true⟩,[0, 28, 31, 33, 39, 6],⟨areaIndex (2,7,8),true,(11971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[1, 29, 32, 34, 24, 2],⟨areaIndex (2,8,9),false,(2039/6250)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[6, 30, 31, 18, 11, 9, 48],⟨areaIndex (1,2,8),true,(68803/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(68803/500000)⟩, ⟨areaIndex (2,8,9),false,(2039/6250)⟩, ⟨areaIndex (2,7,8),true,(11971/125000)⟩,
   ⟨areaIndex (3,7,9),false,(30469/62500)⟩, ⟨areaIndex (2,7,9),false,(76053/200000)⟩, ⟨areaIndex (2,3,7),false,(211829/500000)⟩,
   ⟨areaIndex (1,5,7),true,(39361/200000)⟩, ⟨areaIndex (5,7,9),false,(45323/100000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩,
   ⟨areaIndex (2,7,9),true,(44603/200000)⟩, ⟨areaIndex (1,2,7),true,(58663/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[7, 31, 32, 19, 38, 9],⟨areaIndex (2,8,9),true,(37633/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,5,7, true⟩,[8, 32, 33, 20, 8],⟨areaIndex (5,7,8),false,(26723/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,5,9, false⟩,[9, 33, 34, 21, 9],⟨areaIndex (5,8,9),false,(14113/62500)⟩⟩, .regular ⟨.polynomial 13,[39, 22],⟨areaIndex (2,3,5),true,(11473/15625)⟩⟩,
   .regular ⟨.polynomial 0,[6, 35],⟨areaIndex (2,5,9),true,(347809/500000)⟩⟩, .regular ⟨.polynomial 14,[5, 51, 46],⟨areaIndex (1,2,3),true,(161803/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 50, 25],⟨areaIndex (1,5,8),true,(424227/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 9, 43],⟨areaIndex (2,3,7),true,(35221/125000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 7, 40],⟨areaIndex (2,5,8),false,(256261/500000)⟩⟩, .regular ⟨.polynomial 2,[1, 4, 49, 48, 20],⟨areaIndex (2,7,9),true,(56409/250000)⟩⟩,
   .regular ⟨.polynomial 18,[3, 41, 54, 42, 8],⟨areaIndex (1,8,9),true,(90001/500000)⟩⟩, .regular ⟨.polynomial 19,[52, 42, 10, 47, 34],⟨areaIndex (3,8,9),true,(67449/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(67449/500000)⟩, ⟨areaIndex (1,8,9),true,(90001/500000)⟩, ⟨areaIndex (2,7,9),true,(56409/250000)⟩,
   ⟨areaIndex (2,5,8),false,(256261/500000)⟩, ⟨areaIndex (2,3,7),true,(35221/125000)⟩, ⟨areaIndex (1,5,8),true,(424227/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(161803/500000)⟩, ⟨areaIndex (2,5,9),true,(347809/500000)⟩, ⟨areaIndex (2,3,5),true,(11473/15625)⟩,
   ⟨areaIndex (5,8,9),false,(14113/62500)⟩, ⟨areaIndex (5,7,8),false,(26723/100000)⟩, ⟨areaIndex (2,8,9),true,(37633/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 4,[43, 60, 44, 59, 26, 58, 41],⟨areaIndex (5,7,8),true,(3501/25000)⟩⟩, .regular ⟨.polynomial 20,[57, 8, 44, 25, 2, 52, 4],⟨areaIndex (1,7,9),true,(210793/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[53, 2, 28, 55, 9, 50, 18],⟨areaIndex (3,5,8),true,(7037/25000)⟩⟩, .regular ⟨.polynomial 22,[27, 46, 10, 59, 64, 2, 43],⟨areaIndex (2,7,8),true,(1103/10000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 47, 57, 2, 62, 6, 19],⟨areaIndex (1,2,8),true,(14499/100000)⟩⟩, .regular ⟨.polynomial 5,[13, 48, 56, 5, 9, 49, 18],⟨areaIndex (3,5,7),true,(328093/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 49, 57, 6, 10, 50, 26],⟨areaIndex (2,8,9),true,(200069/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 65, 60],⟨areaIndex (1,2,3),true,(33099/100000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 6, 34],⟨areaIndex (1,5,9),true,(36401/50000)⟩⟩, .regular ⟨.polynomial 7,[32, 47, 16],⟨areaIndex (3,5,9),false,(621587/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 6, 58],⟨areaIndex (2,3,7),true,(2963/10000)⟩⟩, .regular ⟨.polynomial 25,[28, 7, 59],⟨areaIndex (2,3,8),false,(110179/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(110179/500000)⟩, ⟨areaIndex (2,3,7),true,(2963/10000)⟩, ⟨areaIndex (3,5,9),false,(621587/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(36401/50000)⟩, ⟨areaIndex (1,2,3),true,(33099/100000)⟩, ⟨areaIndex (2,8,9),true,(200069/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(328093/1000000)⟩, ⟨areaIndex (1,2,8),true,(14499/100000)⟩, ⟨areaIndex (2,7,8),true,(1103/10000)⟩,
   ⟨areaIndex (3,5,8),true,(7037/25000)⟩, ⟨areaIndex (1,7,9),true,(210793/1000000)⟩, ⟨areaIndex (5,7,8),true,(3501/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[0, 5, 12],⟨areaIndex (2,3,9),true,(114609/1000000)⟩⟩, .regular ⟨.polynomial 27,[64, 9, 12],⟨areaIndex (2,5,8),true,(17167/50000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 14, 23],⟨areaIndex (3,5,9),true,(19057/100000)⟩⟩, .regular ⟨.polynomial 29,[63, 15, 58],⟨areaIndex (3,7,9),true,(160449/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 60, 59],⟨areaIndex (5,7,9),true,(8151/25000)⟩⟩, .regular ⟨.polynomial 11,[9],⟨areaIndex (1,2,5),true,(33099/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[41, 12, 69, 7, 5, 25],⟨areaIndex (2,7,9),true,(59749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[42, 13, 70, 8, 42],⟨areaIndex (3,5,7),false,(5177/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[43, 14, 71, 9, 57, 5],⟨areaIndex (5,7,9),false,(433483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[44, 18, 7, 74, 13, 3],⟨areaIndex (1,2,8),true,(2488/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[39, 70, 18, 75, 60, 38],⟨areaIndex (2,8,9),false,(156793/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[60, 6, 4, 74, 5, 14],⟨areaIndex (1,5,7),true,(221273/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(221273/1000000)⟩, ⟨areaIndex (2,8,9),false,(156793/500000)⟩, ⟨areaIndex (1,2,8),true,(2488/15625)⟩,
   ⟨areaIndex (5,7,9),false,(433483/1000000)⟩, ⟨areaIndex (3,5,7),false,(5177/10000)⟩, ⟨areaIndex (2,7,9),true,(59749/250000)⟩,
   ⟨areaIndex (1,2,5),true,(33099/100000)⟩, ⟨areaIndex (5,7,9),true,(8151/25000)⟩, ⟨areaIndex (3,7,9),true,(160449/500000)⟩,
   ⟨areaIndex (3,5,9),true,(19057/100000)⟩, ⟨areaIndex (2,5,8),true,(17167/50000)⟩, ⟨areaIndex (2,3,9),true,(114609/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[61, 7, 5, 75, 47, 11],⟨areaIndex (2,3,7),false,(207353/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[62, 8, 6, 76, 62],⟨areaIndex (2,7,9),false,(374647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[63, 9, 7, 77, 64, 16],⟨areaIndex (3,7,9),false,(461919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, false⟩,[6, 70, 71, 26, 18, 25],⟨areaIndex (1,8,9),true,(100707/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[7, 71, 72, 27, 35, 9],⟨areaIndex (2,8,9),true,(200513/1000000)⟩⟩, .regular ⟨.polynomial 13,[77, 28],⟨areaIndex (2,3,5),true,(73989/100000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 73],⟨areaIndex (2,5,9),true,(14203/20000)⟩⟩, .regular ⟨.polynomial 14,[9, 89, 84],⟨areaIndex (1,2,3),true,(21577/62500)⟩⟩,
   .regular ⟨.polynomial 30,[91, 8, 26],⟨areaIndex (1,3,5),true,(321183/500000)⟩⟩, .regular ⟨.polynomial 31,[91, 5, 33],⟨areaIndex (1,3,9),true,(6708/15625)⟩⟩,
   .regular ⟨.polynomial 32,[10, 32, 17],⟨areaIndex (1,5,9),true,(379053/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 18, 0, 86, 72],⟨areaIndex (1,5,7),true,(112399/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(112399/500000)⟩, ⟨areaIndex (1,5,9),true,(379053/500000)⟩, ⟨areaIndex (1,3,9),true,(6708/15625)⟩,
   ⟨areaIndex (1,3,5),true,(321183/500000)⟩, ⟨areaIndex (1,2,3),true,(21577/62500)⟩, ⟨areaIndex (2,5,9),true,(14203/20000)⟩,
   ⟨areaIndex (2,3,5),true,(73989/100000)⟩, ⟨areaIndex (2,8,9),true,(200513/1000000)⟩, ⟨areaIndex (1,8,9),true,(100707/500000)⟩,
   ⟨areaIndex (3,7,9),false,(461919/1000000)⟩, ⟨areaIndex (2,7,9),false,(374647/1000000)⟩, ⟨areaIndex (2,3,7),false,(207353/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 34,[25, 19, 87, 20, 16],⟨areaIndex (2,7,9),true,(244251/1000000)⟩⟩, .regular ⟨.polynomial 19,[90, 80, 8, 85, 72],⟨areaIndex (3,8,9),true,(140823/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[81, 5, 82, 97, 21, 96, 79],⟨areaIndex (5,7,8),true,(143941/1000000)⟩⟩, .regular ⟨.polynomial 35,[98, 8, 23, 21, 5, 90, 62],⟨areaIndex (1,7,9),true,(11697/50000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 2, 23, 93, 9, 88, 14],⟨areaIndex (3,5,8),true,(146087/500000)⟩⟩, .regular ⟨.polynomial 22,[23, 84, 10, 97, 102, 2, 81],⟨areaIndex (2,7,8),true,(11653/100000)⟩⟩,
   .regular ⟨.polynomial 23,[10, 85, 95, 2, 100, 5, 15],⟨areaIndex (1,2,8),true,(165783/1000000)⟩⟩, .regular ⟨.polynomial 5,[13, 86, 94, 5, 32, 87, 20],⟨areaIndex (3,5,7),true,(69813/200000)⟩⟩,
   .regular ⟨.polynomial 5,[14, 87, 95, 6, 33, 88, 24],⟨areaIndex (2,8,9),true,(211439/1000000)⟩⟩, .regular ⟨.polynomial 6,[2, 103, 98],⟨areaIndex (1,2,3),true,(351783/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 86, 15],⟨areaIndex (1,2,9),true,(47679/500000)⟩⟩, .regular ⟨.polynomial 24,[11, 7, 30],⟨areaIndex (1,5,9),true,(392389/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(392389/500000)⟩, ⟨areaIndex (1,2,9),true,(47679/500000)⟩, ⟨areaIndex (1,2,3),true,(351783/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(211439/1000000)⟩, ⟨areaIndex (3,5,7),true,(69813/200000)⟩, ⟨areaIndex (1,2,8),true,(165783/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(11653/100000)⟩, ⟨areaIndex (3,5,8),true,(146087/500000)⟩, ⟨areaIndex (1,7,9),true,(11697/50000)⟩,
   ⟨areaIndex (5,7,8),true,(143941/1000000)⟩, ⟨areaIndex (3,8,9),true,(140823/1000000)⟩, ⟨areaIndex (2,7,9),true,(244251/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[71, 86, 17],⟨areaIndex (3,5,9),false,(121411/200000)⟩⟩, .regular ⟨.polynomial 25,[102, 7, 97],⟨areaIndex (2,3,7),true,(30253/100000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 13, 34],⟨areaIndex (2,3,9),true,(150443/1000000)⟩⟩, .regular ⟨.polynomial 27,[102, 9, 12],⟨areaIndex (2,5,8),true,(353471/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 36, 31],⟨areaIndex (3,5,9),true,(739/3125)⟩⟩, .regular ⟨.polynomial 29,[101, 15, 96],⟨areaIndex (3,7,9),true,(326823/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 98, 97],⟨areaIndex (5,7,9),true,(329941/1000000)⟩⟩, .regular ⟨.polynomial 11,[9],⟨areaIndex (1,2,5),true,(351783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[79, 12, 107, 6, 5, 25],⟨areaIndex (2,7,9),true,(31537/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[80, 13, 108, 7, 80],⟨areaIndex (3,5,7),false,(51147/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[81, 14, 109, 8, 95, 5],⟨areaIndex (5,7,9),false,(105831/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[82, 18, 7, 112, 13, 3],⟨areaIndex (1,2,8),true,(34633/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(34633/200000)⟩, ⟨areaIndex (5,7,9),false,(105831/250000)⟩, ⟨areaIndex (3,5,7),false,(51147/100000)⟩,
   ⟨areaIndex (2,7,9),true,(31537/125000)⟩, ⟨areaIndex (1,2,5),true,(351783/1000000)⟩, ⟨areaIndex (5,7,9),true,(329941/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(326823/1000000)⟩, ⟨areaIndex (3,5,9),true,(739/3125)⟩, ⟨areaIndex (2,5,8),true,(353471/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(150443/1000000)⟩, ⟨areaIndex (2,3,7),true,(30253/100000)⟩, ⟨areaIndex (3,5,9),false,(121411/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[35, 108, 18, 113, 98, 34],⟨areaIndex (2,8,9),false,(310241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[98, 6, 4, 112, 5, 13],⟨areaIndex (1,5,7),true,(119097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[99, 7, 5, 113, 85, 11],⟨areaIndex (2,3,7),false,(406049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[100, 8, 6, 114, 100],⟨areaIndex (2,7,9),false,(185373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[101, 9, 7, 115, 102, 15],⟨areaIndex (3,7,9),false,(113523/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, false⟩,[6, 108, 109, 26, 17, 25],⟨areaIndex (1,8,9),true,(111901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[7, 109, 110, 27, 117, 2],⟨areaIndex (2,7,8),false,(187417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,5,9, false⟩,[8, 110, 111, 28, 8],⟨areaIndex (5,8,9),false,(186383/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[26, 111],⟨areaIndex (2,5,9),true,(35819/50000)⟩⟩, .regular ⟨.polynomial 14,[9, 127, 122],⟨areaIndex (1,2,3),true,(71833/200000)⟩⟩,
   .regular ⟨.polynomial 30,[129, 8, 26],⟨areaIndex (1,3,5),true,(680259/1000000)⟩⟩, .regular ⟨.polynomial 31,[129, 5, 33],⟨areaIndex (1,3,9),true,(3661/8000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3661/8000)⟩, ⟨areaIndex (1,3,5),true,(680259/1000000)⟩, ⟨areaIndex (1,2,3),true,(71833/200000)⟩,
   ⟨areaIndex (2,5,9),true,(35819/50000)⟩, ⟨areaIndex (5,8,9),false,(186383/1000000)⟩, ⟨areaIndex (2,7,8),false,(187417/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(111901/500000)⟩, ⟨areaIndex (3,7,9),false,(113523/250000)⟩, ⟨areaIndex (2,7,9),false,(185373/500000)⟩,
   ⟨areaIndex (2,3,7),false,(406049/1000000)⟩, ⟨areaIndex (1,5,7),true,(119097/500000)⟩, ⟨areaIndex (2,8,9),false,(310241/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[10, 32, 17],⟨areaIndex (1,5,9),true,(32083/40000)⟩⟩, .regular ⟨.polynomial 39,[23, 124, 29],⟨areaIndex (2,3,5),true,(148919/200000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 19, 1, 125, 111],⟨areaIndex (1,5,7),true,(240221/1000000)⟩⟩, .regular ⟨.polynomial 34,[25, 20, 126, 21, 17],⟨areaIndex (2,7,9),true,(254583/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[129, 119, 31, 124, 9],⟨areaIndex (3,8,9),true,(37767/250000)⟩⟩, .regular ⟨.polynomial 4,[120, 6, 121, 136, 22, 135, 118],⟨areaIndex (5,7,8),true,(149609/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[137, 9, 24, 22, 6, 129, 101],⟨areaIndex (1,7,9),true,(7723/31250)⟩⟩, .regular ⟨.polynomial 21,[130, 2, 24, 132, 10, 127, 15],⟨areaIndex (3,5,8),true,(300359/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 123, 11, 136, 33, 2, 120],⟨areaIndex (2,7,8),true,(60059/500000)⟩⟩, .regular ⟨.polynomial 23,[11, 124, 134, 2, 139, 5, 16],⟨areaIndex (1,2,8),true,(22039/125000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 125, 133, 5, 32, 126, 21],⟨areaIndex (3,5,7),true,(179589/500000)⟩⟩, .regular ⟨.polynomial 5,[9, 126, 134, 6, 33, 127, 25],⟨areaIndex (2,8,9),true,(108933/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(108933/500000)⟩, ⟨areaIndex (3,5,7),true,(179589/500000)⟩, ⟨areaIndex (1,2,8),true,(22039/125000)⟩,
   ⟨areaIndex (2,7,8),true,(60059/500000)⟩, ⟨areaIndex (3,5,8),true,(300359/1000000)⟩, ⟨areaIndex (1,7,9),true,(7723/31250)⟩,
   ⟨areaIndex (5,7,8),true,(149609/1000000)⟩, ⟨areaIndex (3,8,9),true,(37767/250000)⟩, ⟨areaIndex (2,7,9),true,(254583/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(240221/1000000)⟩, ⟨areaIndex (2,3,5),true,(148919/200000)⟩, ⟨areaIndex (1,5,9),true,(32083/40000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 6,[2, 142, 137],⟨areaIndex (1,2,3),true,(45289/125000)⟩⟩, .regular ⟨.polynomial 36,[29, 125, 16],⟨areaIndex (1,2,9),true,(122381/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 7, 31],⟨areaIndex (1,5,9),true,(408649/500000)⟩⟩, .regular ⟨.polynomial 7,[110, 125, 18],⟨areaIndex (3,5,9),false,(24033/40000)⟩⟩,
   .regular ⟨.polynomial 25,[141, 7, 136],⟨areaIndex (2,3,7),true,(153059/500000)⟩⟩, .regular ⟨.polynomial 25,[26, 8, 137],⟨areaIndex (2,3,8),false,(192931/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[0, 6, 13],⟨areaIndex (2,3,9),true,(176003/1000000)⟩⟩, .regular ⟨.polynomial 27,[142, 10, 13],⟨areaIndex (2,5,8),true,(362727/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 15, 24],⟨areaIndex (3,5,9),true,(66261/250000)⟩⟩, .regular ⟨.polynomial 29,[141, 16, 136],⟨areaIndex (3,7,9),true,(84267/250000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 138, 137],⟨areaIndex (5,7,9),true,(335609/1000000)⟩⟩, .regular ⟨.polynomial 11,[10],⟨areaIndex (1,2,5),true,(45289/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(45289/125000)⟩, ⟨areaIndex (5,7,9),true,(335609/1000000)⟩, ⟨areaIndex (3,7,9),true,(84267/250000)⟩,
   ⟨areaIndex (3,5,9),true,(66261/250000)⟩, ⟨areaIndex (2,5,8),true,(362727/1000000)⟩, ⟨areaIndex (2,3,9),true,(176003/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(192931/1000000)⟩, ⟨areaIndex (2,3,7),true,(153059/500000)⟩, ⟨areaIndex (3,5,9),false,(24033/40000)⟩,
   ⟨areaIndex (1,5,9),true,(408649/500000)⟩, ⟨areaIndex (1,2,9),true,(122381/1000000)⟩, ⟨areaIndex (1,2,3),true,(45289/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[119, 13, 147, 7, 11, 0],⟨areaIndex (1,2,7),true,(19929/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[120, 14, 148, 8, 6, 28],⟨areaIndex (2,7,9),true,(259829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[121, 15, 149, 9, 121],⟨areaIndex (3,5,7),false,(253941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[122, 16, 150, 10, 136, 6],⟨areaIndex (5,7,9),false,(83451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[37, 148, 19, 153, 138, 36],⟨areaIndex (2,8,9),false,(19201/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[138, 6, 3, 152, 5, 14],⟨areaIndex (1,5,7),true,(248969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[139, 7, 4, 153, 125, 11],⟨areaIndex (2,3,7),false,(396577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[140, 8, 5, 154, 140],⟨areaIndex (2,7,9),false,(182539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[141, 9, 6, 155, 142, 16],⟨areaIndex (3,7,9),false,(449821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,1,2, false⟩,[0, 148, 28, 153, 20, 8, 19],⟨areaIndex (1,2,8),true,(184429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, false⟩,[6, 149, 150, 28, 19, 27],⟨areaIndex (1,8,9),true,(118623/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[7, 150, 151, 29, 158, 3],⟨areaIndex (2,7,8),false,(181609/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(181609/1000000)⟩, ⟨areaIndex (1,8,9),true,(118623/500000)⟩, ⟨areaIndex (1,2,8),true,(184429/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(449821/1000000)⟩, ⟨areaIndex (2,7,9),false,(182539/500000)⟩, ⟨areaIndex (2,3,7),false,(396577/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(248969/1000000)⟩, ⟨areaIndex (2,8,9),false,(19201/62500)⟩, ⟨areaIndex (5,7,9),false,(83451/200000)⟩,
   ⟨areaIndex (3,5,7),false,(253941/500000)⟩, ⟨areaIndex (2,7,9),true,(259829/1000000)⟩, ⟨areaIndex (1,2,7),true,(19929/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,5,9, false⟩,[8, 151, 152, 30, 8],⟨areaIndex (5,8,9),false,(87323/500000)⟩⟩, .regular ⟨.polynomial 0,[28, 152],⟨areaIndex (2,5,9),true,(22499/31250)⟩⟩,
   .regular ⟨.polynomial 14,[4, 168, 163],⟨areaIndex (1,2,3),true,(370429/1000000)⟩⟩, .regular ⟨.polynomial 30,[170, 9, 28],⟨areaIndex (1,3,5),true,(701147/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[170, 5, 35],⟨areaIndex (1,3,9),true,(240657/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 34, 18],⟨areaIndex (1,5,9),true,(415857/500000)⟩⟩,
   .regular ⟨.polynomial 39,[25, 165, 31],⟨areaIndex (2,3,5),true,(94787/125000)⟩⟩, .regular ⟨.polynomial 40,[4, 23, 19, 168, 138],⟨areaIndex (1,2,8),true,(185291/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[20, 21, 2, 167, 153],⟨areaIndex (1,5,7),true,(125329/500000)⟩⟩, .regular ⟨.polynomial 19,[170, 160, 33, 165, 9],⟨areaIndex (3,8,9),true,(159191/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[161, 6, 162, 177, 23, 176, 159],⟨areaIndex (5,7,8),true,(15321/100000)⟩⟩, .regular ⟨.polynomial 35,[178, 9, 25, 23, 6, 170, 142],⟨areaIndex (1,7,9),true,(12891/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(12891/50000)⟩, ⟨areaIndex (5,7,8),true,(15321/100000)⟩, ⟨areaIndex (3,8,9),true,(159191/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(125329/500000)⟩, ⟨areaIndex (1,2,8),true,(185291/1000000)⟩, ⟨areaIndex (2,3,5),true,(94787/125000)⟩,
   ⟨areaIndex (1,5,9),true,(415857/500000)⟩, ⟨areaIndex (1,3,9),true,(240657/500000)⟩, ⟨areaIndex (1,3,5),true,(701147/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(370429/1000000)⟩, ⟨areaIndex (2,5,9),true,(22499/31250)⟩, ⟨areaIndex (5,8,9),false,(87323/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[171, 2, 25, 173, 10, 168, 16],⟨areaIndex (3,5,8),true,(6189/20000)⟩⟩, .regular ⟨.polynomial 22,[25, 164, 11, 177, 35, 2, 161],⟨areaIndex (2,7,8),true,(63123/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 165, 173, 4, 33, 166, 21],⟨areaIndex (3,5,7),true,(46301/125000)⟩⟩, .regular ⟨.polynomial 5,[8, 166, 174, 5, 34, 167, 24],⟨areaIndex (2,8,9),true,(112029/500000)⟩⟩,
   .regular ⟨.polynomial 6,[8, 182, 177],⟨areaIndex (1,2,3),true,(371291/1000000)⟩⟩, .regular ⟨.polynomial 36,[29, 165, 15],⟨areaIndex (1,2,9),true,(68249/500000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 6, 31],⟨areaIndex (1,5,9),true,(844087/1000000)⟩⟩, .regular ⟨.polynomial 25,[180, 5, 175],⟨areaIndex (2,3,7),true,(156123/500000)⟩⟩,
   .regular ⟨.polynomial 25,[25, 6, 176],⟨areaIndex (2,3,8),false,(177331/1000000)⟩⟩, .regular ⟨.polynomial 26,[0, 5, 11],⟨areaIndex (2,3,9),true,(102959/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 12, 21],⟨areaIndex (3,5,9),true,(58799/200000)⟩⟩, .regular ⟨.polynomial 9,[12, 175, 174],⟨areaIndex (5,7,9),true,(33921/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(33921/100000)⟩, ⟨areaIndex (3,5,9),true,(58799/200000)⟩, ⟨areaIndex (2,3,9),true,(102959/500000)⟩,
   ⟨areaIndex (2,3,8),false,(177331/1000000)⟩, ⟨areaIndex (2,3,7),true,(156123/500000)⟩, ⟨areaIndex (1,5,9),true,(844087/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(68249/500000)⟩, ⟨areaIndex (1,2,3),true,(371291/1000000)⟩, ⟨areaIndex (2,8,9),true,(112029/500000)⟩,
   ⟨areaIndex (3,5,7),true,(46301/125000)⟩, ⟨areaIndex (2,7,8),true,(63123/500000)⟩, ⟨areaIndex (3,5,8),true,(6189/20000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 11,[7],⟨areaIndex (1,2,5),true,(371291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,5, false⟩,[173, 1, 13, 16, 0, 170],⟨areaIndex (2,5,7),false,(79751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[157, 11, 185, 6, 9, 1],⟨areaIndex (1,2,7),true,(41473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[158, 12, 186, 7, 5, 25],⟨areaIndex (2,7,9),true,(268971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[159, 13, 187, 8, 159],⟨areaIndex (3,5,7),false,(250877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[160, 14, 188, 9, 174, 6],⟨areaIndex (5,7,9),false,(102231/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,2,9, true⟩,[35, 186, 16, 191, 176, 34],⟨areaIndex (2,8,9),false,(303427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[176, 7, 3, 190, 6, 12],⟨areaIndex (1,5,7),true,(257589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[177, 8, 4, 191, 163, 10],⟨areaIndex (2,3,7),false,(97239/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[178, 9, 5, 192, 178],⟨areaIndex (2,7,9),false,(361477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[4, 185, 186, 23, 9, 7, 16],⟨areaIndex (1,2,8),true,(196581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, false⟩,[5, 186, 187, 24, 9, 180],⟨areaIndex (2,5,8),false,(58619/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(58619/125000)⟩, ⟨areaIndex (1,2,8),true,(196581/1000000)⟩, ⟨areaIndex (2,7,9),false,(361477/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(97239/250000)⟩, ⟨areaIndex (1,5,7),true,(257589/1000000)⟩, ⟨areaIndex (2,8,9),false,(303427/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(102231/250000)⟩, ⟨areaIndex (3,5,7),false,(250877/500000)⟩, ⟨areaIndex (2,7,9),true,(268971/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(41473/250000)⟩, ⟨areaIndex (2,5,7),false,(79751/500000)⟩, ⟨areaIndex (1,2,5),true,(371291/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[6, 187, 188, 25, 195, 2],⟨areaIndex (2,7,8),false,(43977/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,9, false⟩,[7, 188, 189, 26, 35, 9],⟨areaIndex (2,8,9),true,(22491/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,5,9, false⟩,[8, 189, 190, 27, 8],⟨areaIndex (5,8,9),false,(81357/500000)⟩⟩, .regular ⟨.polynomial 0,[25, 190],⟨areaIndex (2,5,9),true,(45381/62500)⟩⟩,
   .regular ⟨.polynomial 14,[5, 206, 201],⟨areaIndex (1,2,3),true,(382581/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 29, 17],⟨areaIndex (1,5,9),true,(854619/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[190, 10, 18],⟨areaIndex (1,7,9),false,(348983/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 202, 28],⟨areaIndex (2,3,5),true,(387827/500000)⟩⟩,
   .regular ⟨.polynomial 33,[19, 20, 2, 203, 189],⟨areaIndex (1,5,7),true,(258823/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 196, 209, 21, 2],⟨areaIndex (5,7,8),true,(19921/125000)⟩⟩,
   .regular ⟨.polynomial 19,[207, 197, 8, 202, 9],⟨areaIndex (3,8,9),true,(84037/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 198, 35, 199, 17],⟨areaIndex (1,8,9),true,(252997/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(252997/1000000)⟩, ⟨areaIndex (3,8,9),true,(84037/500000)⟩, ⟨areaIndex (5,7,8),true,(19921/125000)⟩,
   ⟨areaIndex (1,5,7),true,(258823/1000000)⟩, ⟨areaIndex (2,3,5),true,(387827/500000)⟩, ⟨areaIndex (1,7,9),false,(348983/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(854619/1000000)⟩, ⟨areaIndex (1,2,3),true,(382581/1000000)⟩, ⟨areaIndex (2,5,9),true,(45381/62500)⟩,
   ⟨areaIndex (5,8,9),false,(81357/500000)⟩, ⟨areaIndex (2,8,9),true,(22491/100000)⟩, ⟨areaIndex (2,7,8),false,(43977/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[212, 8, 199, 23, 0, 207, 12],⟨areaIndex (1,7,9),true,(1339/5000)⟩⟩, .regular ⟨.polynomial 21,[208, 2, 25, 210, 9, 205, 15],⟨areaIndex (3,5,8),true,(317321/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 201, 10, 214, 32, 4, 198],⟨areaIndex (2,7,8),true,(32727/250000)⟩⟩, .regular ⟨.polynomial 5,[7, 202, 210, 4, 31, 203, 20],⟨areaIndex (3,5,7),true,(192477/500000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 203, 211, 5, 32, 204, 23],⟨areaIndex (2,8,9),true,(116397/500000)⟩⟩, .regular ⟨.polynomial 36,[28, 201, 13],⟨areaIndex (1,2,9),true,(30321/200000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 5, 30],⟨areaIndex (1,5,9),true,(865833/1000000)⟩⟩, .regular ⟨.polynomial 25,[216, 4, 211],⟨areaIndex (2,3,7),true,(79227/250000)⟩⟩,
   .regular ⟨.polynomial 25,[23, 5, 212],⟨areaIndex (2,3,8),false,(20631/125000)⟩⟩, .regular ⟨.polynomial 26,[0, 4, 10],⟨areaIndex (2,3,9),true,(11791/50000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 11, 19],⟨areaIndex (3,5,9),true,(322681/1000000)⟩⟩, .regular ⟨.polynomial 29,[215, 12, 210],⟨areaIndex (3,7,9),true,(177037/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(177037/500000)⟩, ⟨areaIndex (3,5,9),true,(322681/1000000)⟩, ⟨areaIndex (2,3,9),true,(11791/50000)⟩,
   ⟨areaIndex (2,3,8),false,(20631/125000)⟩, ⟨areaIndex (2,3,7),true,(79227/250000)⟩, ⟨areaIndex (1,5,9),true,(865833/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(30321/200000)⟩, ⟨areaIndex (2,8,9),true,(116397/500000)⟩, ⟨areaIndex (3,5,7),true,(192477/500000)⟩,
   ⟨areaIndex (2,7,8),true,(32727/250000)⟩, ⟨areaIndex (3,5,8),true,(317321/1000000)⟩, ⟨areaIndex (1,7,9),true,(1339/5000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 9,[14, 212, 211],⟨areaIndex (5,7,9),true,(43171/125000)⟩⟩, .regular ⟨.polynomial 11,[20],⟨areaIndex (1,2,5),true,(382581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[210, 1, 13, 17, 210],⟨areaIndex (1,5,7),false,(166307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,5, false⟩,[211, 2, 14, 18, 1, 208],⟨areaIndex (2,5,7),false,(139419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[195, 12, 223, 8, 23, 2],⟨areaIndex (1,2,7),true,(86451/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[196, 13, 224, 9, 7, 25],⟨areaIndex (2,7,9),true,(277879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[197, 14, 225, 10, 197],⟨areaIndex (3,5,7),false,(124273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[198, 15, 226, 11, 212, 8],⟨areaIndex (5,7,9),false,(25119/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[213, 7, 2, 227, 6, 13],⟨areaIndex (1,5,7),true,(267931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[214, 8, 3, 228, 214],⟨areaIndex (2,7,9),false,(355319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,2, false⟩,[2, 221, 222, 24, 8, 5, 16],⟨areaIndex (1,2,8),true,(10499/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, false⟩,[3, 222, 223, 25, 8, 219],⟨areaIndex (1,5,8),false,(585043/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(585043/1000000)⟩, ⟨areaIndex (1,2,8),true,(10499/50000)⟩, ⟨areaIndex (2,7,9),false,(355319/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(267931/1000000)⟩, ⟨areaIndex (5,7,9),false,(25119/62500)⟩, ⟨areaIndex (3,5,7),false,(124273/250000)⟩,
   ⟨areaIndex (2,7,9),true,(277879/1000000)⟩, ⟨areaIndex (1,2,7),true,(86451/500000)⟩, ⟨areaIndex (2,5,7),false,(139419/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(166307/500000)⟩, ⟨areaIndex (1,2,5),true,(382581/1000000)⟩, ⟨areaIndex (5,7,9),true,(43171/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, false⟩,[4, 223, 224, 26, 8, 217],⟨areaIndex (2,5,8),false,(458633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,7, false⟩,[5, 224, 225, 27, 232, 3],⟨areaIndex (2,7,8),false,(169359/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[23, 225],⟨areaIndex (2,5,9),true,(365379/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 241, 236],⟨areaIndex (1,2,3),true,(19799/50000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 27, 15],⟨areaIndex (1,5,9),true,(881099/1000000)⟩⟩, .regular ⟨.polynomial 32,[225, 8, 16],⟨areaIndex (1,7,9),false,(332483/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[22, 237, 26],⟨areaIndex (2,3,5),true,(397431/500000)⟩⟩, .regular ⟨.polynomial 33,[17, 18, 2, 238, 224],⟨areaIndex (1,5,7),true,(6743/25000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 231, 244, 19, 2],⟨areaIndex (5,7,8),true,(10753/62500)⟩⟩, .regular ⟨.polynomial 34,[25, 20, 240, 21, 11],⟨areaIndex (3,5,7),true,(200353/500000)⟩⟩,
   .regular ⟨.polynomial 19,[243, 233, 29, 238, 8],⟨areaIndex (3,8,9),true,(178903/1000000)⟩⟩, .regular ⟨.polynomial 42,[6, 234, 34, 235, 15],⟨areaIndex (1,8,9),true,(265853/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(265853/1000000)⟩, ⟨areaIndex (3,8,9),true,(178903/1000000)⟩, ⟨areaIndex (3,5,7),true,(200353/500000)⟩,
   ⟨areaIndex (5,7,8),true,(10753/62500)⟩, ⟨areaIndex (1,5,7),true,(6743/25000)⟩, ⟨areaIndex (2,3,5),true,(397431/500000)⟩,
   ⟨areaIndex (1,7,9),false,(332483/1000000)⟩, ⟨areaIndex (1,5,9),true,(881099/1000000)⟩, ⟨areaIndex (1,2,3),true,(19799/50000)⟩,
   ⟨areaIndex (2,5,9),true,(365379/500000)⟩, ⟨areaIndex (2,7,8),false,(169359/1000000)⟩, ⟨areaIndex (2,5,8),false,(458633/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[248, 9, 235, 22, 0, 243, 11],⟨areaIndex (1,7,9),true,(279667/1000000)⟩⟩, .regular ⟨.polynomial 21,[244, 2, 24, 246, 10, 241, 15],⟨areaIndex (3,5,8),true,(328487/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 237, 11, 250, 32, 5, 234],⟨areaIndex (2,7,8),true,(68527/500000)⟩⟩, .regular ⟨.polynomial 5,[8, 238, 246, 4, 31, 239, 20],⟨areaIndex (2,8,9),true,(241469/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[26, 236, 13],⟨areaIndex (1,2,9),true,(167557/1000000)⟩⟩, .regular ⟨.polynomial 43,[9, 253, 8],⟨areaIndex (1,5,8),true,(33423/62500)⟩⟩,
   .regular ⟨.polynomial 24,[10, 5, 29],⟨areaIndex (1,5,9),true,(178951/200000)⟩⟩, .regular ⟨.polynomial 44,[1, 239, 7],⟨areaIndex (5,8,9),false,(145161/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[253, 5, 248],⟨areaIndex (2,3,7),true,(161527/500000)⟩⟩, .regular ⟨.polynomial 27,[252, 6, 12],⟨areaIndex (2,5,8),true,(201051/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 6, 246],⟨areaIndex (2,5,9),true,(736571/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 12, 3],⟨areaIndex (3,5,9),true,(362229/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(362229/1000000)⟩, ⟨areaIndex (2,5,9),true,(736571/1000000)⟩, ⟨areaIndex (2,5,8),true,(201051/500000)⟩,
   ⟨areaIndex (2,3,7),true,(161527/500000)⟩, ⟨areaIndex (5,8,9),false,(145161/1000000)⟩, ⟨areaIndex (1,5,9),true,(178951/200000)⟩,
   ⟨areaIndex (1,5,8),true,(33423/62500)⟩, ⟨areaIndex (1,2,9),true,(167557/1000000)⟩, ⟨areaIndex (2,8,9),true,(241469/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(68527/500000)⟩, ⟨areaIndex (3,5,8),true,(328487/1000000)⟩, ⟨areaIndex (1,7,9),true,(279667/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 9,[15, 248, 247],⟨areaIndex (5,7,9),true,(11189/31250)⟩⟩, .regular ⟨.polynomial 11,[21],⟨areaIndex (1,2,5),true,(19799/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[26, 17, 262, 18, 9, 3, 10],⟨areaIndex (2,7,9),true,(73021/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[247, 2, 14, 19, 247],⟨areaIndex (1,5,7),false,(308067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[231, 18, 259, 7, 245, 4],⟨areaIndex (5,7,9),false,(39247/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,5, true⟩,[246, 4, 2, 260, 3, 10],⟨areaIndex (1,5,7),true,(283477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, false⟩,[1, 253, 254, 21, 2, 250],⟨areaIndex (1,5,8),false,(114111/200000)⟩⟩, .regular ⟨.polynomial 15,[0, 1, 267],⟨areaIndex (5,7,8),false,(97039/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 19, 7],⟨areaIndex (1,5,9),true,(115149/125000)⟩⟩, .regular ⟨.polynomial 32,[253, 3, 8],⟨areaIndex (1,7,9),false,(304257/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 9, 1, 265, 251],⟨areaIndex (1,5,7),true,(143287/500000)⟩⟩, .regular ⟨.polynomial 41,[0, 258, 271, 10, 3],⟨areaIndex (1,7,9),true,(61779/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(61779/200000)⟩, ⟨areaIndex (1,5,7),true,(143287/500000)⟩, ⟨areaIndex (1,7,9),false,(304257/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(115149/125000)⟩, ⟨areaIndex (5,7,8),false,(97039/500000)⟩, ⟨areaIndex (1,5,8),false,(114111/200000)⟩,
   ⟨areaIndex (1,5,7),true,(283477/1000000)⟩, ⟨areaIndex (5,7,9),false,(39247/100000)⟩, ⟨areaIndex (1,5,7),false,(308067/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(73021/250000)⟩, ⟨areaIndex (1,2,5),true,(19799/50000)⟩, ⟨areaIndex (5,7,9),true,(11189/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb10 := replay_sound hs hx hr hb9 steps9_checked
  have hb11 := replay_sound hs hx hr hb10 steps10_checked
  have hb12 := replay_sound hs hx hr hb11 steps11_checked
  have hb13 := replay_sound hs hx hr hb12 steps12_checked
  have hb14 := replay_sound hs hx hr hb13 steps13_checked
  have hb15 := replay_sound hs hx hr hb14 steps14_checked
  have hb16 := replay_sound hs hx hr hb15 steps15_checked
  have hb17 := replay_sound hs hx hr hb16 steps16_checked
  have hb18 := replay_sound hs hx hr hb17 steps17_checked
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (1,7,9)) (low := (61779/200000))
    (high := (304257/1000000)) hb21
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmpmmppStage0
