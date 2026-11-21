module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(838053/1000000)), ((105659/1000000),(28713/50000)), ((206633/500000),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((198659/1000000),(907/1000)), ((119811/1000000),(333687/500000)), ((198659/1000000),(907/1000)), ((179717/500000),(907/1000)), ((148327/250000),(1)), ((119813/1000000),(748499/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,3,8) true, Bracket.fact (0,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(30274035889/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (212224997253/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (30274035889/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 3 1 2 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 0 1 3 4

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 7 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 0 1 3 4

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (1,2,7,8)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (3,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,4,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,5,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 1 8 0 2 3 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation33 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,0,1,2,4⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 7 1 3 4 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,3,5,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,3,8) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,8) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 7 2 3 4 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,2,3,4)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (2,4,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,5,7,8)

def clause48 : Clause := [(relation48.index facts true).getD []]

def terms49 : SignedPoly := [((-1),[(1,4,7),(4,5,7)]), ((1023/1000),[(1,4,7)]), ((-1023/1000),[(1,5,7)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 1) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation50 : Relation := .fan (2,4,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨8,1,2,5,7⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 5 0 2 3 4

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (0,2,3,7)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (1,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,3,5) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,8) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 3 7 0 1 2 4

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,3,4,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,3,4) 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 3 7 0 1 2 5

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 7 8 0 1 2 4

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 7 8 0 1 2 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,2,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,2,3,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨1,0,2,4,8⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 8 0 3 4 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 2 7 1 3 4 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 2 7 3 4 5 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 3 4 1 2 7 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 22, 8],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 1,[1, 14, 9],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[31, 11, 25, 20, 4],⟨areaIndex (1,3,7),true,(12569/100000)⟩⟩, .regular ⟨.polynomial 3,[29, 12, 26, 18, 5],⟨areaIndex (2,3,7),true,(155629/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 2, 30, 12, 19],⟨areaIndex (0,3,8),false,(14287/25000)⟩⟩, .regular ⟨.polynomial 5,[30, 15, 26, 20, 7],⟨areaIndex (2,4,5),true,(15891/125000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 14, 30, 19, 6],⟨areaIndex (0,4,8),true,(240357/1000000)⟩⟩, .regular ⟨.polynomial 7,[27, 15, 25, 20, 7],⟨areaIndex (1,4,8),true,(46729/200000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 14, 20, 16, 6],⟨areaIndex (4,5,8),true,(21021/200000)⟩⟩, .regular ⟨.polynomial 9,[20, 38, 25, 35, 28, 32, 4],⟨areaIndex (1,2,7),true,(21881/200000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 24, 34, 0, 38, 6, 11],⟨areaIndex (0,2,7),true,(23799/200000)⟩⟩, .regular ⟨.polynomial 11,[35, 22, 19, 0, 33, 25, 10],⟨areaIndex (2,3,7),true,(212949/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(212949/1000000)⟩, ⟨areaIndex (0,2,7),true,(23799/200000)⟩, ⟨areaIndex (1,2,7),true,(21881/200000)⟩,
   ⟨areaIndex (4,5,8),true,(21021/200000)⟩, ⟨areaIndex (1,4,8),true,(46729/200000)⟩, ⟨areaIndex (0,4,8),true,(240357/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(15891/125000)⟩, ⟨areaIndex (0,3,8),false,(14287/25000)⟩, ⟨areaIndex (2,3,7),true,(155629/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(12569/100000)⟩, ⟨areaIndex (2,3,8),false,(246867/500000)⟩, ⟨areaIndex (0,4,8),false,(4769/10000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[41, 16, 36, 28, 40, 17, 13],⟨areaIndex (0,7,8),true,(49433/500000)⟩⟩, .regular ⟨.polynomial 13,[15, 6, 21],⟨areaIndex (0,3,8),false,(515543/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[37, 1, 19],⟨areaIndex (0,3,8),true,(142433/500000)⟩⟩, .regular ⟨.polynomial 15,[5, 31, 26],⟨areaIndex (1,2,8),true,(59081/200000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 8, 24],⟨areaIndex (1,3,8),false,(35481/62500)⟩⟩, .regular ⟨.polynomial 17,[14, 33, 22],⟨areaIndex (1,3,8),true,(31169/100000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 24, 9],⟨areaIndex (3,4,5),true,(58221/200000)⟩⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 2] ⟨areaIndex (1,2,3),true,(5259/40000)⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (1,2,5),true,(5259/40000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(141779/200000)⟩⟩,
   .regular ⟨.polynomial 22,[37],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[25, 31, 16, 8, 25],⟨areaIndex (0,4,8),false,(235517/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(235517/500000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(141779/200000)⟩,
   ⟨areaIndex (1,2,5),true,(5259/40000)⟩, ⟨areaIndex (1,2,3),true,(5259/40000)⟩, ⟨areaIndex (3,4,5),true,(58221/200000)⟩,
   ⟨areaIndex (1,3,8),true,(31169/100000)⟩, ⟨areaIndex (1,3,8),false,(35481/62500)⟩, ⟨areaIndex (1,2,8),true,(59081/200000)⟩,
   ⟨areaIndex (0,3,8),true,(142433/500000)⟩, ⟨areaIndex (0,3,8),false,(515543/1000000)⟩, ⟨areaIndex (0,7,8),true,(49433/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[26, 32, 17, 9, 50, 39],⟨areaIndex (2,3,8),true,(259419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[11, 30, 12, 48, 55, 5, 9],⟨areaIndex (1,2,7),true,(13689/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[27, 34, 18, 8, 5, 4, 3],⟨areaIndex (2,5,8),false,(481093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[27, 35, 40, 2, 57, 56, 55],⟨areaIndex (0,1,8),true,(115517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[28, 36, 41, 3, 54, 30],⟨areaIndex (0,3,8),false,(458117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[29, 37, 42, 4, 9, 30],⟨areaIndex (1,3,8),false,(247963/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[30, 38, 43, 5, 24, 11],⟨areaIndex (4,5,8),true,(10747/100000)⟩⟩, .regular ⟨.polynomial 23,[18, 35],⟨areaIndex (0,3,4),true,(174679/250000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 48, 43],⟨areaIndex (1,2,8),true,(32289/100000)⟩⟩, .regular ⟨.polynomial 25,[41, 39, 2],⟨areaIndex (3,4,5),true,(29347/100000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 47, 1, 28, 7],⟨areaIndex (1,2,4),true,(161569/1000000)⟩⟩, .regular ⟨.polynomial 27,[63, 50, 3, 0, 36],⟨areaIndex (0,2,4),true,(104109/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(104109/500000)⟩, ⟨areaIndex (1,2,4),true,(161569/1000000)⟩, ⟨areaIndex (3,4,5),true,(29347/100000)⟩,
   ⟨areaIndex (1,2,8),true,(32289/100000)⟩, ⟨areaIndex (0,3,4),true,(174679/250000)⟩, ⟨areaIndex (4,5,8),true,(10747/100000)⟩,
   ⟨areaIndex (1,3,8),false,(247963/500000)⟩, ⟨areaIndex (0,3,8),false,(458117/1000000)⟩, ⟨areaIndex (0,1,8),true,(115517/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(481093/1000000)⟩, ⟨areaIndex (1,2,7),true,(13689/100000)⟩, ⟨areaIndex (2,3,8),true,(259419/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 28,[64, 2, 57, 54, 38],⟨areaIndex (1,4,5),true,(112557/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 3, 58, 52, 39],⟨areaIndex (2,4,5),true,(37003/250000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 46, 6, 51, 38],⟨areaIndex (0,4,8),true,(123771/500000)⟩⟩, .regular ⟨.polynomial 29,[40, 16, 2, 54, 5],⟨areaIndex (1,2,4),false,(666351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 48, 58, 53, 40],⟨areaIndex (1,4,8),true,(241011/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 49, 54, 7, 41],⟨areaIndex (4,5,8),true,(27619/250000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 71, 58, 68, 9, 65, 13],⟨areaIndex (1,2,7),true,(36347/250000)⟩⟩, .regular ⟨.polynomial 31,[69, 59, 31, 15, 66, 10, 13],⟨areaIndex (0,2,7),true,(155571/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[12, 55, 52, 0, 29, 58, 20],⟨areaIndex (2,3,7),true,(14057/62500)⟩⟩, .regular ⟨.polynomial 12,[74, 49, 13, 61, 73, 50, 46],⟨areaIndex (0,7,8),true,(99357/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 0, 51],⟨areaIndex (0,3,8),true,(285357/1000000)⟩⟩, .regular ⟨.polynomial 15,[4, 63, 58],⟨areaIndex (1,2,8),true,(82847/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(82847/250000)⟩, ⟨areaIndex (0,3,8),true,(285357/1000000)⟩, ⟨areaIndex (0,7,8),true,(99357/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(14057/62500)⟩, ⟨areaIndex (0,2,7),true,(155571/1000000)⟩, ⟨areaIndex (1,2,7),true,(36347/250000)⟩,
   ⟨areaIndex (4,5,8),true,(27619/250000)⟩, ⟨areaIndex (1,4,8),true,(241011/1000000)⟩, ⟨areaIndex (1,2,4),false,(666351/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123771/500000)⟩, ⟨areaIndex (2,4,5),true,(37003/250000)⟩, ⟨areaIndex (1,4,5),true,(112557/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 18,[56, 54, 6],⟨areaIndex (3,4,5),true,(74119/250000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 22] ⟨areaIndex (1,2,5),true,(175543/1000000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 20] ⟨areaIndex (1,2,3),true,(170739/1000000)⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(175881/250000)⟩⟩,
   .regular ⟨.polynomial 22,[14],⟨areaIndex (2,3,4),false,(212997/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[55, 61, 14, 6, 55],⟨areaIndex (0,4,8),false,(470543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[56, 62, 15, 7, 80, 69],⟨areaIndex (2,3,8),true,(12991/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[26, 60, 9, 78, 85, 4, 7],⟨areaIndex (1,2,7),true,(79127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[57, 64, 15, 38, 6, 4, 33],⟨areaIndex (2,5,8),false,(47357/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 65, 70, 2, 87, 86, 85],⟨areaIndex (0,1,8),true,(57943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 66, 71, 3, 84, 60],⟨areaIndex (0,3,8),false,(112953/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[6, 67, 72, 4, 8, 60],⟨areaIndex (1,3,8),false,(121303/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(121303/250000)⟩, ⟨areaIndex (0,3,8),false,(112953/250000)⟩, ⟨areaIndex (0,1,8),true,(57943/500000)⟩,
   ⟨areaIndex (2,5,8),false,(47357/100000)⟩, ⟨areaIndex (1,2,7),true,(79127/500000)⟩, ⟨areaIndex (2,3,8),true,(12991/50000)⟩,
   ⟨areaIndex (0,4,8),false,(470543/1000000)⟩, ⟨areaIndex (2,3,4),false,(212997/250000)⟩, ⟨areaIndex (2,3,5),false,(175881/250000)⟩,
   ⟨areaIndex (1,2,3),true,(170739/1000000)⟩, ⟨areaIndex (1,2,5),true,(175543/1000000)⟩, ⟨areaIndex (3,4,5),true,(74119/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[7, 68, 73, 5, 22, 11],⟨areaIndex (4,5,8),true,(113243/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 65],⟨areaIndex (0,3,4),true,(699207/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 78, 73],⟨areaIndex (1,2,8),true,(172127/500000)⟩⟩, .regular ⟨.polynomial 25,[71, 69, 2],⟨areaIndex (3,4,5),true,(299243/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[24, 12, 13, 26, 79],⟨areaIndex (1,2,5),false,(319541/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 78, 2, 27, 8],⟨areaIndex (1,2,4),true,(105507/500000)⟩⟩,
   .regular ⟨.polynomial 34,[95, 81, 4, 15, 67],⟨areaIndex (0,2,3),true,(125369/500000)⟩⟩, .regular ⟨.polynomial 27,[95, 82, 5, 1, 68],⟨areaIndex (0,2,4),true,(246963/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[96, 4, 89, 86, 70],⟨areaIndex (1,4,5),true,(4531/40000)⟩⟩, .regular ⟨.polynomial 5,[1, 5, 90, 84, 71],⟨areaIndex (2,4,5),true,(81543/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 78, 8, 83, 17],⟨areaIndex (0,4,8),true,(127963/500000)⟩⟩, .regular ⟨.polynomial 29,[72, 48, 2, 86, 7],⟨areaIndex (1,2,4),false,(65183/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(65183/100000)⟩, ⟨areaIndex (0,4,8),true,(127963/500000)⟩, ⟨areaIndex (2,4,5),true,(81543/500000)⟩,
   ⟨areaIndex (1,4,5),true,(4531/40000)⟩, ⟨areaIndex (0,2,4),true,(246963/1000000)⟩, ⟨areaIndex (0,2,3),true,(125369/500000)⟩,
   ⟨areaIndex (1,2,4),true,(105507/500000)⟩, ⟨areaIndex (1,2,5),false,(319541/500000)⟩, ⟨areaIndex (3,4,5),true,(299243/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(172127/500000)⟩, ⟨areaIndex (0,3,4),true,(699207/1000000)⟩, ⟨areaIndex (4,5,8),true,(113243/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 7,[6, 80, 90, 85, 19],⟨areaIndex (1,4,8),true,(250297/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 81, 86, 9, 20],⟨areaIndex (4,5,8),true,(57897/500000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 90, 29, 16, 97, 11, 14],⟨areaIndex (0,2,7),true,(83879/500000)⟩⟩, .regular ⟨.polynomial 11,[13, 86, 83, 0, 28, 89, 21],⟨areaIndex (2,3,7),true,(227749/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[105, 80, 14, 92, 104, 81, 77],⟨areaIndex (0,7,8),true,(6213/62500)⟩⟩, .regular ⟨.polynomial 14,[100, 0, 82],⟨areaIndex (0,3,8),true,(8919/31250)⟩⟩,
   .regular ⟨.polynomial 18,[86, 84, 4],⟨areaIndex (3,4,5),true,(150897/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [16, 22] ⟨areaIndex (1,2,5),true,(18489/100000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 20] ⟨areaIndex (1,2,3),true,(180973/1000000)⟩, .regular ⟨.polynomial 20,[16],⟨areaIndex (1,2,3),false,(319541/500000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,5),false,(349103/500000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,3,4),false,(418457/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(418457/500000)⟩, ⟨areaIndex (2,3,5),false,(349103/500000)⟩, ⟨areaIndex (1,2,3),false,(319541/500000)⟩,
   ⟨areaIndex (1,2,3),true,(180973/1000000)⟩, ⟨areaIndex (1,2,5),true,(18489/100000)⟩, ⟨areaIndex (3,4,5),true,(150897/500000)⟩,
   ⟨areaIndex (0,3,8),true,(8919/31250)⟩, ⟨areaIndex (0,7,8),true,(6213/62500)⟩, ⟨areaIndex (2,3,7),true,(227749/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(83879/500000)⟩, ⟨areaIndex (4,5,8),true,(57897/500000)⟩, ⟨areaIndex (1,4,8),true,(250297/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[86, 92, 13, 6, 86],⟨areaIndex (0,4,8),false,(117623/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[87, 93, 14, 7, 18, 100],⟨areaIndex (2,3,8),true,(130399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[27, 91, 9, 109, 116, 5, 23],⟨areaIndex (1,2,7),true,(164073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[88, 95, 14, 69, 7, 4, 64],⟨areaIndex (2,5,8),false,(469687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[4, 96, 101, 2, 118, 117, 116],⟨areaIndex (0,1,8),true,(116313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[5, 97, 102, 3, 22, 91],⟨areaIndex (0,3,8),false,(44371/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 98, 103, 4, 8, 18],⟨areaIndex (1,2,8),false,(143787/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[7, 99, 104, 5, 10, 92],⟨areaIndex (1,3,8),false,(238353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[8, 100, 105, 6, 8],⟨areaIndex (2,3,8),false,(232457/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[9, 101, 106, 7, 23, 14],⟨areaIndex (4,5,8),true,(11873/100000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 98],⟨areaIndex (0,3,4),true,(349629/500000)⟩⟩, .regular ⟨.polynomial 24,[8, 111, 106],⟨areaIndex (1,2,8),true,(350073/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(350073/1000000)⟩, ⟨areaIndex (0,3,4),true,(349629/500000)⟩, ⟨areaIndex (4,5,8),true,(11873/100000)⟩,
   ⟨areaIndex (2,3,8),false,(232457/500000)⟩, ⟨areaIndex (1,3,8),false,(238353/500000)⟩, ⟨areaIndex (1,2,8),false,(143787/250000)⟩,
   ⟨areaIndex (0,3,8),false,(44371/100000)⟩, ⟨areaIndex (0,1,8),true,(116313/1000000)⟩, ⟨areaIndex (2,5,8),false,(469687/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(164073/1000000)⟩, ⟨areaIndex (2,3,8),true,(130399/500000)⟩, ⟨areaIndex (0,4,8),false,(117623/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[104, 102, 2],⟨areaIndex (3,4,5),true,(30473/100000)⟩⟩, .regular ⟨.polynomial 33,[25, 14, 16, 27, 112],⟨areaIndex (1,2,5),false,(613253/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 111, 2, 28, 10],⟨areaIndex (1,2,4),true,(11569/50000)⟩⟩, .regular ⟨.polynomial 34,[128, 114, 4, 18, 100],⟨areaIndex (0,2,3),true,(258749/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 17, 0, 3, 115],⟨areaIndex (0,3,5),false,(740431/1000000)⟩⟩, .regular ⟨.polynomial 27,[129, 116, 6, 2, 102],⟨areaIndex (0,2,4),true,(262899/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[130, 5, 123, 120, 104],⟨areaIndex (1,4,5),true,(56979/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 6, 124, 118, 105],⟨areaIndex (2,4,5),true,(170403/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 112, 9, 117, 20],⟨areaIndex (0,4,8),true,(262323/1000000)⟩⟩, .regular ⟨.polynomial 29,[106, 82, 2, 120, 8],⟨areaIndex (1,2,4),false,(319269/500000)⟩⟩,
   .regular ⟨.polynomial 30,[2, 114, 119, 9, 22],⟨areaIndex (4,5,8),true,(60261/500000)⟩⟩, .regular ⟨.polynomial 36,[11, 115, 89, 120, 14],⟨areaIndex (1,4,8),true,(64269/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(64269/250000)⟩, ⟨areaIndex (4,5,8),true,(60261/500000)⟩, ⟨areaIndex (1,2,4),false,(319269/500000)⟩,
   ⟨areaIndex (0,4,8),true,(262323/1000000)⟩, ⟨areaIndex (2,4,5),true,(170403/1000000)⟩, ⟨areaIndex (1,4,5),true,(56979/500000)⟩,
   ⟨areaIndex (0,2,4),true,(262899/1000000)⟩, ⟨areaIndex (0,3,5),false,(740431/1000000)⟩, ⟨areaIndex (0,2,3),true,(258749/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(11569/50000)⟩, ⟨areaIndex (1,2,5),false,(613253/1000000)⟩, ⟨areaIndex (3,4,5),true,(30473/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[8, 124, 32, 19, 131, 12, 16],⟨areaIndex (0,2,7),true,(174343/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 120, 117, 0, 31, 123, 24],⟨areaIndex (2,3,7),true,(28637/125000)⟩⟩,
   .regular ⟨.polynomial 12,[139, 114, 15, 126, 138, 115, 111],⟨areaIndex (0,7,8),true,(99413/1000000)⟩⟩, .regular ⟨.polynomial 14,[134, 0, 116],⟨areaIndex (0,3,8),true,(285413/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[120, 118, 5],⟨areaIndex (3,4,5),true,(153261/500000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [17, 25] ⟨areaIndex (1,2,5),true,(37869/200000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 22] ⟨areaIndex (1,2,3),true,(186943/1000000)⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (1,2,3),false,(613253/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,5),false,(346739/500000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (2,3,4),false,(829597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[120, 126, 13, 6, 120],⟨areaIndex (0,4,8),false,(470487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[121, 127, 14, 7, 19, 134],⟨areaIndex (2,3,8),true,(3271/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(3271/12500)⟩, ⟨areaIndex (0,4,8),false,(470487/1000000)⟩, ⟨areaIndex (2,3,4),false,(829597/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(346739/500000)⟩, ⟨areaIndex (1,2,3),false,(613253/1000000)⟩, ⟨areaIndex (1,2,3),true,(186943/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(37869/200000)⟩, ⟨areaIndex (3,4,5),true,(153261/500000)⟩, ⟨areaIndex (0,3,8),true,(285413/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(99413/1000000)⟩, ⟨areaIndex (2,3,7),true,(28637/125000)⟩, ⟨areaIndex (0,2,7),true,(174343/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 125, 9, 143, 150, 5, 24],⟨areaIndex (1,2,7),true,(167929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[30, 132, 137, 0, 139, 136, 129],⟨areaIndex (3,4,7),true,(898/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[123, 130, 14, 104, 8, 5, 99],⟨areaIndex (2,5,8),false,(93327/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[5, 131, 136, 3, 153, 152, 151],⟨areaIndex (0,1,8),true,(29133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[6, 132, 137, 4, 24, 126],⟨areaIndex (0,3,8),false,(219619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[7, 133, 138, 5, 9, 19],⟨areaIndex (1,2,8),false,(558453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[8, 134, 139, 6, 11, 127],⟨areaIndex (1,3,8),false,(472353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[9, 135, 140, 7, 9],⟨areaIndex (2,3,8),false,(457597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[10, 136, 141, 8, 24, 15],⟨areaIndex (4,5,8),true,(30547/250000)⟩⟩, .regular ⟨.polynomial 23,[18, 133],⟨areaIndex (0,3,4),true,(699263/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 146, 141],⟨areaIndex (1,2,8),true,(353929/1000000)⟩⟩, .regular ⟨.polynomial 25,[139, 137, 2],⟨areaIndex (3,4,5),true,(77047/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(77047/250000)⟩, ⟨areaIndex (1,2,8),true,(353929/1000000)⟩, ⟨areaIndex (0,3,4),true,(699263/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(30547/250000)⟩, ⟨areaIndex (2,3,8),false,(457597/1000000)⟩, ⟨areaIndex (1,3,8),false,(472353/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(558453/1000000)⟩, ⟨areaIndex (0,3,8),false,(219619/500000)⟩, ⟨areaIndex (0,1,8),true,(29133/250000)⟩,
   ⟨areaIndex (2,5,8),false,(93327/200000)⟩, ⟨areaIndex (3,4,7),true,(898/3125)⟩, ⟨areaIndex (1,2,7),true,(167929/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 37,[161, 153, 159, 2, 31],⟨areaIndex (0,1,4),true,(106807/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 16, 18, 29, 148],⟨areaIndex (1,2,5),false,(592157/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[20, 147, 3, 30, 11],⟨areaIndex (1,2,4),true,(121227/500000)⟩⟩, .regular ⟨.polynomial 34,[164, 150, 5, 20, 136],⟨areaIndex (0,2,3),true,(131709/500000)⟩⟩,
   .regular ⟨.polynomial 2,[165, 14, 159, 154, 138],⟨areaIndex (1,3,7),true,(63589/500000)⟩⟩, .regular ⟨.polynomial 35,[139, 20, 1, 5, 152],⟨areaIndex (0,3,5),false,(146257/200000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 146, 26, 153, 140],⟨areaIndex (2,3,8),true,(262191/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 154, 9, 4, 140],⟨areaIndex (0,2,4),true,(272449/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 8, 161, 158, 142],⟨areaIndex (1,4,5),true,(22961/200000)⟩⟩, .regular ⟨.polynomial 5,[1, 9, 162, 156, 143],⟨areaIndex (2,4,5),true,(174941/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 150, 12, 155, 24],⟨areaIndex (0,4,8),true,(265709/1000000)⟩⟩, .regular ⟨.polynomial 29,[144, 120, 2, 158, 11],⟨areaIndex (1,2,4),false,(314733/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(314733/500000)⟩, ⟨areaIndex (0,4,8),true,(265709/1000000)⟩, ⟨areaIndex (2,4,5),true,(174941/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(22961/200000)⟩, ⟨areaIndex (0,2,4),true,(272449/1000000)⟩, ⟨areaIndex (2,3,8),true,(262191/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(146257/200000)⟩, ⟨areaIndex (1,3,7),true,(63589/500000)⟩, ⟨areaIndex (0,2,3),true,(131709/500000)⟩,
   ⟨areaIndex (1,2,4),true,(121227/500000)⟩, ⟨areaIndex (1,2,5),false,(592157/1000000)⟩, ⟨areaIndex (0,1,4),true,(106807/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[145, 121, 9, 12, 159],⟨areaIndex (1,4,5),false,(71667/250000)⟩⟩, .regular ⟨.polynomial 30,[3, 153, 158, 13, 27],⟨areaIndex (4,5,8),true,(123257/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[15, 154, 128, 159, 18],⟨areaIndex (1,4,8),true,(26197/100000)⟩⟩, .regular ⟨.polynomial 38,[129, 158, 163, 8, 21],⟨areaIndex (3,7,8),true,(95569/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 164, 38, 24, 171, 17, 21],⟨areaIndex (0,2,7),true,(89033/500000)⟩⟩, .regular ⟨.polynomial 11,[19, 160, 157, 0, 37, 163, 30],⟨areaIndex (2,3,7),true,(57459/250000)⟩⟩,
   .regular ⟨.polynomial 39,[18, 29, 9, 0, 167, 164, 151],⟨areaIndex (2,5,7),true,(2041/15625)⟩⟩, .regular ⟨.polynomial 12,[180, 155, 21, 167, 18, 3, 152],⟨areaIndex (0,7,8),true,(312/3125)⟩⟩,
   .regular ⟨.polynomial 14,[175, 0, 4],⟨areaIndex (0,3,8),true,(288409/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 169, 5],⟨areaIndex (1,3,8),true,(315747/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 3, 161],⟨areaIndex (2,3,5),true,(22673/50000)⟩⟩, .regular ⟨.polynomial 18,[163, 161, 9],⟨areaIndex (3,4,5),true,(309257/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(309257/1000000)⟩, ⟨areaIndex (2,3,5),true,(22673/50000)⟩, ⟨areaIndex (1,3,8),true,(315747/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(288409/1000000)⟩, ⟨areaIndex (0,7,8),true,(312/3125)⟩, ⟨areaIndex (2,5,7),true,(2041/15625)⟩,
   ⟨areaIndex (2,3,7),true,(57459/250000)⟩, ⟨areaIndex (0,2,7),true,(89033/500000)⟩, ⟨areaIndex (3,7,8),true,(95569/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(26197/100000)⟩, ⟨areaIndex (4,5,8),true,(123257/1000000)⟩, ⟨areaIndex (1,4,5),false,(71667/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [25, 33] ⟨areaIndex (1,2,5),true,(96243/500000)⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [26, 30] ⟨areaIndex (1,2,3),true,(47627/250000)⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (1,2,3),false,(592157/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (2,3,5),false,(690743/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[5],⟨areaIndex (3,4,5),false,(27327/50000)⟩⟩, .regular ⟨.polynomial 22,[19],⟨areaIndex (2,3,4),false,(825059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[164, 170, 19, 9, 164],⟨areaIndex (0,4,8),false,(467491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[165, 171, 20, 10, 27, 178],⟨areaIndex (2,3,8),true,(827/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[39, 16, 12, 187, 194, 6, 33],⟨areaIndex (1,2,7),true,(17041/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 176, 181, 0, 183, 180, 173],⟨areaIndex (3,4,7),true,(29317/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[40, 177, 182, 1, 12, 2],⟨areaIndex (3,7,8),true,(24163/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[168, 175, 20, 13, 9, 182],⟨areaIndex (2,3,8),true,(264827/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(264827/1000000)⟩, ⟨areaIndex (3,7,8),true,(24163/250000)⟩, ⟨areaIndex (3,4,7),true,(29317/100000)⟩,
   ⟨areaIndex (1,2,7),true,(17041/100000)⟩, ⟨areaIndex (2,3,8),true,(827/3125)⟩, ⟨areaIndex (0,4,8),false,(467491/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(825059/1000000)⟩, ⟨areaIndex (3,4,5),false,(27327/50000)⟩, ⟨areaIndex (2,3,5),false,(690743/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(592157/1000000)⟩, ⟨areaIndex (1,2,3),true,(47627/250000)⟩, ⟨areaIndex (1,2,5),true,(96243/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[169, 176, 21, 14, 33, 6],⟨areaIndex (2,4,8),false,(84553/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[170, 177, 22, 15, 12, 9, 146],⟨areaIndex (2,5,8),false,(231533/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[171, 178, 23, 16, 25, 9],⟨areaIndex (4,5,8),false,(326561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[9, 179, 184, 3, 201, 200, 38],⟨areaIndex (0,1,8),true,(58539/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 180, 185, 4, 36, 174],⟨areaIndex (0,3,8),false,(436459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[11, 181, 186, 5, 14, 29],⟨areaIndex (1,2,8),false,(545897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 182, 187, 6, 16, 175],⟨areaIndex (1,3,8),false,(46963/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 183, 188, 7, 13],⟨areaIndex (2,3,8),false,(453059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[14, 184, 189, 8, 34, 20],⟨areaIndex (4,5,8),true,(15537/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[8, 181, 188, 191, 154, 6],⟨areaIndex (4,5,7),false,(250201/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[26, 182],⟨areaIndex (0,3,4),true,(69969/100000)⟩⟩, .regular ⟨.polynomial 41,[190, 12],⟨areaIndex (2,3,4),true,(348251/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(348251/500000)⟩, ⟨areaIndex (0,3,4),true,(69969/100000)⟩, ⟨areaIndex (4,5,7),false,(250201/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(15537/125000)⟩, ⟨areaIndex (2,3,8),false,(453059/1000000)⟩, ⟨areaIndex (1,3,8),false,(46963/100000)⟩,
   ⟨areaIndex (1,2,8),false,(545897/1000000)⟩, ⟨areaIndex (0,3,8),false,(436459/1000000)⟩, ⟨areaIndex (0,1,8),true,(58539/500000)⟩,
   ⟨areaIndex (4,5,8),false,(326561/1000000)⟩, ⟨areaIndex (2,5,8),false,(231533/500000)⟩, ⟨areaIndex (2,4,8),false,(84553/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 42,[203, 28, 13],⟨areaIndex (0,3,8),true,(72373/250000)⟩⟩, .regular ⟨.polynomial 24,[16, 197, 192],⟨areaIndex (1,2,8),true,(35641/100000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 198, 15],⟨areaIndex (1,3,8),true,(31683/100000)⟩⟩, .regular ⟨.polynomial 25,[191, 189, 6],⟨areaIndex (3,4,5),true,(38787/125000)⟩⟩,
   .regular ⟨.polynomial 37,[213, 205, 211, 5, 46],⟨areaIndex (0,1,4),true,(108197/1000000)⟩⟩, .regular ⟨.polynomial 33,[41, 25, 27, 43, 5],⟨areaIndex (1,2,5),false,(144103/250000)⟩⟩,
   .regular ⟨.polynomial 26,[29, 199, 4, 44, 16],⟨areaIndex (1,2,4),true,(250621/1000000)⟩⟩, .regular ⟨.polynomial 34,[216, 7, 8, 29, 188],⟨areaIndex (0,2,3),true,(266719/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[217, 22, 211, 206, 190],⟨areaIndex (1,3,7),true,(32053/250000)⟩⟩, .regular ⟨.polynomial 35,[191, 29, 1, 5, 9],⟨areaIndex (0,3,5),false,(45191/62500)⟩⟩,
   .regular ⟨.polynomial 4,[2, 198, 9, 10, 192],⟨areaIndex (2,3,8),true,(266741/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 11, 12, 4, 192],⟨areaIndex (0,2,4),true,(17521/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(17521/62500)⟩, ⟨areaIndex (2,3,8),true,(266741/1000000)⟩, ⟨areaIndex (0,3,5),false,(45191/62500)⟩,
   ⟨areaIndex (1,3,7),true,(32053/250000)⟩, ⟨areaIndex (0,2,3),true,(266719/1000000)⟩, ⟨areaIndex (1,2,4),true,(250621/1000000)⟩,
   ⟨areaIndex (1,2,5),false,(144103/250000)⟩, ⟨areaIndex (0,1,4),true,(108197/1000000)⟩, ⟨areaIndex (3,4,5),true,(38787/125000)⟩,
   ⟨areaIndex (1,3,8),true,(31683/100000)⟩, ⟨areaIndex (1,2,8),true,(35641/100000)⟩, ⟨areaIndex (0,3,8),true,(72373/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[7, 8, 213, 210, 194],⟨areaIndex (1,4,5),true,(115579/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 9, 214, 13, 195],⟨areaIndex (2,4,5),true,(89387/500000)⟩⟩,
   .regular ⟨.polynomial 5,[196, 171, 215, 14, 10],⟨areaIndex (0,2,4),false,(157099/250000)⟩⟩, .regular ⟨.polynomial 6,[3, 203, 16, 208, 33],⟨areaIndex (0,4,8),true,(67051/250000)⟩⟩,
   .regular ⟨.polynomial 29,[197, 173, 3, 16, 12],⟨areaIndex (1,2,4),false,(622527/1000000)⟩⟩, .regular ⟨.polynomial 29,[198, 174, 10, 13, 17],⟨areaIndex (1,4,5),false,(140633/500000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 206, 211, 14, 36],⟨areaIndex (4,5,8),true,(3127/25000)⟩⟩, .regular ⟨.polynomial 36,[17, 207, 16, 212, 23],⟨areaIndex (1,4,8),true,(268269/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[17, 211, 216, 9, 26],⟨areaIndex (3,7,8),true,(49709/500000)⟩⟩, .regular ⟨.polynomial 44,[1, 212, 217, 214, 27],⟨areaIndex (4,7,8),true,(93233/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[22, 218, 210, 37, 215, 13, 26],⟨areaIndex (1,4,7),true,(128453/500000)⟩⟩, .regular ⟨.polynomial 31,[15, 219, 53, 31, 226, 21, 28],⟨areaIndex (0,2,7),true,(90347/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(90347/500000)⟩, ⟨areaIndex (1,4,7),true,(128453/500000)⟩, ⟨areaIndex (4,7,8),true,(93233/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(49709/500000)⟩, ⟨areaIndex (1,4,8),true,(268269/1000000)⟩, ⟨areaIndex (4,5,8),true,(3127/25000)⟩,
   ⟨areaIndex (1,4,5),false,(140633/500000)⟩, ⟨areaIndex (1,2,4),false,(622527/1000000)⟩, ⟨areaIndex (0,4,8),true,(67051/250000)⟩,
   ⟨areaIndex (0,2,4),false,(157099/250000)⟩, ⟨areaIndex (2,4,5),true,(89387/500000)⟩, ⟨areaIndex (1,4,5),true,(115579/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[25, 215, 212, 0, 23, 218, 41],⟨areaIndex (2,3,7),true,(29091/125000)⟩⟩, .regular ⟨.polynomial 39,[21, 40, 12, 0, 222, 219, 206],⟨areaIndex (2,5,7),true,(132453/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[235, 4, 27, 222, 21, 5, 207],⟨areaIndex (0,7,8),true,(50269/500000)⟩⟩, .regular ⟨.polynomial 46,[12, 28, 45],⟨areaIndex (0,2,3),false,(150753/200000)⟩⟩,
   .regular ⟨.polynomial 14,[231, 1, 7],⟨areaIndex (0,3,8),true,(73239/250000)⟩⟩, .regular ⟨.polynomial 17,[20, 225, 8],⟨areaIndex (1,3,8),true,(32063/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 4, 217],⟨areaIndex (2,3,5),true,(458181/1000000)⟩⟩, .regular ⟨.polynomial 47,[225, 222, 9],⟨areaIndex (2,4,8),true,(279233/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 223, 215],⟨areaIndex (2,5,8),true,(318453/1000000)⟩⟩, .regular ⟨.polynomial 18,[221, 219, 14],⟨areaIndex (3,4,5),true,(7777/25000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [32, 44] ⟨areaIndex (1,2,5),true,(195079/1000000)⟩, .support 49 ⟨areaIndex (1,4,7), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [12, 37] ⟨areaIndex (1,5,7),true,(194073/1000000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(194073/1000000)⟩, ⟨areaIndex (1,2,5),true,(195079/1000000)⟩, ⟨areaIndex (3,4,5),true,(7777/25000)⟩,
   ⟨areaIndex (2,5,8),true,(318453/1000000)⟩, ⟨areaIndex (2,4,8),true,(279233/1000000)⟩, ⟨areaIndex (2,3,5),true,(458181/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(32063/100000)⟩, ⟨areaIndex (0,3,8),true,(73239/250000)⟩, ⟨areaIndex (0,2,3),false,(150753/200000)⟩,
   ⟨areaIndex (0,7,8),true,(50269/500000)⟩, ⟨areaIndex (2,5,7),true,(132453/1000000)⟩, ⟨areaIndex (2,3,7),true,(29091/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [34, 41] ⟨areaIndex (1,2,3),true,(24099/125000)⟩, .regular ⟨.polynomial 20,[31],⟨areaIndex (1,2,3),false,(144103/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,5),false,(17223/25000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (3,4,5),false,(541819/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[40],⟨areaIndex (2,4,5),false,(151749/500000)⟩⟩, .regular ⟨.polynomial 22,[27],⟨areaIndex (2,3,4),false,(410613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[224, 230, 26, 13, 14, 27],⟨areaIndex (0,2,8),false,(627923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[225, 231, 27, 14, 225],⟨areaIndex (0,4,8),false,(14467/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[226, 232, 28, 15, 36, 44],⟨areaIndex (2,3,8),true,(269583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[52, 24, 18, 248, 255, 8, 43],⟨areaIndex (1,2,7),true,(86057/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[52, 237, 242, 0, 256, 3],⟨areaIndex (0,2,7),false,(99533/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[53, 238, 243, 1, 245, 47, 235],⟨areaIndex (3,4,7),true,(298201/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(298201/1000000)⟩, ⟨areaIndex (0,2,7),false,(99533/250000)⟩, ⟨areaIndex (1,2,7),true,(86057/500000)⟩,
   ⟨areaIndex (2,3,8),true,(269583/1000000)⟩, ⟨areaIndex (0,4,8),false,(14467/31250)⟩, ⟨areaIndex (0,2,8),false,(627923/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(410613/500000)⟩, ⟨areaIndex (2,4,5),false,(151749/500000)⟩, ⟨areaIndex (3,4,5),false,(541819/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(17223/25000)⟩, ⟨areaIndex (1,2,3),false,(144103/250000)⟩, ⟨areaIndex (1,2,3),true,(24099/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[54, 239, 244, 2, 18, 3],⟨areaIndex (3,7,8),true,(100549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[55, 240, 245, 3, 29, 17],⟨areaIndex (4,7,8),true,(93273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[231, 238, 30, 20, 13, 50],⟨areaIndex (2,3,8),true,(1079/4000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[232, 239, 31, 21, 44, 9],⟨areaIndex (2,4,8),false,(415351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[233, 240, 32, 22, 17, 13, 11],⟨areaIndex (2,5,8),false,(229409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[234, 241, 33, 23, 35, 13],⟨areaIndex (4,5,8),false,(160239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,3, true⟩,[59, 5, 250, 45, 16, 58],⟨areaIndex (2,3,7),false,(42859/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[13, 243, 23, 4, 265, 264, 50],⟨areaIndex (0,1,8),true,(58873/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 244, 24, 5, 48, 238],⟨areaIndex (0,3,8),false,(433919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[15, 245, 25, 6, 19, 40],⟨areaIndex (1,2,8),false,(536349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[16, 246, 26, 7, 21, 239],⟨areaIndex (1,3,8),false,(93427/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[17, 247, 27, 8, 24, 256, 46],⟨areaIndex (1,5,8),true,(226711/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(226711/1000000)⟩, ⟨areaIndex (1,3,8),false,(93427/200000)⟩, ⟨areaIndex (1,2,8),false,(536349/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(433919/1000000)⟩, ⟨areaIndex (0,1,8),true,(58873/500000)⟩, ⟨areaIndex (2,3,7),false,(42859/100000)⟩,
   ⟨areaIndex (4,5,8),false,(160239/500000)⟩, ⟨areaIndex (2,5,8),false,(229409/500000)⟩, ⟨areaIndex (2,4,8),false,(415351/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(1079/4000)⟩, ⟨areaIndex (4,7,8),true,(93273/1000000)⟩, ⟨areaIndex (3,7,8),true,(100549/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[18, 248, 28, 9, 18],⟨areaIndex (2,3,8),false,(448993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[19, 249, 29, 10, 47, 27],⟨areaIndex (4,5,8),true,(63009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[10, 12, 253, 256, 21, 8],⟨areaIndex (4,5,7),false,(61227/250000)⟩⟩, .regular ⟨.polynomial 23,[36, 13],⟨areaIndex (0,3,4),true,(700661/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 15],⟨areaIndex (2,3,4),true,(700399/1000000)⟩⟩, .regular ⟨.polynomial 42,[268, 38, 16],⟨areaIndex (0,3,8),true,(294087/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20, 262, 257],⟨areaIndex (1,2,8),true,(179057/500000)⟩⟩, .regular ⟨.polynomial 43,[58, 263, 18],⟨areaIndex (1,3,8),true,(321761/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[262, 259, 18],⟨areaIndex (2,4,8),true,(279273/1000000)⟩⟩, .regular ⟨.polynomial 25,[257, 255, 7],⟨areaIndex (3,4,5),true,(156009/500000)⟩⟩,
   .regular ⟨.polynomial 37,[279, 271, 277, 6, 60],⟨areaIndex (0,1,4),true,(54777/500000)⟩⟩, .regular ⟨.polynomial 26,[36, 2, 4, 57, 18],⟨areaIndex (1,2,4),true,(64569/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(64569/250000)⟩, ⟨areaIndex (0,1,4),true,(54777/500000)⟩, ⟨areaIndex (3,4,5),true,(156009/500000)⟩,
   ⟨areaIndex (2,4,8),true,(279273/1000000)⟩, ⟨areaIndex (1,3,8),true,(321761/1000000)⟩, ⟨areaIndex (1,2,8),true,(179057/500000)⟩,
   ⟨areaIndex (0,3,8),true,(294087/1000000)⟩, ⟨areaIndex (2,3,4),true,(700399/1000000)⟩, ⟨areaIndex (0,3,4),true,(700661/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(61227/250000)⟩, ⟨areaIndex (4,5,8),true,(63009/500000)⟩, ⟨areaIndex (2,3,8),false,(448993/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[281, 7, 8, 35, 253],⟨areaIndex (0,2,3),true,(269373/1000000)⟩⟩, .regular ⟨.polynomial 2,[282, 25, 276, 271, 255],⟨areaIndex (1,3,7),true,(32277/250000)⟩⟩,
   .regular ⟨.polynomial 35,[256, 35, 1, 4, 9],⟨areaIndex (0,3,5),false,(357493/500000)⟩⟩, .regular ⟨.polynomial 4,[2, 263, 9, 10, 257],⟨areaIndex (2,3,8),true,(34019/125000)⟩⟩,
   .regular ⟨.polynomial 51,[257, 37, 39, 6, 11],⟨areaIndex (1,3,5),false,(396899/500000)⟩⟩, .regular ⟨.polynomial 27,[6, 12, 13, 5, 258],⟨areaIndex (0,2,4),true,(14407/50000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 8, 279, 276, 260],⟨areaIndex (1,4,5),true,(116297/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 9, 280, 14, 261],⟨areaIndex (2,4,5),true,(91319/500000)⟩⟩,
   .regular ⟨.polynomial 5,[262, 39, 281, 15, 10],⟨areaIndex (0,2,4),false,(1928/3125)⟩⟩, .regular ⟨.polynomial 6,[3, 269, 17, 12, 39],⟨areaIndex (0,4,8),true,(270903/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[263, 41, 3, 17, 12],⟨areaIndex (1,2,4),false,(19027/31250)⟩⟩, .regular ⟨.polynomial 29,[264, 42, 11, 13, 18],⟨areaIndex (1,4,5),false,(272479/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(272479/1000000)⟩, ⟨areaIndex (1,2,4),false,(19027/31250)⟩, ⟨areaIndex (0,4,8),true,(270903/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(1928/3125)⟩, ⟨areaIndex (2,4,5),true,(91319/500000)⟩, ⟨areaIndex (1,4,5),true,(116297/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(14407/50000)⟩, ⟨areaIndex (1,3,5),false,(396899/500000)⟩, ⟨areaIndex (2,3,8),true,(34019/125000)⟩,
   ⟨areaIndex (0,3,5),false,(357493/500000)⟩, ⟨areaIndex (1,3,7),true,(32277/250000)⟩, ⟨areaIndex (0,2,3),true,(269373/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 30,[4, 272, 15, 14, 42],⟨areaIndex (4,5,8),true,(12679/100000)⟩⟩, .regular ⟨.polynomial 36,[18, 273, 17, 16, 24],⟨areaIndex (1,4,8),true,(274311/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 277, 282, 10, 28],⟨areaIndex (3,7,8),true,(102981/1000000)⟩⟩, .regular ⟨.polynomial 44,[1, 278, 283, 18, 29],⟨areaIndex (4,7,8),true,(23997/250000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 279, 284, 55, 30],⟨areaIndex (5,7,8),true,(1477/15625)⟩⟩, .regular ⟨.polynomial 53,[8, 12, 16, 10, 24, 296, 25],⟨areaIndex (1,2,5),false,(112259/200000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 286, 278, 44, 21, 16, 29],⟨areaIndex (1,4,7),true,(65257/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 287, 66, 35, 294, 24, 32],⟨areaIndex (0,2,7),true,(36717/200000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 283, 280, 0, 26, 286, 48],⟨areaIndex (2,3,7),true,(236713/1000000)⟩⟩, .regular ⟨.polynomial 39,[23, 47, 14, 0, 290, 287, 274],⟨areaIndex (2,5,7),true,(134081/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[303, 6, 30, 290, 23, 7, 275],⟨areaIndex (0,7,8),true,(101691/1000000)⟩⟩, .regular ⟨.polynomial 54,[48, 298, 40],⟨areaIndex (0,2,3),false,(366861/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(366861/500000)⟩, ⟨areaIndex (0,7,8),true,(101691/1000000)⟩, ⟨areaIndex (2,5,7),true,(134081/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(236713/1000000)⟩, ⟨areaIndex (0,2,7),true,(36717/200000)⟩, ⟨areaIndex (1,4,7),true,(65257/250000)⟩,
   ⟨areaIndex (1,2,5),false,(112259/200000)⟩, ⟨areaIndex (5,7,8),true,(1477/15625)⟩, ⟨areaIndex (4,7,8),true,(23997/250000)⟩,
   ⟨areaIndex (3,7,8),true,(102981/1000000)⟩, ⟨areaIndex (1,4,8),true,(274311/1000000)⟩, ⟨areaIndex (4,5,8),true,(12679/100000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 14,[299, 1, 9],⟨areaIndex (0,3,8),true,(37209/125000)⟩⟩, .regular ⟨.polynomial 55,[23, 61, 284],⟨areaIndex (1,3,5),true,(416181/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24, 294, 11],⟨areaIndex (1,3,8),true,(325089/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 30, 287],⟨areaIndex (2,3,8),false,(448953/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 6, 287],⟨areaIndex (2,3,5),true,(231897/500000)⟩⟩, .regular ⟨.polynomial 47,[295, 292, 13],⟨areaIndex (2,4,8),true,(70497/250000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 293, 13],⟨areaIndex (2,5,8),true,(321609/1000000)⟩⟩, .regular ⟨.polynomial 18,[291, 289, 18],⟨areaIndex (3,4,5),true,(31279/100000)⟩⟩,
   .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [37, 51] ⟨areaIndex (1,2,5),true,(98749/500000)⟩, .support 49 ⟨areaIndex (1,4,7), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [14, 42] ⟨areaIndex (1,5,7),true,(198537/1000000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [39, 47] ⟨areaIndex (1,2,3),true,(194587/1000000)⟩, .regular ⟨.polynomial 20,[17],⟨areaIndex (1,2,3),false,(112259/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),false,(112259/200000)⟩, ⟨areaIndex (1,2,3),true,(194587/1000000)⟩, ⟨areaIndex (1,5,7),true,(198537/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(98749/500000)⟩, ⟨areaIndex (3,4,5),true,(31279/100000)⟩, ⟨areaIndex (2,5,8),true,(321609/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70497/250000)⟩, ⟨areaIndex (2,3,5),true,(231897/500000)⟩, ⟨areaIndex (2,3,8),false,(448953/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(325089/1000000)⟩, ⟨areaIndex (1,3,5),true,(416181/1000000)⟩, ⟨areaIndex (0,3,8),true,(37209/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,5),false,(68721/100000)⟩⟩, .regular ⟨.polynomial 21,[8],⟨areaIndex (3,4,5),false,(268103/500000)⟩⟩,
   .regular ⟨.polynomial 22,[45],⟨areaIndex (2,4,5),false,(299601/1000000)⟩⟩, .regular ⟨.polynomial 22,[31],⟨areaIndex (2,3,4),false,(408681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[294, 300, 30, 15, 16, 31],⟨areaIndex (0,2,8),false,(612397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[295, 301, 31, 16, 295],⟨areaIndex (0,4,8),false,(114557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[296, 302, 32, 17, 43, 295],⟨areaIndex (1,4,8),false,(94151/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[297, 303, 33, 18, 42, 50],⟨areaIndex (2,3,8),true,(275109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[59, 29, 21, 319, 326, 9, 49],⟨areaIndex (1,2,7),true,(43407/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[59, 308, 313, 0, 327, 4],⟨areaIndex (0,2,7),false,(383899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[60, 309, 314, 1, 316, 53, 306],⟨areaIndex (3,4,7),true,(302529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[61, 310, 315, 2, 20, 3],⟨areaIndex (3,7,8),true,(104071/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(104071/1000000)⟩, ⟨areaIndex (3,4,7),true,(302529/1000000)⟩, ⟨areaIndex (0,2,7),false,(383899/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(43407/250000)⟩, ⟨areaIndex (2,3,8),true,(275109/1000000)⟩, ⟨areaIndex (1,4,8),false,(94151/200000)⟩,
   ⟨areaIndex (0,4,8),false,(114557/250000)⟩, ⟨areaIndex (0,2,8),false,(612397/1000000)⟩, ⟨areaIndex (2,3,4),false,(408681/500000)⟩,
   ⟨areaIndex (2,4,5),false,(299601/1000000)⟩, ⟨areaIndex (3,4,5),false,(268103/500000)⟩, ⟨areaIndex (2,3,5),false,(68721/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[62, 311, 316, 3, 34, 18],⟨areaIndex (4,7,8),true,(96459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[63, 312, 317, 4, 61, 18],⟨areaIndex (5,7,8),true,(3803/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[303, 310, 36, 23, 50, 10],⟨areaIndex (2,4,8),false,(204201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[304, 311, 37, 24, 18, 14, 12],⟨areaIndex (2,5,8),false,(227159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, true⟩,[305, 312, 38, 25, 40, 14],⟨areaIndex (4,5,8),false,(156937/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,3, true⟩,[66, 5, 321, 51, 17, 25],⟨areaIndex (2,3,7),false,(837/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[14, 7, 320, 33, 336, 335, 55],⟨areaIndex (0,1,7),true,(26101/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[15, 315, 25, 11, 337, 336, 56],⟨areaIndex (0,1,8),true,(14827/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[16, 316, 26, 12, 55, 310],⟨areaIndex (0,3,8),false,(214397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[17, 317, 27, 13, 21, 46],⟨areaIndex (1,2,8),false,(65397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[18, 318, 28, 14, 23, 311],⟨areaIndex (1,3,8),false,(461897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[19, 319, 29, 15, 26, 33, 52],⟨areaIndex (1,5,8),true,(45799/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(45799/200000)⟩, ⟨areaIndex (1,3,8),false,(461897/1000000)⟩, ⟨areaIndex (1,2,8),false,(65397/125000)⟩,
   ⟨areaIndex (0,3,8),false,(214397/500000)⟩, ⟨areaIndex (0,1,8),true,(14827/125000)⟩, ⟨areaIndex (0,1,7),true,(26101/250000)⟩,
   ⟨areaIndex (2,3,7),false,(837/2000)⟩, ⟨areaIndex (4,5,8),false,(156937/500000)⟩, ⟨areaIndex (2,5,8),false,(227159/500000)⟩,
   ⟨areaIndex (2,4,8),false,(204201/500000)⟩, ⟨areaIndex (5,7,8),true,(3803/40000)⟩, ⟨areaIndex (4,7,8),true,(96459/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[20, 320, 30, 16, 20],⟨areaIndex (2,3,8),false,(221187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[21, 321, 31, 17, 53, 29],⟨areaIndex (4,5,8),true,(32173/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[11, 13, 325, 328, 23, 9],⟨areaIndex (4,5,7),false,(239029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[11, 13, 326, 41, 54, 336, 21],⟨areaIndex (0,4,7),false,(26549/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[12, 14, 327, 42, 53, 57, 21],⟨areaIndex (1,4,7),false,(419663/1000000)⟩⟩, .regular ⟨.polynomial 23,[42, 16],⟨areaIndex (0,3,4),true,(141/200)⟩⟩,
   .regular ⟨.polynomial 57,[334, 17],⟨areaIndex (1,3,4),true,(696309/1000000)⟩⟩, .regular ⟨.polynomial 41,[330, 19],⟨areaIndex (2,3,4),true,(703921/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[343, 45, 20],⟨areaIndex (0,3,8),true,(149381/500000)⟩⟩, .regular ⟨.polynomial 24,[24, 337, 332],⟨areaIndex (1,2,8),true,(89907/250000)⟩⟩,
   .regular ⟨.polynomial 58,[68, 36, 329],⟨areaIndex (1,3,5),true,(84129/200000)⟩⟩, .regular ⟨.polynomial 43,[69, 339, 23],⟨areaIndex (1,3,8),true,(326179/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(326179/1000000)⟩, ⟨areaIndex (1,3,5),true,(84129/200000)⟩, ⟨areaIndex (1,2,8),true,(89907/250000)⟩,
   ⟨areaIndex (0,3,8),true,(149381/500000)⟩, ⟨areaIndex (2,3,4),true,(703921/1000000)⟩, ⟨areaIndex (1,3,4),true,(696309/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(141/200)⟩, ⟨areaIndex (1,4,7),false,(419663/1000000)⟩, ⟨areaIndex (0,4,7),false,(26549/62500)⟩,
   ⟨areaIndex (4,5,7),false,(239029/1000000)⟩, ⟨areaIndex (4,5,8),true,(32173/250000)⟩, ⟨areaIndex (2,3,8),false,(221187/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 50,[338, 335, 23],⟨areaIndex (2,4,8),true,(282459/1000000)⟩⟩, .regular ⟨.polynomial 59,[51, 336, 23],⟨areaIndex (2,5,8),true,(80539/250000)⟩⟩,
   .regular ⟨.polynomial 25,[334, 332, 12],⟨areaIndex (3,4,5),true,(78673/250000)⟩⟩, .regular ⟨.polynomial 60,[357, 9, 76, 74, 66],⟨areaIndex (0,1,3),true,(154103/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[0, 349, 355, 10, 73],⟨areaIndex (0,1,4),true,(22349/200000)⟩⟩, .regular ⟨.polynomial 26,[44, 4, 7, 69, 25],⟨areaIndex (1,2,4),true,(1671/6250)⟩⟩,
   .regular ⟨.polynomial 34,[2, 10, 12, 43, 331],⟨areaIndex (0,2,3),true,(137341/500000)⟩⟩, .regular ⟨.polynomial 35,[333, 42, 0, 4, 11],⟨areaIndex (0,3,5),false,(14119/20000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 340, 11, 12, 334],⟨areaIndex (2,3,8),true,(27783/100000)⟩⟩, .regular ⟨.polynomial 51,[334, 44, 46, 6, 13],⟨areaIndex (1,3,5),false,(786119/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 14, 16, 4, 335],⟨areaIndex (0,2,4),true,(298709/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 8, 356, 16, 337],⟨areaIndex (1,4,5),true,(117707/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(117707/1000000)⟩, ⟨areaIndex (0,2,4),true,(298709/1000000)⟩, ⟨areaIndex (1,3,5),false,(786119/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(27783/100000)⟩, ⟨areaIndex (0,3,5),false,(14119/20000)⟩, ⟨areaIndex (0,2,3),true,(137341/500000)⟩,
   ⟨areaIndex (1,2,4),true,(1671/6250)⟩, ⟨areaIndex (0,1,4),true,(22349/200000)⟩, ⟨areaIndex (0,1,3),true,(154103/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(78673/250000)⟩, ⟨areaIndex (2,5,8),true,(80539/250000)⟩, ⟨areaIndex (2,4,8),true,(282459/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 5,[1, 9, 357, 16, 338],⟨areaIndex (2,4,5),true,(3757/20000)⟩⟩, .regular ⟨.polynomial 5,[339, 46, 358, 17, 10],⟨areaIndex (0,2,4),false,(150041/250000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 346, 20, 13, 46],⟨areaIndex (0,4,8),true,(17351/62500)⟩⟩, .regular ⟨.polynomial 29,[340, 48, 3, 19, 12],⟨areaIndex (1,2,4),false,(1838/3125)⟩⟩,
   .regular ⟨.polynomial 30,[3, 348, 15, 13, 48],⟨areaIndex (4,5,8),true,(130123/1000000)⟩⟩, .regular ⟨.polynomial 61,[34, 42, 364, 70, 25],⟨areaIndex (1,3,7),true,(8219/62500)⟩⟩,
   .regular ⟨.polynomial 36,[20, 350, 18, 17, 29],⟨areaIndex (1,4,8),true,(8871/31250)⟩⟩, .regular ⟨.polynomial 38,[19, 354, 359, 10, 33],⟨areaIndex (3,7,8),true,(13421/125000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 355, 360, 19, 34],⟨areaIndex (4,7,8),true,(100671/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 356, 361, 19, 35],⟨areaIndex (5,7,8),true,(24493/250000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 12, 15, 10, 26, 373, 28],⟨areaIndex (1,2,5),false,(265251/500000)⟩⟩, .regular ⟨.polynomial 45,[27, 363, 355, 50, 22, 5, 30],⟨areaIndex (2,3,8),true,(14149/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14149/50000)⟩, ⟨areaIndex (1,2,5),false,(265251/500000)⟩, ⟨areaIndex (5,7,8),true,(24493/250000)⟩,
   ⟨areaIndex (4,7,8),true,(100671/1000000)⟩, ⟨areaIndex (3,7,8),true,(13421/125000)⟩, ⟨areaIndex (1,4,8),true,(8871/31250)⟩,
   ⟨areaIndex (1,3,7),true,(8219/62500)⟩, ⟨areaIndex (4,5,8),true,(130123/1000000)⟩, ⟨areaIndex (1,2,4),false,(1838/3125)⟩,
   ⟨areaIndex (0,4,8),true,(17351/62500)⟩, ⟨areaIndex (0,2,4),false,(150041/250000)⟩, ⟨areaIndex (2,4,5),true,(3757/20000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 45,[28, 364, 356, 51, 23, 6, 35],⟨areaIndex (1,4,7),true,(67113/250000)⟩⟩, .regular ⟨.polynomial 31,[18, 365, 76, 41, 372, 27, 38],⟨areaIndex (0,2,7),true,(94251/500000)⟩⟩,
   .regular ⟨.polynomial 11,[32, 361, 358, 0, 29, 364, 56],⟨areaIndex (2,3,7),true,(30247/125000)⟩⟩, .regular ⟨.polynomial 39,[24, 54, 15, 0, 28, 365, 352],⟨areaIndex (2,5,7),true,(136683/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[382, 53, 22, 375, 23, 1, 14],⟨areaIndex (1,3,7),true,(66681/500000)⟩⟩, .regular ⟨.polynomial 12,[25, 8, 35, 369, 24, 9, 354],⟨areaIndex (0,7,8),true,(13009/125000)⟩⟩,
   .regular ⟨.polynomial 54,[56, 377, 48],⟨areaIndex (0,2,3),false,(709399/1000000)⟩⟩, .regular ⟨.polynomial 14,[378, 1, 11],⟨areaIndex (0,3,8),true,(7611/25000)⟩⟩,
   .regular ⟨.polynomial 63,[3, 7, 57],⟨areaIndex (1,3,4),true,(704343/1000000)⟩⟩, .regular ⟨.polynomial 55,[4, 71, 364],⟨areaIndex (1,3,5),true,(424899/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 374, 14],⟨areaIndex (1,3,8),true,(33373/100000)⟩⟩, .regular ⟨.polynomial 56,[67, 34, 367],⟨areaIndex (2,3,8),false,(441903/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(441903/1000000)⟩, ⟨areaIndex (1,3,8),true,(33373/100000)⟩, ⟨areaIndex (1,3,5),true,(424899/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(704343/1000000)⟩, ⟨areaIndex (0,3,8),true,(7611/25000)⟩, ⟨areaIndex (0,2,3),false,(709399/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13009/125000)⟩, ⟨areaIndex (1,3,7),true,(66681/500000)⟩, ⟨areaIndex (2,5,7),true,(136683/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(30247/125000)⟩, ⟨areaIndex (0,2,7),true,(94251/500000)⟩, ⟨areaIndex (1,4,7),true,(67113/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 47,[374, 371, 15],⟨areaIndex (2,4,8),true,(286671/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 372, 15],⟨areaIndex (2,5,8),true,(65531/200000)⟩⟩,
   .regular ⟨.polynomial 18,[370, 368, 21],⟨areaIndex (3,4,5),true,(316123/1000000)⟩⟩, .support 32 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [41, 59] ⟨areaIndex (1,2,5),true,(39983/200000)⟩,
   .support 49 ⟨areaIndex (1,4,7), areaIndex (4,5,7), areaIndex (1,5,7), (1023/1000)⟩ [15, 49] ⟨areaIndex (1,5,7),true,(102863/500000)⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [43, 54] ⟨areaIndex (1,2,3),true,(197251/1000000)⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,3),false,(265251/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,5),false,(683877/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[48],⟨areaIndex (2,4,5),false,(296079/1000000)⟩⟩, .regular ⟨.polynomial 22,[32],⟨areaIndex (2,3,4),false,(16243/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,2, true⟩,[372, 378, 31, 14, 15, 32],⟨areaIndex (0,2,8),false,(148127/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[373, 379, 32, 15, 373],⟨areaIndex (0,4,8),false,(22573/50000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(22573/50000)⟩, ⟨areaIndex (0,2,8),false,(148127/250000)⟩, ⟨areaIndex (2,3,4),false,(16243/20000)⟩,
   ⟨areaIndex (2,4,5),false,(296079/1000000)⟩, ⟨areaIndex (2,3,5),false,(683877/1000000)⟩, ⟨areaIndex (1,2,3),false,(265251/500000)⟩,
   ⟨areaIndex (1,2,3),true,(197251/1000000)⟩, ⟨areaIndex (1,5,7),true,(102863/500000)⟩, ⟨areaIndex (1,2,5),true,(39983/200000)⟩,
   ⟨areaIndex (3,4,5),true,(316123/1000000)⟩, ⟨areaIndex (2,5,8),true,(65531/200000)⟩, ⟨areaIndex (2,4,8),true,(286671/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[374, 380, 33, 16, 43, 373],⟨areaIndex (1,4,8),false,(92677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[64, 29, 19, 396, 403, 7, 51],⟨areaIndex (1,2,7),true,(17613/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,2, true⟩,[64, 385, 390, 0, 404, 3],⟨areaIndex (0,2,7),false,(22833/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[65, 386, 391, 1, 18, 55, 383],⟨areaIndex (3,4,7),true,(31027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[66, 387, 392, 2, 17, 28],⟨areaIndex (3,7,8),true,(54813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[67, 388, 393, 3, 34, 16],⟨areaIndex (4,7,8),true,(101419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[68, 389, 394, 4, 66, 16],⟨areaIndex (5,7,8),true,(1979/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[380, 387, 36, 20, 13, 59],⟨areaIndex (2,3,8),true,(17699/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[381, 388, 37, 21, 16, 12, 11],⟨areaIndex (2,5,8),false,(89453/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,3, true⟩,[70, 4, 397, 28, 14, 21],⟨areaIndex (2,3,7),false,(99527/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[12, 6, 396, 31, 412, 54, 53],⟨areaIndex (0,1,7),true,(105581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[13, 391, 22, 3, 413, 55, 54],⟨areaIndex (0,1,8),true,(7569/62500)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7569/62500)⟩, ⟨areaIndex (0,1,7),true,(105581/1000000)⟩, ⟨areaIndex (2,3,7),false,(99527/250000)⟩,
   ⟨areaIndex (2,5,8),false,(89453/200000)⟩, ⟨areaIndex (2,3,8),true,(17699/62500)⟩, ⟨areaIndex (5,7,8),true,(1979/20000)⟩,
   ⟨areaIndex (4,7,8),true,(101419/1000000)⟩, ⟨areaIndex (3,7,8),true,(54813/500000)⟩, ⟨areaIndex (3,4,7),true,(31027/100000)⟩,
   ⟨areaIndex (0,2,7),false,(22833/62500)⟩, ⟨areaIndex (1,2,7),true,(17613/100000)⟩, ⟨areaIndex (1,4,8),false,(92677/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 392, 23, 4, 53, 386],⟨areaIndex (0,3,8),false,(84119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,7, true⟩,[15, 393, 24, 5, 35, 408, 69],⟨areaIndex (0,7,8),false,(17179/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[16, 394, 25, 6, 19, 46],⟨areaIndex (1,2,8),false,(250229/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[17, 395, 26, 7, 21, 388],⟨areaIndex (1,3,8),false,(22683/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[18, 396, 27, 8, 24, 30, 52],⟨areaIndex (1,5,8),true,(7361/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[19, 397, 28, 9, 19],⟨areaIndex (2,3,8),false,(432479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[20, 398, 29, 10, 53, 27],⟨areaIndex (4,5,8),true,(26619/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[10, 12, 402, 39, 53, 412, 19],⟨areaIndex (0,4,7),false,(410591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[11, 13, 403, 40, 52, 56, 19],⟨areaIndex (1,4,7),false,(201629/500000)⟩⟩, .regular ⟨.polynomial 23,[39, 15],⟨areaIndex (0,3,4),true,(712341/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[405, 17],⟨areaIndex (2,3,4),true,(177369/250000)⟩⟩, .regular ⟨.polynomial 42,[418, 41, 18],⟨areaIndex (0,3,8),true,(153349/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(153349/500000)⟩, ⟨areaIndex (2,3,4),true,(177369/250000)⟩, ⟨areaIndex (0,3,4),true,(712341/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(201629/500000)⟩, ⟨areaIndex (0,4,7),false,(410591/1000000)⟩, ⟨areaIndex (4,5,8),true,(26619/200000)⟩,
   ⟨areaIndex (2,3,8),false,(432479/1000000)⟩, ⟨areaIndex (1,5,8),true,(7361/31250)⟩, ⟨areaIndex (1,3,8),false,(22683/50000)⟩,
   ⟨areaIndex (1,2,8),false,(250229/500000)⟩, ⟨areaIndex (0,7,8),false,(17179/100000)⟩, ⟨areaIndex (0,3,8),false,(84119/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[22, 412, 407],⟨areaIndex (1,2,8),true,(36213/100000)⟩⟩, .regular ⟨.polynomial 64,[44, 48, 21],⟨areaIndex (1,3,4),true,(178021/250000)⟩⟩,
   .regular ⟨.polynomial 58,[45, 33, 405],⟨areaIndex (1,3,5),true,(54011/125000)⟩⟩, .regular ⟨.polynomial 43,[46, 415, 22],⟨areaIndex (1,3,8),true,(83997/250000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 416, 23],⟨areaIndex (1,3,7),false,(125517/500000)⟩⟩, .regular ⟨.polynomial 50,[415, 412, 23],⟨areaIndex (2,4,8),true,(287419/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[50, 413, 23],⟨areaIndex (2,5,8),true,(328633/1000000)⟩⟩, .regular ⟨.polynomial 25,[411, 409, 12],⟨areaIndex (3,4,5),true,(63819/200000)⟩⟩,
   .regular ⟨.polynomial 60,[434, 10, 75, 73, 66],⟨areaIndex (0,1,3),true,(6461/40000)⟩⟩, .regular ⟨.polynomial 37,[0, 426, 432, 11, 73],⟨areaIndex (0,1,4),true,(1439/12500)⟩⟩,
   .regular ⟨.polynomial 26,[42, 4, 9, 69, 25],⟨areaIndex (1,2,4),true,(280561/1000000)⟩⟩, .regular ⟨.polynomial 34,[2, 12, 13, 41, 408],⟨areaIndex (0,2,3),true,(142623/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(142623/500000)⟩, ⟨areaIndex (1,2,4),true,(280561/1000000)⟩, ⟨areaIndex (0,1,4),true,(1439/12500)⟩,
   ⟨areaIndex (0,1,3),true,(6461/40000)⟩, ⟨areaIndex (3,4,5),true,(63819/200000)⟩, ⟨areaIndex (2,5,8),true,(328633/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(287419/1000000)⟩, ⟨areaIndex (1,3,7),false,(125517/500000)⟩, ⟨areaIndex (1,3,8),true,(83997/250000)⟩,
   ⟨areaIndex (1,3,5),true,(54011/125000)⟩, ⟨areaIndex (1,3,4),true,(178021/250000)⟩, ⟨areaIndex (1,2,8),true,(36213/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 35,[410, 40, 0, 4, 13],⟨areaIndex (0,3,5),false,(344989/500000)⟩⟩, .regular ⟨.polynomial 4,[1, 417, 13, 14, 411],⟨areaIndex (2,3,8),true,(11503/40000)⟩⟩,
   .regular ⟨.polynomial 51,[411, 42, 44, 6, 15],⟨areaIndex (1,3,5),false,(193339/250000)⟩⟩, .regular ⟨.polynomial 27,[5, 16, 17, 4, 412],⟨areaIndex (0,2,4),true,(31479/100000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 8, 433, 14, 414],⟨areaIndex (1,4,5),true,(30321/250000)⟩⟩, .regular ⟨.polynomial 5,[415, 44, 434, 18, 9],⟨areaIndex (0,2,4),false,(290447/500000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 422, 20, 12, 44],⟨areaIndex (0,4,8),true,(288143/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 11, 2, 20, 416],⟨areaIndex (2,4,5),true,(49079/250000)⟩⟩,
   .regular ⟨.polynomial 29,[417, 47, 3, 21, 12],⟨areaIndex (1,2,4),false,(560171/1000000)⟩⟩, .regular ⟨.polynomial 30,[1, 425, 15, 13, 47],⟨areaIndex (4,5,8),true,(135407/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[35, 42, 441, 69, 26],⟨areaIndex (1,3,7),true,(140589/1000000)⟩⟩, .regular ⟨.polynomial 36,[22, 427, 19, 17, 29],⟨areaIndex (1,4,8),true,(75291/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(75291/250000)⟩, ⟨areaIndex (1,3,7),true,(140589/1000000)⟩, ⟨areaIndex (4,5,8),true,(135407/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(560171/1000000)⟩, ⟨areaIndex (2,4,5),true,(49079/250000)⟩, ⟨areaIndex (0,4,8),true,(288143/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(290447/500000)⟩, ⟨areaIndex (1,4,5),true,(30321/250000)⟩, ⟨areaIndex (0,2,4),true,(31479/100000)⟩,
   ⟨areaIndex (1,3,5),false,(193339/250000)⟩, ⟨areaIndex (2,3,8),true,(11503/40000)⟩, ⟨areaIndex (0,3,5),false,(344989/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 38,[20, 431, 436, 10, 33],⟨areaIndex (3,7,8),true,(28969/250000)⟩⟩, .regular ⟨.polynomial 44,[1, 432, 437, 19, 34],⟨areaIndex (4,7,8),true,(1709/15625)⟩⟩,
   .regular ⟨.polynomial 52,[33, 433, 438, 19, 35],⟨areaIndex (5,7,8),true,(52421/500000)⟩⟩, .regular ⟨.polynomial 9,[434, 18, 439, 15, 26, 446, 38],⟨areaIndex (1,2,7),true,(8943/50000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 13, 16, 11, 29, 451, 30],⟨areaIndex (1,2,5),false,(244729/500000)⟩⟩, .regular ⟨.polynomial 45,[30, 441, 433, 1, 23, 6, 32],⟨areaIndex (2,3,8),true,(305073/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[31, 442, 434, 2, 24, 7, 36],⟨areaIndex (1,4,7),true,(14223/50000)⟩⟩, .regular ⟨.polynomial 31,[19, 443, 76, 43, 450, 30, 39],⟨areaIndex (0,2,7),true,(98653/500000)⟩⟩,
   .regular ⟨.polynomial 11,[34, 439, 436, 0, 32, 442, 56],⟨areaIndex (2,3,7),true,(50113/200000)⟩⟩, .regular ⟨.polynomial 39,[25, 5, 16, 0, 30, 443, 430],⟨areaIndex (2,5,7),true,(142727/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[460, 54, 23, 453, 24, 1, 29],⟨areaIndex (0,2,4),true,(83447/250000)⟩⟩, .regular ⟨.polynomial 62,[461, 55, 24, 454, 25, 2, 17],⟨areaIndex (1,3,7),true,(144247/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(144247/1000000)⟩, ⟨areaIndex (0,2,4),true,(83447/250000)⟩, ⟨areaIndex (2,5,7),true,(142727/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(50113/200000)⟩, ⟨areaIndex (0,2,7),true,(98653/500000)⟩, ⟨areaIndex (1,4,7),true,(14223/50000)⟩,
   ⟨areaIndex (2,3,8),true,(305073/1000000)⟩, ⟨areaIndex (1,2,5),false,(244729/500000)⟩, ⟨areaIndex (1,2,7),true,(8943/50000)⟩,
   ⟨areaIndex (5,7,8),true,(52421/500000)⟩, ⟨areaIndex (4,7,8),true,(1709/15625)⟩, ⟨areaIndex (3,7,8),true,(28969/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 65,[462, 439, 68, 455, 459, 3, 31],⟨areaIndex (0,2,5),true,(201341/1000000)⟩⟩, .regular ⟨.polynomial 66,[463, 11, 2, 449, 27, 444, 47],⟨areaIndex (1,2,4),true,(302231/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[464, 11, 1, 450, 461, 445, 48],⟨areaIndex (1,2,5),true,(216101/1000000)⟩⟩, .regular ⟨.polynomial 12,[30, 13, 41, 451, 29, 14, 436],⟨areaIndex (0,7,8),true,(13593/125000)⟩⟩,
   .regular ⟨.polynomial 54,[61, 459, 54],⟨areaIndex (0,2,3),false,(167609/250000)⟩⟩, .regular ⟨.polynomial 68,[9, 1, 448],⟨areaIndex (0,2,8),true,(7981/20000)⟩⟩,
   .regular ⟨.polynomial 14,[461, 2, 17],⟨areaIndex (0,3,8),true,(15881/50000)⟩⟩, .regular ⟨.polynomial 69,[42, 51, 13],⟨areaIndex (1,2,3),true,(213543/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[16, 456, 451],⟨areaIndex (1,2,8),true,(18243/50000)⟩⟩, .regular ⟨.polynomial 63,[9, 14, 65],⟨areaIndex (1,3,4),true,(738977/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 458, 21],⟨areaIndex (1,3,8),true,(353123/1000000)⟩⟩, .regular ⟨.polynomial 56,[73, 41, 451],⟨areaIndex (2,3,8),false,(431731/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(431731/1000000)⟩, ⟨areaIndex (1,3,8),true,(353123/1000000)⟩, ⟨areaIndex (1,3,4),true,(738977/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(18243/50000)⟩, ⟨areaIndex (1,2,3),true,(213543/1000000)⟩, ⟨areaIndex (0,3,8),true,(15881/50000)⟩,
   ⟨areaIndex (0,2,8),true,(7981/20000)⟩, ⟨areaIndex (0,2,3),false,(167609/250000)⟩, ⟨areaIndex (0,7,8),true,(13593/125000)⟩,
   ⟨areaIndex (1,2,5),true,(216101/1000000)⟩, ⟨areaIndex (1,2,4),true,(302231/1000000)⟩, ⟨areaIndex (0,2,5),true,(201341/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 47,[458, 455, 22],⟨areaIndex (2,4,8),true,(18461/62500)⟩⟩, .regular ⟨.polynomial 48,[15, 456, 22],⟨areaIndex (2,5,8),true,(340569/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[454, 452, 28],⟨areaIndex (3,4,5),true,(321407/1000000)⟩⟩, .regular ⟨.polynomial 20,[22],⟨areaIndex (1,2,3),false,(244729/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1],⟨areaIndex (2,3,5),false,(678593/1000000)⟩⟩, .regular ⟨.polynomial 22,[54],⟨areaIndex (2,4,5),false,(72631/250000)⟩⟩,
   .regular ⟨.polynomial 22,[34],⟨areaIndex (2,3,4),false,(200921/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[453, 459, 36, 12, 453],⟨areaIndex (0,4,8),false,(10957/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[67, 31, 16, 475, 482, 12, 11],⟨areaIndex (1,2,7),true,(92139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[66, 464, 469, 0, 11, 58, 461],⟨areaIndex (3,4,7),true,(327601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[67, 465, 470, 1, 11, 28],⟨areaIndex (3,7,8),true,(15289/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,8, true⟩,[68, 466, 471, 2, 35, 10],⟨areaIndex (4,7,8),true,(55427/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(55427/500000)⟩, ⟨areaIndex (3,7,8),true,(15289/125000)⟩, ⟨areaIndex (3,4,7),true,(327601/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(92139/500000)⟩, ⟨areaIndex (0,4,8),false,(10957/25000)⟩, ⟨areaIndex (2,3,4),false,(200921/250000)⟩,
   ⟨areaIndex (2,4,5),false,(72631/250000)⟩, ⟨areaIndex (2,3,5),false,(678593/1000000)⟩, ⟨areaIndex (1,2,3),false,(244729/500000)⟩,
   ⟨areaIndex (3,4,5),true,(321407/1000000)⟩, ⟨areaIndex (2,5,8),true,(340569/1000000)⟩, ⟨areaIndex (2,4,8),true,(18461/62500)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[69, 467, 472, 3, 67, 10],⟨areaIndex (5,7,8),true,(5353/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[458, 465, 37, 14, 487, 20, 43],⟨areaIndex (0,2,8),false,(277847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[459, 466, 38, 15, 459],⟨areaIndex (1,4,8),false,(224109/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[460, 467, 39, 16, 25, 8],⟨areaIndex (2,4,8),false,(92839/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,5, false⟩,[461, 468, 40, 17, 25, 11, 10],⟨areaIndex (2,5,8),false,(432331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,3, true⟩,[73, 6, 477, 29, 13, 17],⟨areaIndex (2,3,7),false,(74153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 8, 476, 33, 492, 57, 56],⟨areaIndex (0,1,7),true,(4313/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[12, 471, 18, 37, 55, 465],⟨areaIndex (0,3,8),false,(202833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[13, 472, 19, 38, 16, 47],⟨areaIndex (1,2,8),false,(469361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 473, 20, 39, 25, 466],⟨areaIndex (1,3,8),false,(87489/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[15, 474, 21, 40, 32, 24],⟨areaIndex (1,4,8),true,(306567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 475, 22, 41, 16],⟨areaIndex (2,3,8),false,(103827/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(103827/250000)⟩, ⟨areaIndex (1,4,8),true,(306567/1000000)⟩, ⟨areaIndex (1,3,8),false,(87489/200000)⟩,
   ⟨areaIndex (1,2,8),false,(469361/1000000)⟩, ⟨areaIndex (0,3,8),false,(202833/500000)⟩, ⟨areaIndex (0,1,7),true,(4313/40000)⟩,
   ⟨areaIndex (2,3,7),false,(74153/200000)⟩, ⟨areaIndex (2,5,8),false,(432331/1000000)⟩, ⟨areaIndex (2,4,8),false,(92839/250000)⟩,
   ⟨areaIndex (1,4,8),false,(224109/500000)⟩, ⟨areaIndex (0,2,8),false,(277847/500000)⟩, ⟨areaIndex (5,7,8),true,(5353/50000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[17, 476, 23, 42, 52, 21],⟨areaIndex (4,5,8),true,(140843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[9, 13, 480, 483, 1, 477],⟨areaIndex (3,7,8),false,(46001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[9, 13, 481, 40, 56, 491, 18],⟨areaIndex (0,4,7),false,(388849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[10, 14, 482, 41, 54, 58, 12],⟨areaIndex (1,4,7),false,(188311/500000)⟩⟩,
   .regular ⟨.polynomial 23,[36, 16],⟨areaIndex (0,3,4),true,(45403/62500)⟩⟩, .regular ⟨.polynomial 41,[484, 18],⟨areaIndex (2,3,4),true,(361081/500000)⟩⟩,
   .regular ⟨.polynomial 42,[497, 38, 19],⟨areaIndex (0,3,8),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 24,[22, 491, 486],⟨areaIndex (1,2,8),true,(185139/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 492, 487],⟨areaIndex (1,2,7),false,(283361/1000000)⟩⟩, .regular ⟨.polynomial 64,[45, 50, 23],⟨areaIndex (1,3,4),true,(189077/250000)⟩⟩,
   .regular ⟨.polynomial 43,[46, 494, 23],⟨areaIndex (1,3,8),true,(359559/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 495, 24],⟨areaIndex (1,3,7),false,(222133/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,7),false,(222133/1000000)⟩, ⟨areaIndex (1,3,8),true,(359559/1000000)⟩, ⟨areaIndex (1,3,4),true,(189077/250000)⟩,
   ⟨areaIndex (1,2,7),false,(283361/1000000)⟩, ⟨areaIndex (1,2,8),true,(185139/500000)⟩, ⟨areaIndex (0,3,8),true,(40507/125000)⟩,
   ⟨areaIndex (2,3,4),true,(361081/500000)⟩, ⟨areaIndex (0,3,4),true,(45403/62500)⟩, ⟨areaIndex (1,4,7),false,(188311/500000)⟩,
   ⟨areaIndex (0,4,7),false,(388849/1000000)⟩, ⟨areaIndex (3,7,8),false,(46001/250000)⟩, ⟨areaIndex (4,5,8),true,(140843/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 50,[494, 491, 24],⟨areaIndex (2,4,8),true,(148427/500000)⟩⟩, .regular ⟨.polynomial 25,[489, 487, 12],⟨areaIndex (3,4,5),true,(326843/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[512, 9, 76, 74, 68],⟨areaIndex (0,1,3),true,(5401/31250)⟩⟩, .regular ⟨.polynomial 37,[0, 504, 510, 10, 74],⟨areaIndex (0,1,4),true,(121211/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[514, 17, 0, 8, 67],⟨areaIndex (0,1,8),true,(65509/500000)⟩⟩, .regular ⟨.polynomial 26,[50, 4, 9, 69, 24],⟨areaIndex (1,2,4),true,(316521/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[12, 497, 60, 500, 26],⟨areaIndex (2,3,7),true,(128627/500000)⟩⟩, .regular ⟨.polynomial 34,[4, 13, 14, 47, 488],⟨areaIndex (0,2,3),true,(313013/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[489, 39, 48, 6, 14],⟨areaIndex (1,3,5),false,(743737/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 7, 510, 11, 491],⟨areaIndex (1,4,5),true,(32381/250000)⟩⟩,
   .regular ⟨.polynomial 5,[492, 40, 511, 16, 8],⟨areaIndex (0,2,4),false,(274543/500000)⟩⟩, .regular ⟨.polynomial 29,[492, 41, 1, 17, 9],⟨areaIndex (1,2,4),false,(254389/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(254389/500000)⟩, ⟨areaIndex (0,2,4),false,(274543/500000)⟩, ⟨areaIndex (1,4,5),true,(32381/250000)⟩,
   ⟨areaIndex (1,3,5),false,(743737/1000000)⟩, ⟨areaIndex (0,2,3),true,(313013/1000000)⟩, ⟨areaIndex (2,3,7),true,(128627/500000)⟩,
   ⟨areaIndex (1,2,4),true,(316521/1000000)⟩, ⟨areaIndex (0,1,8),true,(65509/500000)⟩, ⟨areaIndex (0,1,4),true,(121211/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(5401/31250)⟩, ⟨areaIndex (3,4,5),true,(326843/1000000)⟩, ⟨areaIndex (2,4,8),true,(148427/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 61,[29, 38, 515, 65, 21],⟨areaIndex (1,3,7),true,(79437/500000)⟩⟩, .regular ⟨.polynomial 72,[0, 504, 509, 6, 23],⟨areaIndex (1,2,7),true,(2629/12500)⟩⟩,
   .regular ⟨.polynomial 72,[1, 505, 510, 7, 17],⟨areaIndex (3,7,8),true,(68287/500000)⟩⟩, .regular ⟨.polynomial 73,[57, 503, 20, 14, 27],⟨areaIndex (0,4,8),true,(80247/250000)⟩⟩,
   .regular ⟨.polynomial 36,[20, 504, 17, 15, 28],⟨areaIndex (1,4,8),true,(169961/500000)⟩⟩, .regular ⟨.polynomial 44,[0, 508, 513, 16, 32],⟨areaIndex (4,7,8),true,(126171/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[7, 9, 10, 8, 24, 525, 25],⟨areaIndex (1,2,5),false,(206947/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 9, 25, 526, 26, 64, 8],⟨areaIndex (1,3,5),true,(96411/200000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 516, 508, 6, 19, 7, 28],⟨areaIndex (2,3,8),true,(88871/250000)⟩⟩, .regular ⟨.polynomial 74,[28, 517, 47, 16, 524, 4, 30],⟨areaIndex (1,3,8),true,(182711/500000)⟩⟩,
   .regular ⟨.polynomial 10,[19, 516, 29, 8, 18, 15, 503],⟨areaIndex (0,2,7),true,(8947/40000)⟩⟩, .regular ⟨.polynomial 11,[30, 514, 511, 0, 28, 517, 51],⟨areaIndex (2,3,7),true,(67593/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(67593/250000)⟩, ⟨areaIndex (0,2,7),true,(8947/40000)⟩, ⟨areaIndex (1,3,8),true,(182711/500000)⟩,
   ⟨areaIndex (2,3,8),true,(88871/250000)⟩, ⟨areaIndex (1,3,5),true,(96411/200000)⟩, ⟨areaIndex (1,2,5),false,(206947/500000)⟩,
   ⟨areaIndex (4,7,8),true,(126171/1000000)⟩, ⟨areaIndex (1,4,8),true,(169961/500000)⟩, ⟨areaIndex (0,4,8),true,(80247/250000)⟩,
   ⟨areaIndex (3,7,8),true,(68287/500000)⟩, ⟨areaIndex (1,2,7),true,(2629/12500)⟩, ⟨areaIndex (1,3,7),true,(79437/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 39,[22, 10, 14, 0, 4, 518, 505],⟨areaIndex (2,5,7),true,(166147/1000000)⟩⟩, .regular ⟨.polynomial 75,[27, 516, 513, 11, 3, 519, 46],⟨areaIndex (2,3,7),true,(8637/31250)⟩⟩,
   .regular ⟨.polynomial 76,[24, 517, 512, 520, 514, 1, 44],⟨areaIndex (4,5,8),true,(29397/200000)⟩⟩, .regular ⟨.polynomial 77,[13, 515, 518, 29, 523, 33, 42],⟨areaIndex (3,4,7),true,(334619/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[17, 28, 22, 531, 24, 2, 0],⟨areaIndex (0,1,2),false,(176419/1000000)⟩⟩, .regular ⟨.polynomial 62,[539, 1, 23, 532, 25, 3, 29],⟨areaIndex (0,2,4),true,(16937/40000)⟩⟩,
   .regular ⟨.polynomial 65,[540, 517, 75, 533, 537, 4, 30],⟨areaIndex (0,2,5),true,(245123/1000000)⟩⟩, .regular ⟨.polynomial 66,[541, 13, 1, 527, 27, 522, 19],⟨areaIndex (0,7,8),true,(122617/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[535, 0, 17],⟨areaIndex (0,3,8),true,(352191/1000000)⟩⟩, .regular ⟨.polynomial 69,[37, 47, 12],⟨areaIndex (1,2,3),true,(288317/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 530, 525],⟨areaIndex (1,2,8),true,(2477/6250)⟩⟩, .regular ⟨.polynomial 56,[14, 34, 523],⟨areaIndex (2,3,4),true,(372669/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(372669/500000)⟩, ⟨areaIndex (1,2,8),true,(2477/6250)⟩, ⟨areaIndex (1,2,3),true,(288317/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(352191/1000000)⟩, ⟨areaIndex (0,7,8),true,(122617/1000000)⟩, ⟨areaIndex (0,2,5),true,(245123/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(16937/40000)⟩, ⟨areaIndex (0,1,2),false,(176419/1000000)⟩, ⟨areaIndex (3,4,7),true,(334619/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(29397/200000)⟩, ⟨areaIndex (2,3,7),true,(8637/31250)⟩, ⟨areaIndex (2,5,7),true,(166147/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 18,[524, 522, 9],⟨areaIndex (3,4,5),true,(66597/200000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (1,2,5),true,(288317/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,3),false,(206947/500000)⟩⟩, .regular ⟨.polynomial 21,[2],⟨areaIndex (2,3,5),false,(133403/200000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (2,4,5),false,(127331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,8, false⟩,[63, 532, 9, 18, 8, 20],⟨areaIndex (3,7,8),true,(137381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, true⟩,[524, 530, 26, 9, 13, 3, 30],⟨areaIndex (1,2,8),false,(43649/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[525, 531, 27, 10, 12, 3, 2],⟨areaIndex (2,5,8),false,(396011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[60, 2, 12, 547, 554, 10, 9],⟨areaIndex (1,2,7),true,(221573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[2, 536, 541, 0, 7, 1],⟨areaIndex (2,5,7),false,(165831/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(165831/1000000)⟩, ⟨areaIndex (1,2,7),true,(221573/1000000)⟩, ⟨areaIndex (2,5,8),false,(396011/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(43649/100000)⟩, ⟨areaIndex (3,7,8),true,(137381/1000000)⟩, ⟨areaIndex (2,4,5),false,(127331/500000)⟩,
   ⟨areaIndex (2,3,5),false,(133403/200000)⟩, ⟨areaIndex (1,2,3),false,(206947/500000)⟩, ⟨areaIndex (1,2,5),true,(288317/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(66597/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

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
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  exact false_of_endpoints (l := 21) (u := 0)
    (index := areaIndex (2,5,7)) (low := (166147/1000000))
    (high := (165831/1000000)) hb44
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RpmmStage0
