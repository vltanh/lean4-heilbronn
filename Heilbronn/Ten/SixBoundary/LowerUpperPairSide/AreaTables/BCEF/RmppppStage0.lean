module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppppStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩, ⟨areaIndex (1,4,9),false,(894341/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (584057/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (894341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (48513/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,1,2,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 8 0 2 4 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 8 2 4 5 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 5 7 0 1 2 4

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 1 2 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,2,4,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[(2,4,5),(1,2,4)]), ((-105741/100000),[(2,4,5)]), ((105741/100000),[(1,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 5 0 1 2 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(1,3,4),(1,2,4)]), ((-105741/100000),[(1,3,4)]), ((105741/100000),[(2,3,4)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 1 2 9 3 4 7 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (2,4,5) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,4,7) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,4,7) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 4 7 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 4 7 0 1 2 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 4 7 1 2 3 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,3,4)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def terms42 : SignedPoly := [((1),[(1,3,8),(1,2,8)]), ((-1023/1000),[(1,3,8)]), ((1023/1000),[(2,3,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 3) (c := 9) (d := 2) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   clause42_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 24, 17],⟨areaIndex (2,4,7),false,(9222/15625)⟩⟩, .regular ⟨.polynomial 1,[4, 17, 11],⟨areaIndex (1,2,8),false,(9222/15625)⟩⟩,
   .regular ⟨.polynomial 2,[27, 20, 24, 23, 4],⟨areaIndex (1,2,3),true,(72167/500000)⟩⟩, .regular ⟨.polynomial 3,[28, 18, 27, 19, 1],⟨areaIndex (1,4,7),true,(15501/125000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 16, 32, 29, 8],⟨areaIndex (1,2,5),true,(1171/8000)⟩⟩, .regular ⟨.polynomial 5,[30, 14, 0, 16, 6],⟨areaIndex (1,2,7),true,(119497/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 18, 33, 31, 10],⟨areaIndex (1,4,5),true,(78169/500000)⟩⟩, .regular ⟨.polynomial 7,[32, 12, 3, 17, 6],⟨areaIndex (1,4,8),true,(64447/500000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 37, 35, 31, 36, 0, 12],⟨areaIndex (1,5,8),true,(116203/1000000)⟩⟩, .regular ⟨.polynomial 9,[21, 24, 18, 1, 20, 0, 7],⟨areaIndex (4,5,7),true,(36919/200000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 0, 35, 36, 41, 19, 14],⟨areaIndex (1,5,7),true,(103797/1000000)⟩⟩, .regular ⟨.polynomial 11,[23, 26, 4, 19, 6, 16, 14],⟨areaIndex (5,7,8),true,(119419/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(119419/1000000)⟩, ⟨areaIndex (1,5,7),true,(103797/1000000)⟩, ⟨areaIndex (4,5,7),true,(36919/200000)⟩,
   ⟨areaIndex (1,5,8),true,(116203/1000000)⟩, ⟨areaIndex (1,4,8),true,(64447/500000)⟩, ⟨areaIndex (1,4,5),true,(78169/500000)⟩,
   ⟨areaIndex (1,2,7),true,(119497/1000000)⟩, ⟨areaIndex (1,2,5),true,(1171/8000)⟩, ⟨areaIndex (1,4,7),true,(15501/125000)⟩,
   ⟨areaIndex (1,2,3),true,(72167/500000)⟩, ⟨areaIndex (1,2,8),false,(9222/15625)⟩, ⟨areaIndex (2,4,7),false,(9222/15625)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[15, 4, 22],⟨areaIndex (1,2,8),false,(277157/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 28, 21],⟨areaIndex (1,2,8),true,(305497/1000000)⟩⟩,
   .support 14 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (105741/100000)⟩ [26, 17] ⟨areaIndex (1,4,5),true,(92279/500000)⟩, .support 15 ⟨areaIndex (1,3,4), areaIndex (1,2,4), areaIndex (2,3,4), (105741/100000)⟩ [36, 18] ⟨areaIndex (2,3,4),true,(92279/500000)⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (2,4,5),false,(407721/500000)⟩⟩, .regular ⟨.polynomial 16,[29],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[21, 28, 10, 4, 39, 2],⟨areaIndex (3,4,8),true,(113797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[22, 29, 11, 5, 4, 31],⟨areaIndex (4,5,8),true,(27471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, true⟩,[7, 28, 35, 14, 45, 12],⟨areaIndex (1,4,7),true,(72111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[8, 29, 36, 15, 6, 33, 1],⟨areaIndex (4,5,7),true,(47733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[5, 0, 31, 33, 26, 49],⟨areaIndex (0,4,7),false,(89549/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[6, 1, 32, 34, 48, 18],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(129231/1000000)⟩, ⟨areaIndex (0,4,7),false,(89549/200000)⟩, ⟨areaIndex (4,5,7),true,(47733/200000)⟩,
   ⟨areaIndex (1,4,7),true,(72111/500000)⟩, ⟨areaIndex (4,5,8),true,(27471/200000)⟩, ⟨areaIndex (3,4,8),true,(113797/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(407721/500000)⟩, ⟨areaIndex (2,3,4),true,(92279/500000)⟩,
   ⟨areaIndex (1,4,5),true,(92279/500000)⟩, ⟨areaIndex (1,2,8),true,(305497/1000000)⟩, ⟨areaIndex (1,2,8),false,(277157/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[7, 2, 33, 35, 27, 9],⟨areaIndex (1,4,7),false,(358961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 3, 34, 36, 9, 39],⟨areaIndex (2,3,7),true,(163361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,4, true⟩,[9, 4, 35, 37, 9],⟨areaIndex (2,4,7),false,(483777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 5, 36, 38, 9, 27],⟨areaIndex (3,4,7),false,(13627/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 6, 37, 39, 11],⟨areaIndex (4,5,7),false,(221721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 34, 37, 39, 41, 7],⟨areaIndex (4,5,8),true,(179293/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[2, 35, 36, 11, 51, 9],⟨areaIndex (1,4,8),true,(185647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[3, 36, 37, 12, 51, 16, 20],⟨areaIndex (1,5,8),true,(23449/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,7, true⟩,[4, 37, 38, 13, 6, 43],⟨areaIndex (2,7,8),true,(47171/500000)⟩⟩, .regular ⟨.polynomial 17,[38, 21],⟨areaIndex (2,4,5),true,(719269/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 3, 44],⟨areaIndex (1,2,8),false,(497561/1000000)⟩⟩, .regular ⟨.polynomial 18,[18, 45, 5],⟨areaIndex (2,5,8),false,(543149/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(543149/1000000)⟩, ⟨areaIndex (1,2,8),false,(497561/1000000)⟩, ⟨areaIndex (2,4,5),true,(719269/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(47171/500000)⟩, ⟨areaIndex (1,5,8),true,(23449/125000)⟩, ⟨areaIndex (1,4,8),true,(185647/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(179293/1000000)⟩, ⟨areaIndex (4,5,7),false,(221721/500000)⟩, ⟨areaIndex (3,4,7),false,(13627/31250)⟩,
   ⟨areaIndex (2,4,7),false,(483777/1000000)⟩, ⟨areaIndex (2,3,7),true,(163361/1000000)⟩, ⟨areaIndex (1,4,7),false,(358961/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[46, 3, 41],⟨areaIndex (2,4,7),true,(140171/500000)⟩⟩, .regular ⟨.polynomial 20,[18, 43, 42],⟨areaIndex (3,4,7),true,(299797/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[63, 53, 14, 7, 3],⟨areaIndex (1,4,7),true,(88967/500000)⟩⟩, .regular ⟨.polynomial 4,[71, 5, 67, 64, 43],⟨areaIndex (1,2,5),true,(1863/12500)⟩⟩,
   .regular ⟨.polynomial 5,[65, 49, 0, 3, 23],⟨areaIndex (1,2,7),true,(32597/250000)⟩⟩, .regular ⟨.polynomial 21,[38, 48, 62, 54, 23],⟨areaIndex (1,3,9),true,(254787/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[63, 52, 11, 26, 45],⟨areaIndex (3,4,8),true,(127291/1000000)⟩⟩, .regular ⟨.polynomial 23,[45, 25, 68, 50, 64],⟨areaIndex (2,4,9),false,(60267/200000)⟩⟩,
   .regular ⟨.polynomial 24,[47, 15, 5, 10, 7],⟨areaIndex (1,4,5),false,(192819/250000)⟩⟩, .regular ⟨.polynomial 25,[66, 50, 6, 2, 17],⟨areaIndex (1,4,8),true,(3999/20000)⟩⟩,
   .regular ⟨.polynomial 26,[48, 18, 7, 53, 67],⟨areaIndex (4,7,9),false,(538101/1000000)⟩⟩, .regular ⟨.polynomial 27,[77, 13, 74, 7, 2],⟨areaIndex (0,2,5),true,(1047/10000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(1047/10000)⟩, ⟨areaIndex (4,7,9),false,(538101/1000000)⟩, ⟨areaIndex (1,4,8),true,(3999/20000)⟩,
   ⟨areaIndex (1,4,5),false,(192819/250000)⟩, ⟨areaIndex (2,4,9),false,(60267/200000)⟩, ⟨areaIndex (3,4,8),true,(127291/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(254787/1000000)⟩, ⟨areaIndex (1,2,7),true,(32597/250000)⟩, ⟨areaIndex (1,2,5),true,(1863/12500)⟩,
   ⟨areaIndex (1,4,7),true,(88967/500000)⟩, ⟨areaIndex (3,4,7),true,(299797/1000000)⟩, ⟨areaIndex (2,4,7),true,(140171/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[7, 53, 63, 11, 23],⟨areaIndex (2,7,8),true,(26603/250000)⟩⟩, .regular ⟨.polynomial 29,[68, 54, 64, 11, 24],⟨areaIndex (3,7,8),true,(50883/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 65, 59, 4, 13, 18, 15],⟨areaIndex (4,5,7),true,(69377/250000)⟩⟩, .regular ⟨.polynomial 30,[56, 11, 66, 17, 5, 60, 15],⟨areaIndex (1,4,7),true,(182911/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[84, 1, 4, 0, 82, 15, 29],⟨areaIndex (1,2,5),true,(158641/1000000)⟩⟩, .regular ⟨.polynomial 32,[66, 1, 11, 16, 75, 15, 6],⟨areaIndex (1,2,3),true,(108083/500000)⟩⟩,
   .regular ⟨.polynomial 11,[20, 69, 39, 5, 1, 59, 57],⟨areaIndex (5,7,8),true,(65243/500000)⟩⟩, .regular ⟨.polynomial 33,[58, 76, 37],⟨areaIndex (1,2,3),false,(24263/62500)⟩⟩,
   .regular ⟨.polynomial 12,[59, 10, 66],⟨areaIndex (1,2,8),false,(241629/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 72, 8],⟨areaIndex (1,2,8),true,(1649/5000)⟩⟩,
   .regular ⟨.polynomial 34,[68, 9, 63],⟨areaIndex (2,4,7),true,(73103/250000)⟩⟩, .support 14 ⟨areaIndex (2,4,5), areaIndex (1,2,4), areaIndex (1,4,5), (105741/100000)⟩ [25, 62] ⟨areaIndex (1,4,5),true,(95639/500000)⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(95639/500000)⟩, ⟨areaIndex (2,4,7),true,(73103/250000)⟩, ⟨areaIndex (1,2,8),true,(1649/5000)⟩,
   ⟨areaIndex (1,2,8),false,(241629/500000)⟩, ⟨areaIndex (1,2,3),false,(24263/62500)⟩, ⟨areaIndex (5,7,8),true,(65243/500000)⟩,
   ⟨areaIndex (1,2,3),true,(108083/500000)⟩, ⟨areaIndex (1,2,5),true,(158641/1000000)⟩, ⟨areaIndex (1,4,7),true,(182911/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(69377/250000)⟩, ⟨areaIndex (3,7,8),true,(50883/500000)⟩, ⟨areaIndex (2,7,8),true,(26603/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[6],⟨areaIndex (1,2,5),true,(108083/500000)⟩⟩, .regular ⟨.polynomial 16,[27],⟨areaIndex (2,3,4),false,(280731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,2,5, false⟩,[65, 72, 16, 4, 1, 45],⟨areaIndex (2,5,8),false,(240893/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[66, 73, 17, 5, 84, 47],⟨areaIndex (3,4,8),true,(32673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,4,5, false⟩,[67, 74, 18, 6, 4, 30],⟨areaIndex (4,5,8),true,(1041/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,1,4, true⟩,[8, 16, 80, 24, 90, 19],⟨areaIndex (1,4,7),true,(11719/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[9, 17, 81, 25, 6, 32, 1],⟨areaIndex (4,5,7),true,(74363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[50, 0, 76, 8, 92, 6],⟨areaIndex (1,2,7),true,(31333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[51, 1, 77, 9, 52, 82],⟨areaIndex (2,3,7),true,(85101/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[52, 2, 78, 10, 7, 69],⟨areaIndex (3,4,7),false,(406801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[0, 75, 20, 6, 91, 4],⟨areaIndex (1,4,8),true,(13681/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,7, true⟩,[1, 76, 21, 7, 2, 12],⟨areaIndex (2,7,8),true,(5603/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(5603/50000)⟩, ⟨areaIndex (1,4,8),true,(13681/62500)⟩, ⟨areaIndex (3,4,7),false,(406801/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(85101/500000)⟩, ⟨areaIndex (1,2,7),true,(31333/200000)⟩, ⟨areaIndex (4,5,7),true,(74363/250000)⟩,
   ⟨areaIndex (1,4,7),true,(11719/62500)⟩, ⟨areaIndex (4,5,8),true,(1041/5000)⟩, ⟨areaIndex (3,4,8),true,(32673/250000)⟩,
   ⟨areaIndex (2,5,8),false,(240893/500000)⟩, ⟨areaIndex (2,3,4),false,(280731/1000000)⟩, ⟨areaIndex (1,2,5),true,(108083/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 17,[77, 17],⟨areaIndex (2,4,5),true,(22823/31250)⟩⟩, .regular ⟨.polynomial 0,[76, 5, 14],⟨areaIndex (1,4,7),false,(327131/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[77, 3, 84],⟨areaIndex (1,2,8),false,(58039/125000)⟩⟩, .regular ⟨.polynomial 19,[85, 3, 80],⟨areaIndex (2,4,7),true,(14903/50000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 78, 98, 97, 101],⟨areaIndex (1,3,9),false,(16291/40000)⟩⟩, .regular ⟨.polynomial 3,[102, 92, 9, 6, 2],⟨areaIndex (1,4,7),true,(3326/15625)⟩⟩,
   .regular ⟨.polynomial 36,[103, 91, 100, 62, 34],⟨areaIndex (1,2,3),true,(135573/500000)⟩⟩, .regular ⟨.polynomial 36,[104, 92, 101, 63, 23],⟨areaIndex (2,4,9),true,(210469/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[64, 89, 94, 4, 63],⟨areaIndex (2,3,7),true,(173083/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 88, 102, 94, 19],⟨areaIndex (1,3,9),true,(319731/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 89, 103, 95, 5],⟨areaIndex (2,3,4),true,(55097/250000)⟩⟩, .regular ⟨.polynomial 38,[104, 7, 5, 0, 86],⟨areaIndex (3,4,7),true,(32693/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(32693/100000)⟩, ⟨areaIndex (2,3,4),true,(55097/250000)⟩, ⟨areaIndex (1,3,9),true,(319731/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(173083/1000000)⟩, ⟨areaIndex (2,4,9),true,(210469/1000000)⟩, ⟨areaIndex (1,2,3),true,(135573/500000)⟩,
   ⟨areaIndex (1,4,7),true,(3326/15625)⟩, ⟨areaIndex (1,3,9),false,(16291/40000)⟩, ⟨areaIndex (2,4,7),true,(14903/50000)⟩,
   ⟨areaIndex (1,2,8),false,(58039/125000)⟩, ⟨areaIndex (1,4,7),false,(327131/1000000)⟩, ⟨areaIndex (2,4,5),true,(22823/31250)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 22,[105, 94, 13, 1, 87],⟨areaIndex (3,4,8),true,(145301/1000000)⟩⟩, .regular ⟨.polynomial 23,[110, 92, 106, 5, 87],⟨areaIndex (2,3,4),true,(235489/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[88, 24, 107, 6, 111],⟨areaIndex (3,4,9),false,(151303/1000000)⟩⟩, .regular ⟨.polynomial 25,[108, 92, 9, 2, 17],⟨areaIndex (1,4,8),true,(3667/15625)⟩⟩,
   .regular ⟨.polynomial 26,[90, 18, 10, 95, 109],⟨areaIndex (4,7,9),false,(49571/100000)⟩⟩, .regular ⟨.polynomial 39,[108, 13, 11, 8, 19],⟨areaIndex (1,2,7),true,(39677/250000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 95, 105, 14, 16],⟨areaIndex (2,7,8),true,(64927/500000)⟩⟩, .regular ⟨.polynomial 29,[110, 96, 106, 7, 17],⟨areaIndex (3,7,8),true,(119381/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[97, 31, 107, 19, 4, 101, 29],⟨areaIndex (1,4,7),true,(228007/1000000)⟩⟩, .regular ⟨.polynomial 32,[106, 0, 11, 17, 115, 9, 4],⟨areaIndex (1,2,3),true,(296359/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 6, 104],⟨areaIndex (1,2,8),false,(11213/25000)⟩⟩, .regular ⟨.polynomial 13,[5, 110, 4],⟨areaIndex (1,2,8),true,(190781/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(190781/500000)⟩, ⟨areaIndex (1,2,8),false,(11213/25000)⟩, ⟨areaIndex (1,2,3),true,(296359/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(228007/1000000)⟩, ⟨areaIndex (3,7,8),true,(119381/1000000)⟩, ⟨areaIndex (2,7,8),true,(64927/500000)⟩,
   ⟨areaIndex (1,2,7),true,(39677/250000)⟩, ⟨areaIndex (4,7,9),false,(49571/100000)⟩, ⟨areaIndex (1,4,8),true,(3667/15625)⟩,
   ⟨areaIndex (3,4,9),false,(151303/1000000)⟩, ⟨areaIndex (2,3,4),true,(235489/1000000)⟩, ⟨areaIndex (3,4,8),true,(145301/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[14, 98, 9],⟨areaIndex (1,3,4),false,(725913/1000000)⟩⟩, .regular ⟨.polynomial 41,[116, 112, 5],⟨areaIndex (1,3,8),true,(305381/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 7, 103],⟨areaIndex (2,4,7),true,(157927/500000)⟩⟩, .support 42 ⟨areaIndex (1,3,8), areaIndex (1,2,8), areaIndex (2,3,8), (1023/1000)⟩ [1, 4] ⟨areaIndex (2,3,8),true,(17149/100000)⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 8,1,3, true⟩,[103, 110, 12, 4, 6, 3],⟨areaIndex (1,3,8),false,(164927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 8,3,4, false⟩,[104, 111, 13, 5, 122, 15],⟨areaIndex (3,4,8),true,(3087/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,8, false⟩,[7, 11, 117, 12, 4, 2],⟨areaIndex (3,7,8),true,(123971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, true⟩,[6, 1, 15, 5, 106, 17],⟨areaIndex (2,4,8),false,(122587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,4, true⟩,[3, 1, 119, 123, 107, 18, 0],⟨areaIndex (2,4,7),false,(76671/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(76671/250000)⟩, ⟨areaIndex (2,4,8),false,(122587/1000000)⟩, ⟨areaIndex (3,7,8),true,(123971/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(3087/20000)⟩, ⟨areaIndex (1,3,8),false,(164927/500000)⟩, ⟨areaIndex (2,3,8),true,(17149/100000)⟩,
   ⟨areaIndex (2,4,7),true,(157927/500000)⟩, ⟨areaIndex (1,3,8),true,(305381/1000000)⟩, ⟨areaIndex (1,3,4),false,(725913/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 6) (u := 0)
    (index := areaIndex (2,4,7)) (low := (157927/500000))
    (high := (76671/250000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppppStage0
