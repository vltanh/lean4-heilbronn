module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119811/1000000),(168467/200000)), ((105659/1000000),(589857/1000000)), ((93/250),(881867/1000000)), ((415943/1000000),(907/1000)), ((105659/1000000),(881867/1000000)), ((415943/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((105659/1000000),(907/1000)), ((119811/1000000),(907/1000)), ((557493/1000000),(1)), ((119813/1000000),(119149/157000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) true, Bracket.fact (3,5,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,2,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(84520427471/100000000000)⟩, ⟨areaIndex (3,4,5),false,(584057/1000000)⟩, ⟨areaIndex (2,4,5),false,(881867/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(118133/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (84520427471/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179872185911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118133/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,4,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 2 5 0 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 7 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 4 8 2 3 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 8 0 2 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,4,5,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((1),[(3,4,7),(3,4,5)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(3,5,7)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(4,7,8)]), ((-1),[(5,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,4) 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,3,4,5⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,4,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((1),[(2,4,7),(3,4,7)]), ((-1023/1000),[(2,4,7)]), ((1023/1000),[(2,3,7)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 2) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation31 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,5,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 8 2 3 4 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 35, 30],⟨areaIndex (2,4,7),false,(695867/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 30, 17],⟨areaIndex (0,2,8),false,(695867/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 14, 12],⟨areaIndex (4,5,8),false,(398057/1000000)⟩⟩, .regular ⟨.polynomial 3,[40, 29, 38, 32, 1],⟨areaIndex (0,4,7),true,(105179/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 18, 40, 21, 6],⟨areaIndex (0,2,7),true,(10261/100000)⟩⟩, .regular ⟨.polynomial 5,[26, 19, 25, 22, 7],⟨areaIndex (2,3,7),true,(144051/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 23, 2, 24, 11],⟨areaIndex (4,5,7),true,(22439/200000)⟩⟩, .regular ⟨.polynomial 7,[25, 15, 23, 0, 6],⟨areaIndex (4,5,8),true,(3367/31250)⟩⟩,
   .regular ⟨.polynomial 8,[41, 25, 36, 29, 40, 26, 13],⟨areaIndex (3,5,7),true,(28767/250000)⟩⟩, .regular ⟨.polynomial 9,[42, 25, 19, 46, 36, 30, 11],⟨areaIndex (0,3,8),true,(95453/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 24, 23, 46, 42, 28, 13],⟨areaIndex (0,4,7),true,(3769/31250)⟩⟩, .regular ⟨.polynomial 11,[28, 21, 19, 31, 27, 2, 12],⟨areaIndex (2,7,8),true,(64489/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(64489/500000)⟩, ⟨areaIndex (0,4,7),true,(3769/31250)⟩, ⟨areaIndex (0,3,8),true,(95453/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(28767/250000)⟩, ⟨areaIndex (4,5,8),true,(3367/31250)⟩, ⟨areaIndex (4,5,7),true,(22439/200000)⟩,
   ⟨areaIndex (2,3,7),true,(144051/1000000)⟩, ⟨areaIndex (0,2,7),true,(10261/100000)⟩, ⟨areaIndex (0,4,7),true,(105179/1000000)⟩,
   ⟨areaIndex (4,5,8),false,(398057/1000000)⟩, ⟨areaIndex (0,2,8),false,(695867/1000000)⟩, ⟨areaIndex (2,4,7),false,(695867/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 44, 43, 6, 48, 25, 17],⟨areaIndex (3,5,7),true,(58901/500000)⟩⟩, .regular ⟨.polynomial 13,[33, 21, 0, 29, 27, 25, 10],⟨areaIndex (2,3,7),true,(146429/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 40, 45, 2, 50, 22, 19],⟨areaIndex (5,7,8),true,(96597/1000000)⟩⟩, .regular ⟨.polynomial 15,[31, 3, 23],⟨areaIndex (2,4,7),true,(157489/500000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 4, 1],⟨areaIndex (2,5,8),true,(12743/40000)⟩⟩, .regular ⟨.polynomial 17,[29, 27, 9],⟨areaIndex (3,4,5),true,(18359/62500)⟩⟩,
   .support 18 ⟨areaIndex (3,4,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [31, 19] ⟨areaIndex (3,5,7),true,(119711/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(44141/62500)⟩⟩,
   .regular ⟨.polynomial 20,[38],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[27, 7, 53, 16, 52, 39, 3],⟨areaIndex (4,5,7),true,(3561/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[28, 8, 54, 17, 49, 5, 32],⟨areaIndex (5,7,8),true,(4653/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[3, 4, 37, 9, 44, 25],⟨areaIndex (2,4,7),false,(60071/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(60071/100000)⟩, ⟨areaIndex (5,7,8),true,(4653/40000)⟩, ⟨areaIndex (4,5,7),true,(3561/20000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(44141/62500)⟩, ⟨areaIndex (3,5,7),true,(119711/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(18359/62500)⟩, ⟨areaIndex (2,5,8),true,(12743/40000)⟩, ⟨areaIndex (2,4,7),true,(157489/500000)⟩,
   ⟨areaIndex (5,7,8),true,(96597/1000000)⟩, ⟨areaIndex (2,3,7),true,(146429/1000000)⟩, ⟨areaIndex (3,5,7),true,(58901/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[4, 5, 38, 10, 3, 25],⟨areaIndex (3,4,7),false,(230009/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[27, 3, 39, 9, 62, 61],⟨areaIndex (0,2,7),true,(26601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[28, 4, 40, 10, 47, 46],⟨areaIndex (2,3,7),true,(161021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 35, 15, 43, 64, 16],⟨areaIndex (0,4,8),true,(25223/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 36, 16, 44, 46, 6],⟨areaIndex (4,5,8),true,(135007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[30, 0, 39, 41, 61, 18, 57],⟨areaIndex (0,7,8),true,(24349/250000)⟩⟩,
   .regular ⟨.polynomial 21,[0, 38],⟨areaIndex (0,2,4),true,(348623/500000)⟩⟩, .regular ⟨.polynomial 22,[39, 8],⟨areaIndex (2,4,5),true,(28647/40000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 4, 48],⟨areaIndex (0,2,8),false,(20711/31250)⟩⟩, .regular ⟨.polynomial 23,[23, 5, 45],⟨areaIndex (0,3,4),true,(39321/125000)⟩⟩,
   .regular ⟨.polynomial 2,[46, 44, 5],⟨areaIndex (3,4,5),true,(321007/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 5, 9, 7, 2],⟨areaIndex (0,4,7),true,(15339/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(15339/125000)⟩, ⟨areaIndex (3,4,5),true,(321007/1000000)⟩, ⟨areaIndex (0,3,4),true,(39321/125000)⟩,
   ⟨areaIndex (0,2,8),false,(20711/31250)⟩, ⟨areaIndex (2,4,5),true,(28647/40000)⟩, ⟨areaIndex (0,2,4),true,(348623/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24349/250000)⟩, ⟨areaIndex (4,5,8),true,(135007/1000000)⟩, ⟨areaIndex (0,4,8),true,(25223/200000)⟩,
   ⟨areaIndex (2,3,7),true,(161021/1000000)⟩, ⟨areaIndex (0,2,7),true,(26601/250000)⟩, ⟨areaIndex (3,4,7),false,(230009/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 24,[41, 16, 72, 57, 4],⟨areaIndex (0,2,3),false,(854313/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 51, 73, 21, 39],⟨areaIndex (0,2,7),true,(106747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[62, 53, 60, 6, 42],⟨areaIndex (2,5,9),true,(96949/1000000)⟩⟩, .regular ⟨.polynomial 26,[60, 0, 58, 7, 19],⟨areaIndex (2,4,9),true,(55261/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 48, 4, 56, 16],⟨areaIndex (0,4,8),true,(126943/1000000)⟩⟩, .regular ⟨.polynomial 28,[9, 52, 1, 6, 41],⟨areaIndex (2,3,4),true,(60389/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 50, 58, 20, 18],⟨areaIndex (4,5,8),true,(138441/1000000)⟩⟩, .regular ⟨.polynomial 8,[76, 27, 71, 1, 75, 11, 48],⟨areaIndex (3,5,7),true,(3037/25000)⟩⟩,
   .regular ⟨.polynomial 9,[77, 60, 54, 13, 71, 2, 46],⟨areaIndex (0,3,8),true,(48037/500000)⟩⟩, .regular ⟨.polynomial 10,[11, 59, 58, 81, 77, 13, 25],⟨areaIndex (0,4,7),true,(172467/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[30, 56, 54, 66, 62, 2, 47],⟨areaIndex (2,7,8),true,(8483/62500)⟩⟩, .regular ⟨.polynomial 12,[15, 79, 78, 20, 83, 60, 52],⟨areaIndex (3,5,7),true,(12193/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12193/100000)⟩, ⟨areaIndex (2,7,8),true,(8483/62500)⟩, ⟨areaIndex (0,4,7),true,(172467/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(48037/500000)⟩, ⟨areaIndex (3,5,7),true,(3037/25000)⟩, ⟨areaIndex (4,5,8),true,(138441/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(60389/500000)⟩, ⟨areaIndex (0,4,8),true,(126943/1000000)⟩, ⟨areaIndex (2,4,9),true,(55261/500000)⟩,
   ⟨areaIndex (2,5,9),true,(96949/1000000)⟩, ⟨areaIndex (0,2,7),true,(106747/1000000)⟩, ⟨areaIndex (0,2,3),false,(854313/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[53, 7, 64],⟨areaIndex (0,2,8),false,(165481/250000)⟩⟩, .regular ⟨.polynomial 15,[65, 2, 57],⟨areaIndex (2,4,7),true,(5027/15625)⟩⟩,
   .regular ⟨.polynomial 16,[64, 3, 27],⟨areaIndex (2,5,8),true,(345053/1000000)⟩⟩, .regular ⟨.polynomial 17,[63, 61, 8],⟨areaIndex (3,4,5),true,(324441/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 27] ⟨areaIndex (2,3,7),true,(88527/500000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(675559/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(439611/500000)⟩⟩, .regular ⟨.polynomial 20,[23],⟨areaIndex (2,3,4),false,(11353/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 88, 18, 83, 5, 66],⟨areaIndex (5,7,8),true,(60219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 27, 19, 88, 25, 14],⟨areaIndex (4,5,7),true,(96011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 72, 5, 16, 3],⟨areaIndex (2,4,7),false,(58287/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 73, 6, 3, 60],⟨areaIndex (3,4,7),false,(224733/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(224733/500000)⟩, ⟨areaIndex (2,4,7),false,(58287/100000)⟩, ⟨areaIndex (4,5,7),true,(96011/500000)⟩,
   ⟨areaIndex (5,7,8),true,(60219/500000)⟩, ⟨areaIndex (2,3,4),false,(11353/40000)⟩, ⟨areaIndex (2,4,5),false,(439611/500000)⟩,
   ⟨areaIndex (2,3,5),false,(675559/1000000)⟩, ⟨areaIndex (2,3,7),true,(88527/500000)⟩, ⟨areaIndex (3,4,5),true,(324441/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(345053/1000000)⟩, ⟨areaIndex (2,4,7),true,(5027/15625)⟩, ⟨areaIndex (0,2,8),false,(165481/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[1, 68, 13, 76, 29, 14],⟨areaIndex (0,4,8),true,(138767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 69, 14, 77, 29, 3],⟨areaIndex (4,5,8),true,(144907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[63, 0, 72, 74, 94, 16, 90],⟨areaIndex (0,7,8),true,(105653/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 71],⟨areaIndex (0,2,4),true,(705503/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[72, 7],⟨areaIndex (2,4,5),true,(22509/31250)⟩⟩, .regular ⟨.polynomial 23,[20, 4, 77],⟨areaIndex (0,3,4),true,(327841/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[78, 76, 4],⟨areaIndex (3,4,5),true,(330907/1000000)⟩⟩, .regular ⟨.polynomial 24,[72, 13, 103, 25, 2],⟨areaIndex (0,2,3),false,(81151/100000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 82, 104, 18, 13],⟨areaIndex (0,2,7),true,(21731/200000)⟩⟩, .regular ⟨.polynomial 25,[93, 29, 91, 4, 73],⟨areaIndex (2,5,9),true,(49771/500000)⟩⟩,
   .regular ⟨.polynomial 26,[28, 0, 89, 5, 16],⟨areaIndex (2,4,9),true,(116953/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 79, 25, 87, 12],⟨areaIndex (0,4,8),true,(35021/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(35021/250000)⟩, ⟨areaIndex (2,4,9),true,(116953/1000000)⟩, ⟨areaIndex (2,5,9),true,(49771/500000)⟩,
   ⟨areaIndex (0,2,7),true,(21731/200000)⟩, ⟨areaIndex (0,2,3),false,(81151/100000)⟩, ⟨areaIndex (3,4,5),true,(330907/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(327841/1000000)⟩, ⟨areaIndex (2,4,5),true,(22509/31250)⟩, ⟨areaIndex (0,2,4),true,(705503/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(105653/1000000)⟩, ⟨areaIndex (4,5,8),true,(144907/1000000)⟩, ⟨areaIndex (0,4,8),true,(138767/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[7, 83, 1, 5, 72],⟨areaIndex (2,3,4),true,(125043/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 81, 89, 15, 14],⟨areaIndex (4,5,8),true,(145563/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[107, 24, 102, 1, 106, 9, 79],⟨areaIndex (3,5,7),true,(4923/40000)⟩⟩, .regular ⟨.polynomial 9,[108, 91, 85, 11, 102, 2, 20],⟨areaIndex (0,3,8),true,(12211/125000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 90, 89, 112, 108, 11, 22],⟨areaIndex (0,4,7),true,(182697/1000000)⟩⟩, .regular ⟨.polynomial 11,[27, 87, 85, 97, 93, 2, 78],⟨areaIndex (2,7,8),true,(137057/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 110, 109, 25, 114, 91, 83],⟨areaIndex (3,5,7),true,(62027/500000)⟩⟩, .regular ⟨.polynomial 29,[84, 7, 95],⟨areaIndex (0,2,8),false,(648783/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[96, 2, 88],⟨areaIndex (2,4,7),true,(323057/1000000)⟩⟩, .regular ⟨.polynomial 16,[95, 3, 24],⟨areaIndex (2,5,8),true,(70099/200000)⟩⟩,
   .regular ⟨.polynomial 17,[94, 92, 8],⟨areaIndex (3,4,5),true,(331563/1000000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 23] ⟨areaIndex (2,3,7),true,(90559/500000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(90559/500000)⟩, ⟨areaIndex (3,4,5),true,(331563/1000000)⟩, ⟨areaIndex (2,5,8),true,(70099/200000)⟩,
   ⟨areaIndex (2,4,7),true,(323057/1000000)⟩, ⟨areaIndex (0,2,8),false,(648783/1000000)⟩, ⟨areaIndex (3,5,7),true,(62027/500000)⟩,
   ⟨areaIndex (2,7,8),true,(137057/1000000)⟩, ⟨areaIndex (0,4,7),true,(182697/1000000)⟩, ⟨areaIndex (0,3,8),true,(12211/125000)⟩,
   ⟨areaIndex (3,5,7),true,(4923/40000)⟩, ⟨areaIndex (4,5,8),true,(145563/1000000)⟩, ⟨areaIndex (2,3,4),true,(125043/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(668437/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(874957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(8741/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 119, 18, 114, 5, 97],⟨areaIndex (5,7,8),true,(122509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 25, 19, 119, 23, 14],⟨areaIndex (4,5,7),true,(40791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 103, 5, 16, 3],⟨areaIndex (2,4,7),false,(114689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 104, 6, 3, 91],⟨areaIndex (3,4,7),false,(89263/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 105, 10, 5],⟨areaIndex (4,5,7),false,(4589/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 100, 14, 108, 28, 15],⟨areaIndex (0,4,8),true,(72023/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 101, 15, 109, 28, 4],⟨areaIndex (4,5,8),true,(149891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[95, 0, 104, 106, 126, 17, 122],⟨areaIndex (0,7,8),true,(53641/500000)⟩⟩, .regular ⟨.polynomial 21,[0, 103],⟨areaIndex (0,2,4),true,(176783/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(176783/250000)⟩, ⟨areaIndex (0,7,8),true,(53641/500000)⟩, ⟨areaIndex (4,5,8),true,(149891/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(72023/500000)⟩, ⟨areaIndex (4,5,7),false,(4589/10000)⟩, ⟨areaIndex (3,4,7),false,(89263/200000)⟩,
   ⟨areaIndex (2,4,7),false,(114689/200000)⟩, ⟨areaIndex (4,5,7),true,(40791/200000)⟩, ⟨areaIndex (5,7,8),true,(122509/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(8741/31250)⟩, ⟨areaIndex (2,4,5),false,(874957/1000000)⟩, ⟨areaIndex (2,3,5),false,(668437/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[104, 8],⟨areaIndex (2,4,5),true,(722359/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 4, 109],⟨areaIndex (0,3,4),true,(167367/500000)⟩⟩,
   .regular ⟨.polynomial 2,[110, 108, 4],⟨areaIndex (3,4,5),true,(335891/1000000)⟩⟩, .regular ⟨.polynomial 24,[104, 14, 135, 26, 2],⟨areaIndex (0,2,3),false,(39997/50000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 114, 136, 19, 14],⟨areaIndex (0,2,7),true,(109499/1000000)⟩⟩, .regular ⟨.polynomial 25,[125, 30, 123, 4, 105],⟨areaIndex (2,5,9),true,(1257/12500)⟩⟩,
   .regular ⟨.polynomial 26,[29, 0, 121, 5, 17],⟨areaIndex (2,4,9),true,(119313/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 111, 26, 119, 13],⟨areaIndex (0,4,8),true,(14431/100000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 115, 1, 5, 104],⟨areaIndex (2,3,4),true,(63449/500000)⟩⟩, .regular ⟨.polynomial 7,[8, 113, 121, 16, 15],⟨areaIndex (4,5,8),true,(150227/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[137, 27, 134, 7, 14],⟨areaIndex (0,3,5),true,(93211/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 123, 117, 11, 134, 2, 21],⟨areaIndex (0,3,8),true,(98557/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(98557/1000000)⟩, ⟨areaIndex (0,3,5),true,(93211/1000000)⟩, ⟨areaIndex (4,5,8),true,(150227/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(63449/500000)⟩, ⟨areaIndex (0,4,8),true,(14431/100000)⟩, ⟨areaIndex (2,4,9),true,(119313/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(1257/12500)⟩, ⟨areaIndex (0,2,7),true,(109499/1000000)⟩, ⟨areaIndex (0,2,3),false,(39997/50000)⟩,
   ⟨areaIndex (3,4,5),true,(335891/1000000)⟩, ⟨areaIndex (0,3,4),true,(167367/500000)⟩, ⟨areaIndex (2,4,5),true,(722359/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[10, 122, 121, 144, 140, 11, 23],⟨areaIndex (0,4,7),true,(185891/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 119, 117, 129, 125, 30, 110],⟨areaIndex (2,7,8),true,(8589/62500)⟩⟩,
   .regular ⟨.polynomial 12,[13, 142, 141, 26, 146, 123, 115],⟨areaIndex (3,5,7),true,(124701/1000000)⟩⟩, .regular ⟨.polynomial 29,[116, 7, 127],⟨areaIndex (0,2,8),false,(644557/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 2, 120],⟨areaIndex (2,4,7),true,(10107/31250)⟩⟩, .regular ⟨.polynomial 16,[127, 3, 25],⟨areaIndex (2,5,8),true,(352933/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 124, 8],⟨areaIndex (3,4,5),true,(336227/1000000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 24] ⟨areaIndex (2,3,7),true,(2279/12500)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(663773/1000000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(436551/500000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(277641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 151, 18, 146, 5, 129],⟨areaIndex (5,7,8),true,(123219/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123219/1000000)⟩, ⟨areaIndex (2,3,4),false,(277641/1000000)⟩, ⟨areaIndex (2,4,5),false,(436551/500000)⟩,
   ⟨areaIndex (2,3,5),false,(663773/1000000)⟩, ⟨areaIndex (2,3,7),true,(2279/12500)⟩, ⟨areaIndex (3,4,5),true,(336227/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(352933/1000000)⟩, ⟨areaIndex (2,4,7),true,(10107/31250)⟩, ⟨areaIndex (0,2,8),false,(644557/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(124701/1000000)⟩, ⟨areaIndex (2,7,8),true,(8589/62500)⟩, ⟨areaIndex (0,4,7),true,(185891/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 25, 19, 151, 23, 14],⟨areaIndex (4,5,7),true,(103737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 135, 5, 16, 3],⟨areaIndex (2,4,7),false,(568967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 136, 6, 3, 123],⟨areaIndex (3,4,7),false,(444661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 137, 10, 5],⟨areaIndex (4,5,7),false,(228339/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 132, 14, 140, 28, 15],⟨areaIndex (0,4,8),true,(9123/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 133, 15, 141, 28, 4],⟨areaIndex (4,5,8),true,(30397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[127, 0, 136, 138, 158, 17, 154],⟨areaIndex (0,7,8),true,(107791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 135, 136, 139, 20, 158, 155],⟨areaIndex (0,5,8),true,(23261/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 136],⟨areaIndex (0,2,4),true,(707641/1000000)⟩⟩, .regular ⟨.polynomial 22,[137, 9],⟨areaIndex (2,4,5),true,(723069/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 142],⟨areaIndex (0,3,4),true,(13501/40000)⟩⟩, .regular ⟨.polynomial 2,[143, 141, 5],⟨areaIndex (3,4,5),true,(67597/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(67597/200000)⟩, ⟨areaIndex (0,3,4),true,(13501/40000)⟩, ⟨areaIndex (2,4,5),true,(723069/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(707641/1000000)⟩, ⟨areaIndex (0,5,8),true,(23261/250000)⟩, ⟨areaIndex (0,7,8),true,(107791/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(30397/200000)⟩, ⟨areaIndex (0,4,8),true,(9123/62500)⟩, ⟨areaIndex (4,5,7),false,(228339/500000)⟩,
   ⟨areaIndex (3,4,7),false,(444661/1000000)⟩, ⟨areaIndex (2,4,7),false,(568967/1000000)⟩, ⟨areaIndex (4,5,7),true,(103737/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[137, 15, 168, 27, 2],⟨areaIndex (0,2,3),false,(198307/250000)⟩⟩, .regular ⟨.polynomial 4,[4, 147, 169, 20, 15],⟨areaIndex (0,2,7),true,(4393/40000)⟩⟩,
   .regular ⟨.polynomial 25,[158, 31, 156, 4, 138],⟨areaIndex (2,5,9),true,(1577/15625)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 154, 5, 18],⟨areaIndex (2,4,9),true,(60301/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 144, 27, 152, 14],⟨areaIndex (0,4,8),true,(146051/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 148, 1, 5, 137],⟨areaIndex (2,3,4),true,(31947/250000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 146, 154, 17, 16],⟨areaIndex (4,5,8),true,(152101/1000000)⟩⟩, .regular ⟨.polynomial 31,[170, 28, 167, 7, 15],⟨areaIndex (0,3,5),true,(94223/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 156, 150, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99029/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 155, 154, 177, 173, 11, 24],⟨areaIndex (0,4,7),true,(23461/125000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 152, 150, 162, 158, 31, 143],⟨areaIndex (2,7,8),true,(68793/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 175, 174, 27, 179, 156, 148],⟨areaIndex (3,5,7),true,(124903/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(124903/1000000)⟩, ⟨areaIndex (2,7,8),true,(68793/500000)⟩, ⟨areaIndex (0,4,7),true,(23461/125000)⟩,
   ⟨areaIndex (0,3,8),true,(99029/1000000)⟩, ⟨areaIndex (0,3,5),true,(94223/1000000)⟩, ⟨areaIndex (4,5,8),true,(152101/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(31947/250000)⟩, ⟨areaIndex (0,4,8),true,(146051/1000000)⟩, ⟨areaIndex (2,4,9),true,(60301/500000)⟩,
   ⟨areaIndex (2,5,9),true,(1577/15625)⟩, ⟨areaIndex (0,2,7),true,(4393/40000)⟩, ⟨areaIndex (0,2,3),false,(198307/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 29,[149, 7, 160],⟨areaIndex (0,2,8),false,(10044/15625)⟩⟩, .regular ⟨.polynomial 15,[161, 2, 153],⟨areaIndex (2,4,7),true,(161793/500000)⟩⟩,
   .regular ⟨.polynomial 16,[160, 3, 26],⟨areaIndex (2,5,8),true,(70761/200000)⟩⟩, .regular ⟨.polynomial 17,[159, 157, 8],⟨areaIndex (3,4,5),true,(338101/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(91467/500000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(661899/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(218053/250000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(276931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 184, 18, 24, 5, 162],⟨areaIndex (5,7,8),true,(123587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 184, 23, 14],⟨areaIndex (4,5,7),true,(167/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 168, 5, 16, 3],⟨areaIndex (2,4,7),false,(283559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 169, 6, 3, 156],⟨areaIndex (3,4,7),false,(444039/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(444039/1000000)⟩, ⟨areaIndex (2,4,7),false,(283559/500000)⟩, ⟨areaIndex (4,5,7),true,(167/800)⟩,
   ⟨areaIndex (5,7,8),true,(123587/1000000)⟩, ⟨areaIndex (2,3,4),false,(276931/1000000)⟩, ⟨areaIndex (2,4,5),false,(218053/250000)⟩,
   ⟨areaIndex (2,3,5),false,(661899/1000000)⟩, ⟨areaIndex (2,3,7),true,(91467/500000)⟩, ⟨areaIndex (3,4,5),true,(338101/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70761/200000)⟩, ⟨areaIndex (2,4,7),true,(161793/500000)⟩, ⟨areaIndex (0,2,8),false,(10044/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 170, 10, 5],⟨areaIndex (4,5,7),false,(227813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 165, 14, 173, 28, 15],⟨areaIndex (0,4,8),true,(73411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 166, 15, 174, 28, 4],⟨areaIndex (4,5,8),true,(76403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[160, 0, 169, 171, 191, 17, 187],⟨areaIndex (0,7,8),true,(108077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 168, 169, 172, 20, 191, 188],⟨areaIndex (0,5,8),true,(11657/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 169],⟨areaIndex (0,2,4),true,(707927/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[170, 9],⟨areaIndex (2,4,5),true,(723437/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 5, 175],⟨areaIndex (0,3,4),true,(338851/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[176, 174, 5],⟨areaIndex (3,4,5),true,(169403/500000)⟩⟩, .regular ⟨.polynomial 24,[170, 15, 201, 27, 2],⟨areaIndex (0,2,3),false,(31617/40000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 180, 202, 20, 15],⟨areaIndex (0,2,7),true,(21997/200000)⟩⟩, .regular ⟨.polynomial 25,[191, 31, 189, 4, 171],⟨areaIndex (2,5,9),true,(101127/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(101127/1000000)⟩, ⟨areaIndex (0,2,7),true,(21997/200000)⟩, ⟨areaIndex (0,2,3),false,(31617/40000)⟩,
   ⟨areaIndex (3,4,5),true,(169403/500000)⟩, ⟨areaIndex (0,3,4),true,(338851/1000000)⟩, ⟨areaIndex (2,4,5),true,(723437/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(707927/1000000)⟩, ⟨areaIndex (0,5,8),true,(11657/125000)⟩, ⟨areaIndex (0,7,8),true,(108077/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(76403/500000)⟩, ⟨areaIndex (0,4,8),true,(73411/500000)⟩, ⟨areaIndex (4,5,7),false,(227813/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 26,[30, 0, 187, 5, 18],⟨areaIndex (2,4,9),true,(12117/100000)⟩⟩, .regular ⟨.polynomial 27,[7, 177, 27, 185, 14],⟨areaIndex (0,4,8),true,(146869/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 181, 1, 5, 170],⟨areaIndex (2,3,4),true,(128173/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 179, 187, 17, 16],⟨areaIndex (4,5,8),true,(76433/500000)⟩⟩,
   .regular ⟨.polynomial 31,[203, 28, 200, 7, 15],⟨areaIndex (0,3,5),true,(94649/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 189, 183, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99279/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 188, 187, 210, 206, 11, 24],⟨areaIndex (0,4,7),true,(188457/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 185, 183, 195, 191, 31, 176],⟨areaIndex (2,7,8),true,(34411/250000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 208, 207, 27, 212, 189, 181],⟨areaIndex (3,5,7),true,(62503/500000)⟩⟩, .regular ⟨.polynomial 29,[182, 7, 193],⟨areaIndex (0,2,8),false,(320999/500000)⟩⟩,
   .regular ⟨.polynomial 15,[194, 2, 186],⟨areaIndex (2,4,7),true,(80911/250000)⟩⟩, .regular ⟨.polynomial 16,[193, 3, 26],⟨areaIndex (2,5,8),true,(354231/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(354231/1000000)⟩, ⟨areaIndex (2,4,7),true,(80911/250000)⟩, ⟨areaIndex (0,2,8),false,(320999/500000)⟩,
   ⟨areaIndex (3,5,7),true,(62503/500000)⟩, ⟨areaIndex (2,7,8),true,(34411/250000)⟩, ⟨areaIndex (0,4,7),true,(188457/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(99279/1000000)⟩, ⟨areaIndex (0,3,5),true,(94649/1000000)⟩, ⟨areaIndex (4,5,8),true,(76433/500000)⟩,
   ⟨areaIndex (2,3,4),true,(128173/1000000)⟩, ⟨areaIndex (0,4,8),true,(146869/1000000)⟩, ⟨areaIndex (2,4,9),true,(12117/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[192, 190, 8],⟨areaIndex (3,4,5),true,(169433/500000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(45791/250000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(330567/500000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(871827/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(276563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 217, 18, 24, 5, 195],⟨areaIndex (5,7,8),true,(24759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 217, 23, 14],⟨areaIndex (4,5,7),true,(104693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 201, 5, 16, 3],⟨areaIndex (2,4,7),false,(566317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 202, 6, 3, 189],⟨areaIndex (3,4,7),false,(443759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 203, 10, 5],⟨areaIndex (4,5,7),false,(455183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 198, 14, 206, 28, 15],⟨areaIndex (0,4,8),true,(147203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 199, 15, 207, 28, 4],⟨areaIndex (4,5,8),true,(153187/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(153187/1000000)⟩, ⟨areaIndex (0,4,8),true,(147203/1000000)⟩, ⟨areaIndex (4,5,7),false,(455183/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(443759/1000000)⟩, ⟨areaIndex (2,4,7),false,(566317/1000000)⟩, ⟨areaIndex (4,5,7),true,(104693/500000)⟩,
   ⟨areaIndex (5,7,8),true,(24759/200000)⟩, ⟨areaIndex (2,3,4),false,(276563/1000000)⟩, ⟨areaIndex (2,4,5),false,(871827/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(330567/500000)⟩, ⟨areaIndex (2,3,7),true,(45791/250000)⟩, ⟨areaIndex (3,4,5),true,(169433/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[193, 0, 202, 204, 224, 17, 220],⟨areaIndex (0,7,8),true,(108199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 201, 202, 205, 20, 224, 221],⟨areaIndex (0,5,8),true,(18669/200000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 202],⟨areaIndex (0,2,4),true,(708049/1000000)⟩⟩, .regular ⟨.polynomial 22,[203, 9],⟨areaIndex (2,4,5),true,(144729/200000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 208],⟨areaIndex (0,3,4),true,(169741/500000)⟩⟩, .regular ⟨.polynomial 2,[209, 207, 5],⟨areaIndex (3,4,5),true,(339187/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[203, 15, 234, 27, 2],⟨areaIndex (0,2,3),false,(24663/31250)⟩⟩, .regular ⟨.polynomial 4,[4, 213, 235, 20, 15],⟨areaIndex (0,2,7),true,(110053/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[224, 31, 222, 4, 204],⟨areaIndex (2,5,9),true,(5061/50000)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 220, 5, 18],⟨areaIndex (2,4,9),true,(15177/125000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 210, 27, 218, 14],⟨areaIndex (0,4,8),true,(147223/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 214, 1, 5, 203],⟨areaIndex (2,3,4),true,(128349/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(128349/1000000)⟩, ⟨areaIndex (0,4,8),true,(147223/1000000)⟩, ⟨areaIndex (2,4,9),true,(15177/125000)⟩,
   ⟨areaIndex (2,5,9),true,(5061/50000)⟩, ⟨areaIndex (0,2,7),true,(110053/1000000)⟩, ⟨areaIndex (0,2,3),false,(24663/31250)⟩,
   ⟨areaIndex (3,4,5),true,(339187/1000000)⟩, ⟨areaIndex (0,3,4),true,(169741/500000)⟩, ⟨areaIndex (2,4,5),true,(144729/200000)⟩,
   ⟨areaIndex (0,2,4),true,(708049/1000000)⟩, ⟨areaIndex (0,5,8),true,(18669/200000)⟩, ⟨areaIndex (0,7,8),true,(108199/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 7,[8, 212, 220, 17, 16],⟨areaIndex (4,5,8),true,(153221/1000000)⟩⟩, .regular ⟨.polynomial 31,[236, 28, 233, 7, 15],⟨areaIndex (0,3,5),true,(2371/25000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 222, 216, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(24847/250000)⟩⟩, .regular ⟨.polynomial 10,[10, 221, 220, 243, 239, 11, 24],⟨areaIndex (0,4,7),true,(188793/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 218, 216, 228, 224, 31, 209],⟨areaIndex (2,7,8),true,(13767/100000)⟩⟩, .regular ⟨.polynomial 12,[13, 241, 240, 27, 245, 222, 214],⟨areaIndex (3,5,7),true,(125053/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[215, 7, 226],⟨areaIndex (0,2,8),false,(160411/250000)⟩⟩, .regular ⟨.polynomial 15,[227, 2, 219],⟨areaIndex (2,4,7),true,(32367/100000)⟩⟩,
   .regular ⟨.polynomial 16,[226, 3, 26],⟨areaIndex (2,5,8),true,(70893/200000)⟩⟩, .regular ⟨.polynomial 17,[225, 223, 8],⟨areaIndex (3,4,5),true,(339221/1000000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(183267/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(660779/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(660779/1000000)⟩, ⟨areaIndex (2,3,7),true,(183267/1000000)⟩, ⟨areaIndex (3,4,5),true,(339221/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(70893/200000)⟩, ⟨areaIndex (2,4,7),true,(32367/100000)⟩, ⟨areaIndex (0,2,8),false,(160411/250000)⟩,
   ⟨areaIndex (3,5,7),true,(125053/1000000)⟩, ⟨areaIndex (2,7,8),true,(13767/100000)⟩, ⟨areaIndex (0,4,7),true,(188793/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(24847/250000)⟩, ⟨areaIndex (0,3,5),true,(2371/25000)⟩, ⟨areaIndex (4,5,8),true,(153221/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(871651/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(55271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 250, 18, 24, 5, 228],⟨areaIndex (5,7,8),true,(12389/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 250, 23, 14],⟨areaIndex (4,5,7),true,(209673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 234, 5, 16, 3],⟨areaIndex (2,4,7),false,(141487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 235, 6, 3, 222],⟨areaIndex (3,4,7),false,(443623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 236, 10, 5],⟨areaIndex (4,5,7),false,(454981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 231, 14, 239, 28, 15],⟨areaIndex (0,4,8),true,(73687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 232, 15, 240, 28, 4],⟨areaIndex (4,5,8),true,(19171/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[226, 0, 235, 237, 257, 17, 253],⟨areaIndex (0,7,8),true,(108253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 234, 235, 238, 20, 257, 254],⟨areaIndex (0,5,8),true,(18677/200000)⟩⟩, .regular ⟨.polynomial 21,[1, 235],⟨areaIndex (0,2,4),true,(708103/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(708103/1000000)⟩, ⟨areaIndex (0,5,8),true,(18677/200000)⟩, ⟨areaIndex (0,7,8),true,(108253/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(19171/125000)⟩, ⟨areaIndex (0,4,8),true,(73687/500000)⟩, ⟨areaIndex (4,5,7),false,(454981/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(443623/1000000)⟩, ⟨areaIndex (2,4,7),false,(141487/250000)⟩, ⟨areaIndex (4,5,7),true,(209673/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(12389/100000)⟩, ⟨areaIndex (2,3,4),false,(55271/200000)⟩, ⟨areaIndex (2,4,5),false,(871651/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[236, 9],⟨areaIndex (2,4,5),true,(36187/50000)⟩⟩, .regular ⟨.polynomial 23,[22, 5, 241],⟨areaIndex (0,3,4),true,(169881/500000)⟩⟩,
   .regular ⟨.polynomial 2,[242, 240, 5],⟨areaIndex (3,4,5),true,(42421/125000)⟩⟩, .regular ⟨.polynomial 24,[236, 15, 267, 27, 2],⟨areaIndex (0,2,3),false,(394329/500000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 246, 268, 20, 15],⟨areaIndex (0,2,7),true,(27521/250000)⟩⟩, .regular ⟨.polynomial 25,[257, 31, 255, 4, 237],⟨areaIndex (2,5,9),true,(5063/50000)⟩⟩,
   .regular ⟨.polynomial 26,[30, 0, 253, 5, 18],⟨areaIndex (2,4,9),true,(121529/1000000)⟩⟩, .regular ⟨.polynomial 27,[7, 243, 27, 251, 14],⟨areaIndex (0,4,8),true,(147383/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 247, 1, 5, 236],⟨areaIndex (2,3,4),true,(128431/1000000)⟩⟩, .regular ⟨.polynomial 7,[8, 245, 253, 17, 16],⟨areaIndex (4,5,8),true,(19173/125000)⟩⟩,
   .regular ⟨.polynomial 31,[269, 28, 266, 7, 15],⟨areaIndex (0,3,5),true,(94929/1000000)⟩⟩, .regular ⟨.polynomial 9,[0, 255, 249, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(49719/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(49719/500000)⟩, ⟨areaIndex (0,3,5),true,(94929/1000000)⟩, ⟨areaIndex (4,5,8),true,(19173/125000)⟩,
   ⟨areaIndex (2,3,4),true,(128431/1000000)⟩, ⟨areaIndex (0,4,8),true,(147383/1000000)⟩, ⟨areaIndex (2,4,9),true,(121529/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(5063/50000)⟩, ⟨areaIndex (0,2,7),true,(27521/250000)⟩, ⟨areaIndex (0,2,3),false,(394329/500000)⟩,
   ⟨areaIndex (3,4,5),true,(42421/125000)⟩, ⟨areaIndex (0,3,4),true,(169881/500000)⟩, ⟨areaIndex (2,4,5),true,(36187/50000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 10,[10, 254, 253, 276, 272, 11, 24],⟨areaIndex (0,4,7),true,(188947/1000000)⟩⟩, .regular ⟨.polynomial 11,[29, 251, 249, 261, 257, 31, 242],⟨areaIndex (2,7,8),true,(137681/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[13, 274, 273, 27, 278, 255, 247],⟨areaIndex (3,5,7),true,(62537/500000)⟩⟩, .regular ⟨.polynomial 29,[248, 7, 259],⟨areaIndex (0,2,8),false,(160371/250000)⟩⟩,
   .regular ⟨.polynomial 15,[260, 2, 252],⟨areaIndex (2,4,7),true,(323681/1000000)⟩⟩, .regular ⟨.polynomial 16,[259, 3, 26],⟨areaIndex (2,5,8),true,(354571/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[258, 256, 8],⟨areaIndex (3,4,5),true,(42423/125000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(183317/1000000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(82577/125000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(871569/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(13813/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 283, 18, 24, 5, 261],⟨areaIndex (5,7,8),true,(61967/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(61967/500000)⟩, ⟨areaIndex (2,3,4),false,(13813/50000)⟩, ⟨areaIndex (2,4,5),false,(871569/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(82577/125000)⟩, ⟨areaIndex (2,3,7),true,(183317/1000000)⟩, ⟨areaIndex (3,4,5),true,(42423/125000)⟩,
   ⟨areaIndex (2,5,8),true,(354571/1000000)⟩, ⟨areaIndex (2,4,7),true,(323681/1000000)⟩, ⟨areaIndex (0,2,8),false,(160371/250000)⟩,
   ⟨areaIndex (3,5,7),true,(62537/500000)⟩, ⟨areaIndex (2,7,8),true,(137681/1000000)⟩, ⟨areaIndex (0,4,7),true,(188947/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 283, 23, 14],⟨areaIndex (4,5,7),true,(104901/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 267, 5, 16, 3],⟨areaIndex (2,4,7),false,(282889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 268, 6, 3, 255],⟨areaIndex (3,4,7),false,(11089/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[5, 2, 269, 10, 5],⟨areaIndex (4,5,7),false,(56861/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[2, 264, 14, 272, 28, 15],⟨areaIndex (0,4,8),true,(36863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[3, 265, 15, 273, 28, 4],⟨areaIndex (4,5,8),true,(153451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[259, 0, 268, 270, 290, 17, 286],⟨areaIndex (0,7,8),true,(108277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 267, 268, 271, 20, 290, 287],⟨areaIndex (0,5,8),true,(23351/250000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 268],⟨areaIndex (0,2,4),true,(708127/1000000)⟩⟩, .regular ⟨.polynomial 22,[269, 9],⟨areaIndex (2,4,5),true,(90473/125000)⟩⟩,
   .regular ⟨.polynomial 23,[22, 5, 274],⟨areaIndex (0,3,4),true,(33989/100000)⟩⟩, .regular ⟨.polynomial 2,[275, 273, 5],⟨areaIndex (3,4,5),true,(339451/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(339451/1000000)⟩, ⟨areaIndex (0,3,4),true,(33989/100000)⟩, ⟨areaIndex (2,4,5),true,(90473/125000)⟩,
   ⟨areaIndex (0,2,4),true,(708127/1000000)⟩, ⟨areaIndex (0,5,8),true,(23351/250000)⟩, ⟨areaIndex (0,7,8),true,(108277/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(153451/1000000)⟩, ⟨areaIndex (0,4,8),true,(36863/250000)⟩, ⟨areaIndex (4,5,7),false,(56861/125000)⟩,
   ⟨areaIndex (3,4,7),false,(11089/25000)⟩, ⟨areaIndex (2,4,7),false,(282889/500000)⟩, ⟨areaIndex (4,5,7),true,(104901/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[269, 15, 300, 27, 2],⟨areaIndex (0,2,3),false,(788401/1000000)⟩⟩, .regular ⟨.polynomial 4,[4, 279, 301, 20, 15],⟨areaIndex (0,2,7),true,(55049/500000)⟩⟩,
   .regular ⟨.polynomial 25,[290, 31, 288, 4, 270],⟨areaIndex (2,5,9),true,(101279/1000000)⟩⟩, .regular ⟨.polynomial 26,[30, 0, 286, 5, 18],⟨areaIndex (2,4,9),true,(60791/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 276, 27, 284, 14],⟨areaIndex (0,4,8),true,(2304/15625)⟩⟩, .regular ⟨.polynomial 28,[7, 280, 1, 5, 269],⟨areaIndex (2,3,4),true,(128469/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[8, 278, 286, 17, 16],⟨areaIndex (4,5,8),true,(76729/500000)⟩⟩, .regular ⟨.polynomial 31,[302, 28, 299, 7, 15],⟨areaIndex (0,3,5),true,(9497/100000)⟩⟩,
   .regular ⟨.polynomial 9,[0, 288, 282, 11, 12, 2, 22],⟨areaIndex (0,3,8),true,(99461/1000000)⟩⟩, .regular ⟨.polynomial 10,[10, 287, 286, 309, 305, 11, 24],⟨areaIndex (0,4,7),true,(94509/500000)⟩⟩,
   .regular ⟨.polynomial 11,[29, 284, 282, 294, 290, 31, 275],⟨areaIndex (2,7,8),true,(68843/500000)⟩⟩, .regular ⟨.polynomial 12,[13, 307, 306, 27, 311, 288, 280],⟨areaIndex (3,5,7),true,(125083/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(125083/1000000)⟩, ⟨areaIndex (2,7,8),true,(68843/500000)⟩, ⟨areaIndex (0,4,7),true,(94509/500000)⟩,
   ⟨areaIndex (0,3,8),true,(99461/1000000)⟩, ⟨areaIndex (0,3,5),true,(9497/100000)⟩, ⟨areaIndex (4,5,8),true,(76729/500000)⟩,
   ⟨areaIndex (2,3,4),true,(128469/1000000)⟩, ⟨areaIndex (0,4,8),true,(2304/15625)⟩, ⟨areaIndex (2,4,9),true,(60791/500000)⟩,
   ⟨areaIndex (2,5,9),true,(101279/1000000)⟩, ⟨areaIndex (0,2,7),true,(55049/500000)⟩, ⟨areaIndex (0,2,3),false,(788401/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 29,[281, 7, 292],⟨areaIndex (0,2,8),false,(641411/1000000)⟩⟩, .regular ⟨.polynomial 15,[293, 2, 285],⟨areaIndex (2,4,7),true,(161843/500000)⟩⟩,
   .regular ⟨.polynomial 16,[292, 3, 26],⟨areaIndex (2,5,8),true,(17731/50000)⟩⟩, .regular ⟨.polynomial 17,[291, 289, 8],⟨areaIndex (3,4,5),true,(169729/500000)⟩⟩,
   .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [2, 25] ⟨areaIndex (2,3,7),true,(183339/1000000)⟩, .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(330271/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(871531/1000000)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (2,3,4),false,(34527/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,5,8, true⟩,[19, 3, 316, 18, 24, 5, 294],⟨areaIndex (5,7,8),true,(61977/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[8, 10, 26, 19, 316, 23, 14],⟨areaIndex (4,5,7),true,(10493/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 300, 5, 16, 3],⟨areaIndex (2,4,7),false,(565701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 301, 6, 3, 288],⟨areaIndex (3,4,7),false,(110883/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(110883/250000)⟩, ⟨areaIndex (2,4,7),false,(565701/1000000)⟩, ⟨areaIndex (4,5,7),true,(10493/50000)⟩,
   ⟨areaIndex (5,7,8),true,(61977/500000)⟩, ⟨areaIndex (2,3,4),false,(34527/125000)⟩, ⟨areaIndex (2,4,5),false,(871531/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(330271/500000)⟩, ⟨areaIndex (2,3,7),true,(183339/1000000)⟩, ⟨areaIndex (3,4,5),true,(169729/500000)⟩,
   ⟨areaIndex (2,5,8),true,(17731/50000)⟩, ⟨areaIndex (2,4,7),true,(161843/500000)⟩, ⟨areaIndex (0,2,8),false,(641411/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 2, 302, 10, 27, 324],⟨areaIndex (0,2,7),true,(110103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[6, 3, 303, 11, 6],⟨areaIndex (4,5,7),false,(90969/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,0,4, true⟩,[3, 298, 15, 306, 29, 16],⟨areaIndex (0,4,8),true,(4609/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[4, 299, 16, 307, 29, 5],⟨areaIndex (4,5,8),true,(153489/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,7, false⟩,[293, 0, 302, 304, 324, 18, 320],⟨areaIndex (0,7,8),true,(108289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[5, 301, 302, 305, 21, 324, 321],⟨areaIndex (0,5,8),true,(93413/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 302],⟨areaIndex (0,2,4),true,(708139/1000000)⟩⟩, .regular ⟨.polynomial 22,[303, 10],⟨areaIndex (2,4,5),true,(180951/250000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 328, 15],⟨areaIndex (0,2,3),true,(193221/500000)⟩⟩, .regular ⟨.polynomial 23,[24, 6, 309],⟨areaIndex (0,3,4),true,(339949/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[312, 23, 13],⟨areaIndex (2,5,8),true,(4433/12500)⟩⟩, .regular ⟨.polynomial 2,[311, 309, 7],⟨areaIndex (3,4,5),true,(339489/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(339489/1000000)⟩, ⟨areaIndex (2,5,8),true,(4433/12500)⟩, ⟨areaIndex (0,3,4),true,(339949/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(193221/500000)⟩, ⟨areaIndex (2,4,5),true,(180951/250000)⟩, ⟨areaIndex (0,2,4),true,(708139/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(93413/1000000)⟩, ⟨areaIndex (0,7,8),true,(108289/1000000)⟩, ⟨areaIndex (4,5,8),true,(153489/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(4609/31250)⟩, ⟨areaIndex (4,5,7),false,(90969/200000)⟩, ⟨areaIndex (0,2,7),true,(110103/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 4,[5, 314, 336, 22, 17],⟨areaIndex (0,2,7),true,(13763/125000)⟩⟩, .regular ⟨.polynomial 34,[326, 5, 325, 31, 19],⟨areaIndex (1,2,4),true,(59997/500000)⟩⟩,
   .regular ⟨.polynomial 25,[326, 34, 324, 6, 306],⟨areaIndex (2,5,9),true,(12661/125000)⟩⟩, .regular ⟨.polynomial 26,[33, 0, 322, 7, 21],⟨areaIndex (2,4,9),true,(60803/500000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 315, 6, 323, 20],⟨areaIndex (0,3,9),true,(24457/100000)⟩⟩, .regular ⟨.polynomial 27,[10, 313, 31, 321, 18],⟨areaIndex (0,4,8),true,(14749/100000)⟩⟩,
   .regular ⟨.polynomial 28,[10, 317, 2, 6, 306],⟨areaIndex (2,3,4),true,(64243/500000)⟩⟩, .regular ⟨.polynomial 7,[11, 315, 323, 21, 20],⟨areaIndex (4,5,8),true,(38373/250000)⟩⟩,
   .regular ⟨.polynomial 31,[339, 32, 336, 8, 18],⟨areaIndex (0,3,5),true,(23747/250000)⟩⟩, .regular ⟨.polynomial 9,[0, 325, 319, 14, 15, 2, 26],⟨areaIndex (0,3,8),true,(6217/62500)⟩⟩,
   .regular ⟨.polynomial 10,[12, 324, 323, 346, 342, 14, 28],⟨areaIndex (0,4,7),true,(3781/20000)⟩⟩, .regular ⟨.polynomial 11,[33, 321, 319, 331, 327, 35, 312],⟨areaIndex (2,7,8),true,(17211/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(17211/125000)⟩, ⟨areaIndex (0,4,7),true,(3781/20000)⟩, ⟨areaIndex (0,3,8),true,(6217/62500)⟩,
   ⟨areaIndex (0,3,5),true,(23747/250000)⟩, ⟨areaIndex (4,5,8),true,(38373/250000)⟩, ⟨areaIndex (2,3,4),true,(64243/500000)⟩,
   ⟨areaIndex (0,4,8),true,(14749/100000)⟩, ⟨areaIndex (0,3,9),true,(24457/100000)⟩, ⟨areaIndex (2,4,9),true,(60803/500000)⟩,
   ⟨areaIndex (2,5,9),true,(12661/125000)⟩, ⟨areaIndex (1,2,4),true,(59997/500000)⟩, ⟨areaIndex (0,2,7),true,(13763/125000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 12,[16, 344, 343, 31, 348, 325, 317],⟨areaIndex (3,5,7),true,(3909/31250)⟩⟩, .regular ⟨.polynomial 36,[324, 14, 9, 323, 332, 5, 29],⟨areaIndex (5,8,9),true,(53007/250000)⟩⟩,
   .regular ⟨.polynomial 29,[319, 8, 330],⟨areaIndex (0,2,8),false,(641377/1000000)⟩⟩, .regular ⟨.polynomial 15,[331, 3, 323],⟨areaIndex (2,4,7),true,(40461/125000)⟩⟩,
   .regular ⟨.polynomial 17,[328, 326, 8],⟨areaIndex (3,4,5),true,(84873/250000)⟩⟩, .support 30 ⟨areaIndex (2,4,7), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [1, 29] ⟨areaIndex (2,3,7),true,(183349/1000000)⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (2,3,5),false,(165127/250000)⟩⟩, .regular ⟨.polynomial 20,[12],⟨areaIndex (2,4,5),false,(435757/500000)⟩⟩,
   .regular ⟨.polynomial 20,[24],⟨areaIndex (2,3,4),false,(69049/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[6, 9, 28, 20, 352, 25, 13],⟨areaIndex (4,5,7),true,(6559/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[3, 9, 336, 4, 3],⟨areaIndex (2,3,7),false,(22121/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[4, 10, 337, 5, 16, 3],⟨areaIndex (2,4,7),false,(113133/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(113133/200000)⟩, ⟨areaIndex (2,3,7),false,(22121/50000)⟩, ⟨areaIndex (4,5,7),true,(6559/31250)⟩,
   ⟨areaIndex (2,3,4),false,(69049/250000)⟩, ⟨areaIndex (2,4,5),false,(435757/500000)⟩, ⟨areaIndex (2,3,5),false,(165127/250000)⟩,
   ⟨areaIndex (2,3,7),true,(183349/1000000)⟩, ⟨areaIndex (3,4,5),true,(84873/250000)⟩, ⟨areaIndex (2,4,7),true,(40461/125000)⟩,
   ⟨areaIndex (0,2,8),false,(641377/1000000)⟩, ⟨areaIndex (5,8,9),true,(53007/250000)⟩, ⟨areaIndex (3,5,7),true,(3909/31250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,4, true⟩,[5, 11, 338, 6, 3, 325],⟨areaIndex (3,4,7),false,(443519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 3, 339, 9, 30, 361],⟨areaIndex (0,2,7),true,(110107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,7), 8,4,5, false⟩,[2, 334, 14, 342, 30, 4],⟨areaIndex (4,5,8),true,(76753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 335, 336, 339, 18, 358, 355],⟨areaIndex (0,5,8),true,(11677/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, true⟩,[3, 336, 337, 340, 7, 5],⟨areaIndex (2,3,8),false,(78699/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,2, false⟩,[329, 15, 336, 2, 27, 353, 351],⟨areaIndex (1,2,8),true,(99771/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(99771/1000000)⟩, ⟨areaIndex (2,3,8),false,(78699/250000)⟩, ⟨areaIndex (0,5,8),true,(11677/125000)⟩,
   ⟨areaIndex (4,5,8),true,(76753/500000)⟩, ⟨areaIndex (0,2,7),true,(110107/1000000)⟩, ⟨areaIndex (3,4,7),false,(443519/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(110107/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(6217/62500)⟩, ⟨areaIndex (0,3,9),true,(24457/100000)⟩,
   ⟨areaIndex (0,4,7),true,(3781/20000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(11677/125000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(99771/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),false,(69049/250000)⟩, ⟨areaIndex (2,3,8),false,(78699/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(40461/125000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(84873/250000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(6559/31250)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmpppmStage0
