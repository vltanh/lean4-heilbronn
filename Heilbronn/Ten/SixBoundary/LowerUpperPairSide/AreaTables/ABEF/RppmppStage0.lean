module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (0,3,5),false,(880189/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,8),false,(164204754911/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(179872185911/200000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(37775002747/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880189/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (164204754911/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37775002747/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,4,5,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨5,0,1,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 8 2 3 5 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 7 0 1 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 8 0 3 4 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,4,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,4,7,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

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

def terms19 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation20 : Relation := .fan (0,1,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,2,4) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,4,5) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨0,3,4,7,8⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨0,3,5,7,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,4,7⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨4,0,3,7,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 0 7 1 2 3 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 2 3 5 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 2 4 0 3 5 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,4,5)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .affine (0,1,3,5)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,2,3,4)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(0,5,7),(0,1,5)]), ((1023/1000),[(0,5,7)]), ((-1023/1000),[(1,5,7)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation36 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 30, 10],⟨areaIndex (0,5,8),false,(508189/1000000)⟩⟩, .regular ⟨.polynomial 1,[40, 11, 31, 23, 3],⟨areaIndex (1,3,8),true,(235947/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[38, 12, 32, 22, 4],⟨areaIndex (2,3,8),true,(6107/25000)⟩⟩, .regular ⟨.polynomial 3,[36, 13, 33, 15, 5],⟨areaIndex (3,4,8),true,(51403/500000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 24, 36, 30, 5],⟨areaIndex (0,2,5),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 5,[4, 6, 43, 15, 37],⟨areaIndex (1,5,8),false,(712603/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 16, 38, 20, 6],⟨areaIndex (0,5,8),true,(213123/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 18, 29, 22, 7],⟨areaIndex (1,5,7),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[28, 29, 19, 32, 23, 6, 2],⟨areaIndex (2,3,7),true,(9861/62500)⟩⟩, .regular ⟨.polynomial 9,[48, 24, 41, 34, 47, 0, 10],⟨areaIndex (0,2,7),true,(94193/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 20, 26, 42, 44, 22, 10],⟨areaIndex (0,4,8),true,(3769/31250)⟩⟩, .regular ⟨.polynomial 11,[23, 39, 40, 20, 43, 18, 14],⟨areaIndex (5,7,8),true,(96407/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(96407/1000000)⟩, ⟨areaIndex (0,4,8),true,(3769/31250)⟩, ⟨areaIndex (0,2,7),true,(94193/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(9861/62500)⟩, ⟨areaIndex (1,5,7),true,(93731/1000000)⟩, ⟨areaIndex (0,5,8),true,(213123/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(712603/1000000)⟩, ⟨areaIndex (0,2,5),true,(26073/200000)⟩, ⟨areaIndex (3,4,8),true,(51403/500000)⟩,
   ⟨areaIndex (2,3,8),true,(6107/25000)⟩, ⟨areaIndex (1,3,8),true,(235947/1000000)⟩, ⟨areaIndex (0,5,8),false,(508189/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[14, 5, 22],⟨areaIndex (0,3,8),false,(287033/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 29, 9],⟨areaIndex (2,3,4),true,(220043/500000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 27, 2],⟨areaIndex (2,5,8),true,(282407/1000000)⟩⟩, .regular ⟨.polynomial 15,[11, 24, 22],⟨areaIndex (3,4,7),true,(144403/500000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 25, 4],⟨areaIndex (3,5,7),true,(282407/1000000)⟩⟩, .regular ⟨.polynomial 17,[29],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 17,[38],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (2,4,5),false,(279957/500000)⟩⟩,
   .regular ⟨.polynomial 18,[38],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[25, 34, 49, 11, 50, 39, 29],⟨areaIndex (4,5,7),true,(28517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,5, false⟩,[24, 32, 15, 52, 60, 23],⟨areaIndex (1,5,8),false,(70233/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[25, 33, 16, 53, 18, 5],⟨areaIndex (2,5,8),false,(101979/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(101979/200000)⟩, ⟨areaIndex (1,5,8),false,(70233/125000)⟩, ⟨areaIndex (4,5,7),true,(28517/250000)⟩,
   ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(279957/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,7),true,(282407/1000000)⟩, ⟨areaIndex (3,4,7),true,(144403/500000)⟩,
   ⟨areaIndex (2,5,8),true,(282407/1000000)⟩, ⟨areaIndex (2,3,4),true,(220043/500000)⟩, ⟨areaIndex (0,3,8),false,(287033/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[11, 33, 52, 55, 57, 13],⟨areaIndex (0,4,7),true,(2062/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[2, 13, 46, 17, 52, 45, 22],⟨areaIndex (2,3,7),true,(108857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[5, 22, 42, 23, 32, 31],⟨areaIndex (0,2,8),false,(191299/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 23, 43, 24, 6],⟨areaIndex (2,3,8),false,(262597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[10, 11, 43, 2, 54, 50],⟨areaIndex (1,5,7),true,(25029/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[11, 12, 44, 3, 11],⟨areaIndex (2,3,7),false,(531593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[12, 40, 15, 27, 66, 32],⟨areaIndex (0,3,8),false,(492299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[13, 41, 16, 28, 26, 63],⟨areaIndex (0,5,8),true,(229453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 47, 49, 11, 13],⟨areaIndex (3,4,7),false,(266157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[9, 21, 46, 48, 73, 71, 70],⟨areaIndex (0,1,7),true,(31731/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 41, 43, 30, 67, 9],⟨areaIndex (0,4,8),true,(29347/200000)⟩⟩, .regular ⟨.polynomial 19,[63, 23],⟨areaIndex (0,3,5),true,(696257/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(696257/1000000)⟩, ⟨areaIndex (0,4,8),true,(29347/200000)⟩, ⟨areaIndex (0,1,7),true,(31731/250000)⟩,
   ⟨areaIndex (3,4,7),false,(266157/500000)⟩, ⟨areaIndex (0,5,8),true,(229453/1000000)⟩, ⟨areaIndex (0,3,8),false,(492299/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(531593/1000000)⟩, ⟨areaIndex (1,5,7),true,(25029/250000)⟩, ⟨areaIndex (2,3,8),false,(262597/500000)⟩,
   ⟨areaIndex (0,2,8),false,(191299/250000)⟩, ⟨areaIndex (2,3,7),true,(108857/500000)⟩, ⟨areaIndex (0,4,7),true,(2062/15625)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 20,[2, 64, 57],⟨areaIndex (0,1,8),true,(78231/250000)⟩⟩, .regular ⟨.polynomial 21,[27, 12, 54],⟨areaIndex (0,2,4),true,(319161/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[55, 53, 16],⟨areaIndex (2,4,5),true,(75017/250000)⟩⟩, .regular ⟨.polynomial 23,[72, 67, 70, 4, 8],⟨areaIndex (0,4,7),true,(79411/500000)⟩⟩,
   .regular ⟨.polynomial 24,[4, 68, 71, 8, 9],⟨areaIndex (0,5,7),true,(1399/8000)⟩⟩, .regular ⟨.polynomial 25,[68, 58, 66, 27, 11],⟨areaIndex (1,2,4),true,(93261/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 49, 2, 38, 9],⟨areaIndex (0,4,8),true,(151921/1000000)⟩⟩, .regular ⟨.polynomial 27,[70, 2, 63, 9, 69, 74, 44],⟨areaIndex (0,2,7),true,(57059/500000)⟩⟩,
   .regular ⟨.polynomial 28,[64, 72, 54, 0, 29, 75, 16],⟨areaIndex (0,5,7),true,(193107/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 61, 55, 7, 75, 6, 24],⟨areaIndex (0,5,8),true,(247091/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[58, 74, 75, 55, 10, 53, 49],⟨areaIndex (5,7,8),true,(48327/500000)⟩⟩, .regular ⟨.polynomial 30,[80, 49, 28],⟨areaIndex (0,4,5),false,(492189/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(492189/1000000)⟩, ⟨areaIndex (5,7,8),true,(48327/500000)⟩, ⟨areaIndex (0,5,8),true,(247091/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(193107/1000000)⟩, ⟨areaIndex (0,2,7),true,(57059/500000)⟩, ⟨areaIndex (0,4,8),true,(151921/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(93261/1000000)⟩, ⟨areaIndex (0,5,7),true,(1399/8000)⟩, ⟨areaIndex (0,4,7),true,(79411/500000)⟩,
   ⟨areaIndex (2,4,5),true,(75017/250000)⟩, ⟨areaIndex (0,2,4),true,(319161/1000000)⟩, ⟨areaIndex (0,1,8),true,(78231/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[24, 61, 1],⟨areaIndex (2,5,7),false,(320241/1000000)⟩⟩, .regular ⟨.polynomial 14,[64, 62, 2],⟨areaIndex (2,5,8),true,(141327/500000)⟩⟩,
   .regular ⟨.polynomial 16,[60, 59, 3],⟨areaIndex (3,5,7),true,(141327/500000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [6, 2] ⟨areaIndex (0,2,5),true,(8291/62500)⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (0,1,5),false,(492189/1000000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,3,4),false,(174983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[27, 67, 82, 10, 83, 15, 62],⟨areaIndex (4,5,7),true,(59083/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[58, 39, 15, 86, 95, 82, 13],⟨areaIndex (1,2,7),true,(23257/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[58, 66, 10, 86, 4, 38],⟨areaIndex (2,5,8),false,(509653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[26, 66, 85, 88, 90, 14],⟨areaIndex (0,4,7),true,(79901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[35, 11, 79, 29, 5, 57],⟨areaIndex (0,5,7),false,(421321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[36, 12, 80, 30, 86, 79, 56],⟨areaIndex (2,3,7),true,(219433/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(219433/1000000)⟩, ⟨areaIndex (0,5,7),false,(421321/1000000)⟩, ⟨areaIndex (0,4,7),true,(79901/500000)⟩,
   ⟨areaIndex (2,5,8),false,(509653/1000000)⟩, ⟨areaIndex (1,2,7),true,(23257/250000)⟩, ⟨areaIndex (4,5,7),true,(59083/500000)⟩,
   ⟨areaIndex (2,3,4),false,(174983/250000)⟩, ⟨areaIndex (0,1,5),false,(492189/1000000)⟩, ⟨areaIndex (0,2,5),true,(8291/62500)⟩,
   ⟨areaIndex (3,5,7),true,(141327/500000)⟩, ⟨areaIndex (2,5,8),true,(141327/500000)⟩, ⟨areaIndex (2,5,7),false,(320241/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 56, 76, 57, 66, 65],⟨areaIndex (0,2,8),false,(380579/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 57, 77, 58, 7],⟨areaIndex (2,3,8),false,(252063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[44, 11, 77, 2, 44],⟨areaIndex (2,3,7),false,(265673/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[45, 73, 13, 60, 99, 65],⟨areaIndex (0,3,8),false,(492059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[44, 9, 79, 81, 10, 45],⟨areaIndex (3,4,7),false,(103649/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[8, 18, 78, 80, 105, 103, 28],⟨areaIndex (0,1,7),true,(133131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 73, 75, 62, 99, 8],⟨areaIndex (0,4,8),true,(1953/12500)⟩⟩, .regular ⟨.polynomial 19,[95, 20],⟨areaIndex (0,3,5),true,(87063/125000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 96, 89],⟨areaIndex (0,1,8),true,(319131/1000000)⟩⟩, .regular ⟨.polynomial 21,[25, 11, 86],⟨areaIndex (0,2,4),true,(9173/25000)⟩⟩,
   .regular ⟨.polynomial 22,[87, 85, 15],⟨areaIndex (2,4,5),true,(152083/500000)⟩⟩, .regular ⟨.polynomial 23,[104, 99, 102, 4, 7],⟨areaIndex (0,4,7),true,(20087/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(20087/125000)⟩, ⟨areaIndex (2,4,5),true,(152083/500000)⟩, ⟨areaIndex (0,2,4),true,(9173/25000)⟩,
   ⟨areaIndex (0,1,8),true,(319131/1000000)⟩, ⟨areaIndex (0,3,5),true,(87063/125000)⟩, ⟨areaIndex (0,4,8),true,(1953/12500)⟩,
   ⟨areaIndex (0,1,7),true,(133131/1000000)⟩, ⟨areaIndex (3,4,7),false,(103649/200000)⟩, ⟨areaIndex (0,3,8),false,(492059/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(265673/500000)⟩, ⟨areaIndex (2,3,8),false,(252063/500000)⟩, ⟨areaIndex (0,2,8),false,(380579/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 25,[99, 89, 16, 58, 9],⟨areaIndex (1,2,4),true,(93327/1000000)⟩⟩, .regular ⟨.polynomial 26,[106, 80, 1, 69, 8],⟨areaIndex (0,4,8),true,(156417/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[101, 29, 94, 8, 100, 105, 75],⟨areaIndex (0,2,7),true,(120181/1000000)⟩⟩, .regular ⟨.polynomial 28,[95, 103, 85, 0, 25, 106, 13],⟨areaIndex (0,5,7),true,(202341/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 92, 86, 6, 106, 5, 22],⟨areaIndex (0,5,8),true,(13127/50000)⟩⟩, .regular ⟨.polynomial 11,[89, 105, 106, 86, 9, 84, 80],⟨areaIndex (5,7,8),true,(96681/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[25, 10, 79],⟨areaIndex (0,1,3),false,(785859/1000000)⟩⟩, .regular ⟨.polynomial 34,[84, 112, 25],⟨areaIndex (0,2,3),false,(887799/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[23, 93, 2],⟨areaIndex (2,5,7),false,(79993/250000)⟩⟩, .regular ⟨.polynomial 14,[96, 94, 3],⟨areaIndex (2,5,8),true,(282681/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[92, 91, 4],⟨areaIndex (3,5,7),true,(282681/1000000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [7, 2] ⟨areaIndex (0,2,5),true,(139053/1000000)⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(139053/1000000)⟩, ⟨areaIndex (3,5,7),true,(282681/1000000)⟩, ⟨areaIndex (2,5,8),true,(282681/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(79993/250000)⟩, ⟨areaIndex (0,2,3),false,(887799/1000000)⟩, ⟨areaIndex (0,1,3),false,(785859/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(96681/1000000)⟩, ⟨areaIndex (0,5,8),true,(13127/50000)⟩, ⟨areaIndex (0,5,7),true,(202341/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(120181/1000000)⟩, ⟨areaIndex (0,4,8),true,(156417/1000000)⟩, ⟨areaIndex (1,2,4),true,(93327/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.support 35 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [8, 31] ⟨areaIndex (1,5,7),true,(10499/100000)⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,3,4),false,(347917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[25, 99, 114, 11, 115, 15, 94],⟨areaIndex (4,5,7),true,(297/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[90, 71, 15, 118, 127, 114, 14],⟨areaIndex (1,2,7),true,(18607/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[90, 98, 11, 118, 9, 35],⟨areaIndex (0,1,8),false,(30487/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[91, 99, 12, 119, 5, 71],⟨areaIndex (2,5,8),false,(508977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[26, 99, 118, 121, 123, 16],⟨areaIndex (0,4,7),true,(16073/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[68, 13, 112, 6, 118, 111, 88],⟨areaIndex (2,3,7),true,(110373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 88, 108, 89, 12, 97],⟨areaIndex (0,2,8),false,(754549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 89, 109, 90, 7],⟨areaIndex (2,3,8),false,(125007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[76, 11, 109, 2, 76],⟨areaIndex (2,3,7),false,(531319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[77, 105, 13, 92, 131, 97],⟨areaIndex (0,3,8),false,(492033/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(492033/1000000)⟩, ⟨areaIndex (2,3,7),false,(531319/1000000)⟩, ⟨areaIndex (2,3,8),false,(125007/250000)⟩,
   ⟨areaIndex (0,2,8),false,(754549/1000000)⟩, ⟨areaIndex (2,3,7),true,(110373/500000)⟩, ⟨areaIndex (0,4,7),true,(16073/100000)⟩,
   ⟨areaIndex (2,5,8),false,(508977/1000000)⟩, ⟨areaIndex (0,1,8),false,(30487/50000)⟩, ⟨areaIndex (1,2,7),true,(18607/200000)⟩,
   ⟨areaIndex (4,5,7),true,(297/2500)⟩, ⟨areaIndex (2,3,4),false,(347917/500000)⟩, ⟨areaIndex (1,5,7),true,(10499/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[76, 9, 111, 113, 10, 77],⟨areaIndex (3,4,7),false,(128877/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[7, 19, 110, 112, 137, 135, 28],⟨areaIndex (0,1,7),true,(67159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 105, 107, 94, 131, 7],⟨areaIndex (0,4,8),true,(78627/500000)⟩⟩, .regular ⟨.polynomial 19,[127, 21],⟨areaIndex (0,3,5),true,(696531/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2, 128, 121],⟨areaIndex (0,1,8),true,(160159/500000)⟩⟩, .regular ⟨.polynomial 21,[26, 10, 118],⟨areaIndex (0,2,4),true,(373911/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[119, 117, 15],⟨areaIndex (2,4,5),true,(381/1250)⟩⟩, .regular ⟨.polynomial 23,[136, 131, 134, 4, 7],⟨areaIndex (0,4,7),true,(2514/15625)⟩⟩,
   .regular ⟨.polynomial 36,[144, 126, 142, 131, 25],⟨areaIndex (1,2,5),true,(18627/200000)⟩⟩, .regular ⟨.polynomial 25,[132, 122, 17, 91, 10],⟨areaIndex (1,2,4),true,(46669/500000)⟩⟩,
   .regular ⟨.polynomial 26,[139, 113, 2, 102, 9],⟨areaIndex (0,4,8),true,(157287/1000000)⟩⟩, .regular ⟨.polynomial 27,[134, 31, 127, 9, 2, 138, 108],⟨areaIndex (0,2,7),true,(121893/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(121893/1000000)⟩, ⟨areaIndex (0,4,8),true,(157287/1000000)⟩, ⟨areaIndex (1,2,4),true,(46669/500000)⟩,
   ⟨areaIndex (1,2,5),true,(18627/200000)⟩, ⟨areaIndex (0,4,7),true,(2514/15625)⟩, ⟨areaIndex (2,4,5),true,(381/1250)⟩,
   ⟨areaIndex (0,2,4),true,(373911/1000000)⟩, ⟨areaIndex (0,1,8),true,(160159/500000)⟩, ⟨areaIndex (0,3,5),true,(696531/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(78627/500000)⟩, ⟨areaIndex (0,1,7),true,(67159/500000)⟩, ⟨areaIndex (3,4,7),false,(128877/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 28,[128, 136, 118, 0, 26, 139, 14],⟨areaIndex (0,5,7),true,(204323/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 125, 119, 7, 139, 6, 23],⟨areaIndex (0,5,8),true,(265279/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[122, 138, 139, 119, 10, 117, 113],⟨areaIndex (5,7,8),true,(24171/250000)⟩⟩, .regular ⟨.polynomial 33,[58, 11, 112],⟨areaIndex (0,1,3),false,(98229/125000)⟩⟩,
   .regular ⟨.polynomial 34,[117, 145, 26],⟨areaIndex (0,2,3),false,(883701/1000000)⟩⟩, .regular ⟨.polynomial 14,[23, 126, 2],⟨areaIndex (2,5,7),false,(319293/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[129, 127, 3],⟨areaIndex (2,5,8),true,(70671/250000)⟩⟩, .regular ⟨.polynomial 16,[125, 124, 4],⟨areaIndex (3,5,7),true,(70671/250000)⟩⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [7, 2] ⟨areaIndex (0,2,5),true,(2811/20000)⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,3,4),false,(869/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[29, 139, 146, 20, 1, 13, 28],⟨areaIndex (2,5,7),false,(39759/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[26, 132, 147, 11, 148, 16, 127],⟨areaIndex (4,5,7),true,(1861/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(1861/15625)⟩, ⟨areaIndex (2,5,7),false,(39759/125000)⟩, ⟨areaIndex (2,3,4),false,(869/1250)⟩,
   ⟨areaIndex (0,2,5),true,(2811/20000)⟩, ⟨areaIndex (3,5,7),true,(70671/250000)⟩, ⟨areaIndex (2,5,8),true,(70671/250000)⟩,
   ⟨areaIndex (2,5,7),false,(319293/1000000)⟩, ⟨areaIndex (0,2,3),false,(883701/1000000)⟩, ⟨areaIndex (0,1,3),false,(98229/125000)⟩,
   ⟨areaIndex (5,7,8),true,(24171/250000)⟩, ⟨areaIndex (0,5,8),true,(265279/1000000)⟩, ⟨areaIndex (0,5,7),true,(204323/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[123, 104, 16, 151, 160, 147, 14],⟨areaIndex (1,2,7),true,(93037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[123, 131, 11, 151, 9, 68],⟨areaIndex (0,1,8),false,(152431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[124, 132, 12, 152, 5, 104],⟨areaIndex (2,5,8),false,(508819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[27, 132, 151, 154, 156, 16],⟨areaIndex (0,4,7),true,(160903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 120, 140, 121, 11, 129],⟨areaIndex (0,2,8),false,(94047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 121, 141, 122, 7],⟨areaIndex (2,3,8),false,(249697/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, true⟩,[108, 136, 11, 123, 162, 128],⟨areaIndex (0,3,8),false,(49203/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[107, 7, 142, 144, 9, 108],⟨areaIndex (3,4,7),false,(103017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[5, 17, 141, 143, 168, 166, 27],⟨areaIndex (0,1,7),true,(33637/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 136, 138, 125, 162, 5],⟨areaIndex (0,4,8),true,(78709/500000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 19],⟨areaIndex (0,3,5),true,(348267/500000)⟩⟩, .regular ⟨.polynomial 20,[2, 159, 152],⟨areaIndex (0,1,8),true,(80137/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(80137/250000)⟩, ⟨areaIndex (0,3,5),true,(348267/500000)⟩, ⟨areaIndex (0,4,8),true,(78709/500000)⟩,
   ⟨areaIndex (0,1,7),true,(33637/250000)⟩, ⟨areaIndex (3,4,7),false,(103017/200000)⟩, ⟨areaIndex (0,3,8),false,(49203/100000)⟩,
   ⟨areaIndex (2,3,8),false,(249697/500000)⟩, ⟨areaIndex (0,2,8),false,(94047/125000)⟩, ⟨areaIndex (0,4,7),true,(160903/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(508819/1000000)⟩, ⟨areaIndex (0,1,8),false,(152431/250000)⟩, ⟨areaIndex (1,2,7),true,(93037/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[24, 8, 149],⟨areaIndex (0,2,4),true,(93949/250000)⟩⟩, .regular ⟨.polynomial 22,[150, 148, 13],⟨areaIndex (2,4,5),true,(19069/62500)⟩⟩,
   .regular ⟨.polynomial 23,[167, 162, 165, 4, 7],⟨areaIndex (0,4,7),true,(5029/31250)⟩⟩, .regular ⟨.polynomial 36,[175, 157, 173, 162, 23],⟨areaIndex (1,2,5),true,(46569/500000)⟩⟩,
   .regular ⟨.polynomial 26,[169, 143, 1, 132, 8],⟨areaIndex (0,4,8),true,(157423/1000000)⟩⟩, .regular ⟨.polynomial 27,[164, 28, 157, 8, 1, 168, 138],⟨areaIndex (0,2,7),true,(122241/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[158, 166, 148, 0, 23, 169, 12],⟨areaIndex (0,5,7),true,(25581/125000)⟩⟩, .regular ⟨.polynomial 29,[8, 155, 149, 6, 169, 5, 21],⟨areaIndex (0,5,8),true,(53179/200000)⟩⟩,
   .regular ⟨.polynomial 33,[87, 9, 141],⟨areaIndex (0,1,3),false,(785829/1000000)⟩⟩, .regular ⟨.polynomial 34,[146, 174, 23],⟨areaIndex (0,2,3),false,(883067/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 23] ⟨areaIndex (0,2,5),true,(70509/500000)⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (2,3,4),false,(43431/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(43431/62500)⟩, ⟨areaIndex (0,2,5),true,(70509/500000)⟩, ⟨areaIndex (0,2,3),false,(883067/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(785829/1000000)⟩, ⟨areaIndex (0,5,8),true,(53179/200000)⟩, ⟨areaIndex (0,5,7),true,(25581/125000)⟩,
   ⟨areaIndex (0,2,7),true,(122241/1000000)⟩, ⟨areaIndex (0,4,8),true,(157423/1000000)⟩, ⟨areaIndex (1,2,5),true,(46569/500000)⟩,
   ⟨areaIndex (0,4,7),true,(5029/31250)⟩, ⟨areaIndex (2,4,5),true,(19069/62500)⟩, ⟨areaIndex (0,2,4),true,(93949/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[22, 165, 172, 15, 1, 8, 21],⟨areaIndex (2,5,7),false,(158943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[20, 158, 173, 7, 174, 11, 153],⟨areaIndex (4,5,7),true,(119217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,0,1, true⟩,[148, 156, 6, 176, 5, 93],⟨areaIndex (0,1,8),false,(304861/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[149, 157, 7, 177, 4, 129],⟨areaIndex (2,5,8),false,(508769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,0,4, true⟩,[21, 157, 176, 179, 181, 11],⟨areaIndex (0,4,7),true,(160929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[5, 145, 165, 146, 7, 154],⟨areaIndex (0,2,8),false,(752001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[6, 146, 166, 147, 6],⟨areaIndex (2,3,8),false,(49909/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[131, 5, 166, 168, 7, 132],⟨areaIndex (3,4,7),false,(257441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[4, 41, 165, 167, 192, 190, 20],⟨areaIndex (0,1,7),true,(67297/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 160, 162, 149, 186, 4],⟨areaIndex (0,4,8),true,(31497/200000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 182, 175],⟨areaIndex (0,1,8),true,(160297/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 6, 172],⟨areaIndex (0,2,4),true,(37617/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(37617/100000)⟩, ⟨areaIndex (0,1,8),true,(160297/500000)⟩, ⟨areaIndex (0,4,8),true,(31497/200000)⟩,
   ⟨areaIndex (0,1,7),true,(67297/500000)⟩, ⟨areaIndex (3,4,7),false,(257441/500000)⟩, ⟨areaIndex (2,3,8),false,(49909/100000)⟩,
   ⟨areaIndex (0,2,8),false,(752001/1000000)⟩, ⟨areaIndex (0,4,7),true,(160929/1000000)⟩, ⟨areaIndex (2,5,8),false,(508769/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(304861/500000)⟩, ⟨areaIndex (4,5,7),true,(119217/1000000)⟩, ⟨areaIndex (2,5,7),false,(158943/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[173, 171, 10],⟨areaIndex (2,4,5),true,(305217/1000000)⟩⟩, .regular ⟨.polynomial 23,[190, 185, 188, 3, 30],⟨areaIndex (0,4,7),true,(160941/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[185, 19, 178, 5, 22, 189, 159],⟨areaIndex (0,2,7),true,(1911/15625)⟩⟩, .regular ⟨.polynomial 28,[179, 187, 169, 0, 44, 190, 8],⟨areaIndex (0,5,7),true,(12799/62500)⟩⟩,
   .regular ⟨.polynomial 29,[29, 176, 170, 4, 190, 3, 16],⟨areaIndex (0,5,8),true,(266107/1000000)⟩⟩, .regular ⟨.polynomial 34,[166, 194, 17],⟨areaIndex (0,2,3),false,(882763/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[3, 4, 179],⟨areaIndex (0,2,4),true,(75249/200000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 18] ⟨areaIndex (0,2,5),true,(141149/1000000)⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(694783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[18, 186, 193, 12, 1, 29, 17],⟨areaIndex (2,5,7),false,(31783/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[16, 179, 194, 7, 195, 9, 174],⟨areaIndex (4,5,7),true,(29811/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[169, 177, 6, 197, 3, 149],⟨areaIndex (2,5,8),false,(127189/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(127189/250000)⟩, ⟨areaIndex (4,5,7),true,(29811/250000)⟩, ⟨areaIndex (2,5,7),false,(31783/100000)⟩,
   ⟨areaIndex (2,3,4),false,(694783/1000000)⟩, ⟨areaIndex (0,2,5),true,(141149/1000000)⟩, ⟨areaIndex (0,2,4),true,(75249/200000)⟩,
   ⟨areaIndex (0,2,3),false,(882763/1000000)⟩, ⟨areaIndex (0,5,8),true,(266107/1000000)⟩, ⟨areaIndex (0,5,7),true,(12799/62500)⟩,
   ⟨areaIndex (0,2,7),true,(1911/15625)⟩, ⟨areaIndex (0,4,7),true,(160941/1000000)⟩, ⟨areaIndex (2,4,5),true,(305217/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[3, 164, 184, 165, 6, 173],⟨areaIndex (0,2,8),false,(751827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 165, 185, 166, 4],⟨areaIndex (2,3,8),false,(498977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[150, 3, 185, 187, 5, 151],⟨areaIndex (3,4,7),false,(514807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 60, 184, 186, 211, 209, 16],⟨areaIndex (0,1,7),true,(134603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 179, 181, 168, 205, 14],⟨areaIndex (0,4,8),true,(15751/100000)⟩⟩, .regular ⟨.polynomial 20,[1, 201, 194],⟨areaIndex (0,1,8),true,(320603/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[191, 189, 7],⟨areaIndex (2,4,5),true,(76311/250000)⟩⟩, .regular ⟨.polynomial 23,[208, 203, 206, 2, 48],⟨areaIndex (0,4,7),true,(80473/500000)⟩⟩,
   .regular ⟨.polynomial 27,[203, 16, 196, 4, 40, 207, 177],⟨areaIndex (0,2,7),true,(122323/1000000)⟩⟩, .regular ⟨.polynomial 28,[197, 205, 187, 0, 62, 208, 7],⟨areaIndex (0,5,7),true,(102417/500000)⟩⟩,
   .regular ⟨.polynomial 29,[47, 194, 188, 15, 208, 3, 13],⟨areaIndex (0,5,8),true,(266171/1000000)⟩⟩, .regular ⟨.polynomial 34,[184, 212, 14],⟨areaIndex (0,2,3),false,(17653/20000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(17653/20000)⟩, ⟨areaIndex (0,5,8),true,(266171/1000000)⟩, ⟨areaIndex (0,5,7),true,(102417/500000)⟩,
   ⟨areaIndex (0,2,7),true,(122323/1000000)⟩, ⟨areaIndex (0,4,7),true,(80473/500000)⟩, ⟨areaIndex (2,4,5),true,(76311/250000)⟩,
   ⟨areaIndex (0,1,8),true,(320603/1000000)⟩, ⟨areaIndex (0,4,8),true,(15751/100000)⟩, ⟨areaIndex (0,1,7),true,(134603/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(514807/1000000)⟩, ⟨areaIndex (2,3,8),false,(498977/1000000)⟩, ⟨areaIndex (0,2,8),false,(751827/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[3, 4, 197],⟨areaIndex (0,2,4),true,(376269/1000000)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 15] ⟨areaIndex (0,2,5),true,(28239/200000)⟩,
   .regular ⟨.polynomial 18,[7],⟨areaIndex (2,3,4),false,(173689/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[36, 204, 211, 11, 1, 47, 15],⟨areaIndex (2,5,7),false,(158907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[15, 197, 212, 7, 213, 9, 192],⟨areaIndex (4,5,7),true,(59627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[187, 195, 6, 215, 3, 167],⟨areaIndex (2,5,8),false,(508751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[3, 182, 202, 183, 6, 191],⟨areaIndex (0,2,8),false,(375883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 183, 203, 184, 4],⟨areaIndex (2,3,8),false,(9979/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[168, 3, 203, 205, 5, 169],⟨areaIndex (3,4,7),false,(128697/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 78, 202, 204, 229, 227, 15],⟨areaIndex (0,1,7),true,(26921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 197, 199, 186, 223, 14],⟨areaIndex (0,4,8),true,(157517/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 219, 212],⟨areaIndex (0,1,8),true,(64121/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64121/200000)⟩, ⟨areaIndex (0,4,8),true,(157517/1000000)⟩, ⟨areaIndex (0,1,7),true,(26921/200000)⟩,
   ⟨areaIndex (3,4,7),false,(128697/250000)⟩, ⟨areaIndex (2,3,8),false,(9979/20000)⟩, ⟨areaIndex (0,2,8),false,(375883/500000)⟩,
   ⟨areaIndex (2,5,8),false,(508751/1000000)⟩, ⟨areaIndex (4,5,7),true,(59627/500000)⟩, ⟨areaIndex (2,5,7),false,(158907/500000)⟩,
   ⟨areaIndex (2,3,4),false,(173689/250000)⟩, ⟨areaIndex (0,2,5),true,(28239/200000)⟩, ⟨areaIndex (0,2,4),true,(376269/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 22,[209, 207, 7],⟨areaIndex (2,4,5),true,(152627/500000)⟩⟩, .regular ⟨.polynomial 23,[226, 221, 224, 2, 66],⟨areaIndex (0,4,7),true,(160947/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[221, 16, 214, 4, 58, 225, 195],⟨areaIndex (0,2,7),true,(122329/1000000)⟩⟩, .regular ⟨.polynomial 28,[215, 223, 205, 0, 80, 226, 7],⟨areaIndex (0,5,7),true,(102423/500000)⟩⟩,
   .regular ⟨.polynomial 29,[65, 212, 206, 15, 226, 3, 13],⟨areaIndex (0,5,8),true,(266189/1000000)⟩⟩, .regular ⟨.polynomial 34,[202, 230, 14],⟨areaIndex (0,2,3),false,(882623/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [2, 14] ⟨areaIndex (0,2,5),true,(70603/500000)⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (2,3,4),false,(347373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[53, 221, 228, 10, 1, 64, 14],⟨areaIndex (2,5,7),false,(317809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[14, 214, 229, 6, 230, 8, 209],⟨areaIndex (4,5,7),true,(119257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[204, 212, 5, 232, 3, 184],⟨areaIndex (2,5,8),false,(508749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[3, 199, 219, 200, 5, 208],⟨areaIndex (0,2,8),false,(3007/4000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(3007/4000)⟩, ⟨areaIndex (2,5,8),false,(508749/1000000)⟩, ⟨areaIndex (4,5,7),true,(119257/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(317809/1000000)⟩, ⟨areaIndex (2,3,4),false,(347373/500000)⟩, ⟨areaIndex (0,2,5),true,(70603/500000)⟩,
   ⟨areaIndex (0,2,3),false,(882623/1000000)⟩, ⟨areaIndex (0,5,8),true,(266189/1000000)⟩, ⟨areaIndex (0,5,7),true,(102423/500000)⟩,
   ⟨areaIndex (0,2,7),true,(122329/1000000)⟩, ⟨areaIndex (0,4,7),true,(160947/1000000)⟩, ⟨areaIndex (2,4,5),true,(152627/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[4, 200, 220, 201, 4],⟨areaIndex (2,3,8),false,(24947/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[185, 3, 220, 222, 5, 186],⟨areaIndex (3,4,7),false,(257391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[3, 95, 219, 221, 246, 244, 14],⟨areaIndex (0,1,7),true,(67303/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,4, true⟩,[1, 214, 216, 203, 240, 13],⟨areaIndex (0,4,8),true,(157519/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 236, 229],⟨areaIndex (0,1,8),true,(160303/500000)⟩⟩, .regular ⟨.polynomial 22,[226, 224, 7],⟨areaIndex (2,4,5),true,(305257/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[243, 238, 241, 2, 83],⟨areaIndex (0,4,7),true,(40237/250000)⟩⟩, .regular ⟨.polynomial 27,[238, 15, 231, 4, 75, 242, 212],⟨areaIndex (0,2,7),true,(122331/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[232, 240, 222, 0, 97, 243, 7],⟨areaIndex (0,5,7),true,(204851/1000000)⟩⟩, .regular ⟨.polynomial 37,[1, 2, 230],⟨areaIndex (0,2,4),true,(376279/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 13] ⟨areaIndex (0,2,5),true,(141211/1000000)⟩, .support 35 ⟨areaIndex (0,5,7), areaIndex (0,1,5), areaIndex (1,5,7), (1023/1000)⟩ [2, 162] ⟨areaIndex (1,5,7),true,(26573/250000)⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26573/250000)⟩, ⟨areaIndex (0,2,5),true,(141211/1000000)⟩, ⟨areaIndex (0,2,4),true,(376279/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(204851/1000000)⟩, ⟨areaIndex (0,2,7),true,(122331/1000000)⟩, ⟨areaIndex (0,4,7),true,(40237/250000)⟩,
   ⟨areaIndex (2,4,5),true,(305257/1000000)⟩, ⟨areaIndex (0,1,8),true,(160303/500000)⟩, ⟨areaIndex (0,4,8),true,(157519/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(67303/500000)⟩, ⟨areaIndex (3,4,7),false,(257391/500000)⟩, ⟨areaIndex (2,3,8),false,(24947/50000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 18,[6],⟨areaIndex (2,3,4),false,(694743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,5, false⟩,[70, 238, 245, 10, 2, 81, 14],⟨areaIndex (2,5,7),false,(317807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[14, 231, 246, 6, 247, 8, 226],⟨areaIndex (4,5,7),true,(59629/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[2, 215, 235, 216, 2],⟨areaIndex (2,3,8),false,(498937/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 241, 109],⟨areaIndex (1,5,8),true,(36997/125000)⟩⟩, .regular ⟨.polynomial 22,[238, 236, 2],⟨areaIndex (2,4,5),true,(152629/500000)⟩⟩,
   .regular ⟨.polynomial 28,[242, 250, 232, 10, 107, 253, 2],⟨areaIndex (0,5,7),true,(51213/250000)⟩⟩, .regular ⟨.polynomial 29,[92, 239, 233, 9, 253, 1, 6],⟨areaIndex (0,5,8),true,(266197/1000000)⟩⟩,
   .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 6] ⟨areaIndex (0,2,5),true,(35303/250000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(35303/250000)⟩, ⟨areaIndex (0,5,8),true,(266197/1000000)⟩, ⟨areaIndex (0,5,7),true,(51213/250000)⟩,
   ⟨areaIndex (2,4,5),true,(152629/500000)⟩, ⟨areaIndex (1,5,8),true,(36997/125000)⟩, ⟨areaIndex (2,3,8),false,(498937/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(59629/500000)⟩, ⟨areaIndex (2,5,7),false,(317807/1000000)⟩, ⟨areaIndex (2,3,4),false,(694743/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(160303/500000)⟩, ⟨areaIndex (0,2,5),true,(35303/250000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,3,5),true,(348267/500000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(51213/250000)⟩, ⟨areaIndex (0,5,7),false,(421321/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(266197/1000000)⟩, ⟨areaIndex (1,2,7),true,(93037/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(36997/125000)⟩, ⟨areaIndex (1,5,8),false,(70233/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(152629/500000)⟩, ⟨areaIndex (2,4,5),false,(279957/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(70671/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(24171/250000)⟩]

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
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmppStage0
