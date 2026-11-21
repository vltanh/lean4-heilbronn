module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rpmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpmpmpStage0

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
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (3,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,3,8) true, Bracket.fact (1,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(28746513/125000000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (28746513/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 1 2 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 5 0 2 3 4

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 5 2 3 4 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 0 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 8 2 3 4 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 2 7 0 1 3 4

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 9 1 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 0 1 2 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,5,7,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def terms30 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,3,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 7 1 3 4 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 4 7 0 1 2 9

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 7 8 1 2 3 4

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,4,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((0),[]), ((1),[(0,4,5)]), ((-1),[(0,1,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation48 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,1,4,5)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 3 5 1 2 4 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (0,1,3,4)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((1),[(0,3,5),(2,3,5)]), ((-1023/1000),[(0,3,5)]), ((1023/1000),[(0,2,5)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hs,
   clause47_holds S hs,
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 8],⟨areaIndex (2,7,8),false,(134861/500000)⟩⟩, .regular ⟨.polynomial 0,[1, 16],⟨areaIndex (3,7,8),false,(134861/500000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 36, 14],⟨areaIndex (0,4,8),false,(4769/10000)⟩⟩, .regular ⟨.polynomial 2,[3, 22, 16],⟨areaIndex (2,3,7),false,(124393/250000)⟩⟩,
   .regular ⟨.polynomial 3,[4, 22, 16],⟨areaIndex (2,3,8),false,(124393/250000)⟩⟩, .regular ⟨.polynomial 4,[49, 17, 39, 30, 8],⟨areaIndex (1,3,8),true,(61161/250000)⟩⟩,
   .regular ⟨.polynomial 5,[45, 19, 41, 27, 9],⟨areaIndex (2,3,7),true,(37903/250000)⟩⟩, .regular ⟨.polynomial 6,[46, 19, 41, 28, 10],⟨areaIndex (2,3,8),true,(63321/250000)⟩⟩,
   .regular ⟨.polynomial 7,[51, 29, 45, 38, 10],⟨areaIndex (0,2,4),true,(154157/1000000)⟩⟩, .regular ⟨.polynomial 8,[52, 23, 42, 34, 12],⟨areaIndex (1,4,5),true,(27689/250000)⟩⟩,
   .regular ⟨.polynomial 9,[7, 12, 53, 22, 47],⟨areaIndex (1,4,8),false,(600411/1000000)⟩⟩, .regular ⟨.polynomial 10,[2, 25, 44, 32, 14],⟨areaIndex (2,4,5),true,(25339/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(25339/200000)⟩, ⟨areaIndex (1,4,8),false,(600411/1000000)⟩, ⟨areaIndex (1,4,5),true,(27689/250000)⟩,
   ⟨areaIndex (0,2,4),true,(154157/1000000)⟩, ⟨areaIndex (2,3,8),true,(63321/250000)⟩, ⟨areaIndex (2,3,7),true,(37903/250000)⟩,
   ⟨areaIndex (1,3,8),true,(61161/250000)⟩, ⟨areaIndex (2,3,8),false,(124393/250000)⟩, ⟨areaIndex (2,3,7),false,(124393/250000)⟩,
   ⟨areaIndex (0,4,8),false,(4769/10000)⟩, ⟨areaIndex (3,7,8),false,(134861/500000)⟩, ⟨areaIndex (2,7,8),false,(134861/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[3, 24, 49, 30, 12],⟨areaIndex (0,4,8),true,(47831/200000)⟩⟩, .regular ⟨.polynomial 12,[43, 26, 38, 32, 13],⟨areaIndex (1,4,7),true,(104061/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[49, 21, 46, 27, 12],⟨areaIndex (0,4,7),true,(25653/200000)⟩⟩, .regular ⟨.polynomial 14,[33, 24, 31, 27, 10],⟨areaIndex (4,5,8),true,(52147/500000)⟩⟩,
   .regular ⟨.polynomial 15,[47, 1, 37, 57, 46, 51, 18],⟨areaIndex (0,2,7),true,(3807/40000)⟩⟩, .regular ⟨.polynomial 16,[38, 49, 29, 0, 35, 52, 12],⟨areaIndex (0,4,7),true,(3993/20000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 8, 39, 60, 55, 47, 19],⟨areaIndex (0,2,4),true,(19511/125000)⟩⟩, .regular ⟨.polynomial 18,[32, 48, 38, 43, 12, 9, 19],⟨areaIndex (1,5,7),true,(46817/500000)⟩⟩,
   .regular ⟨.polynomial 19,[57, 42, 32, 61, 54, 6, 17],⟨areaIndex (1,3,7),true,(214351/1000000)⟩⟩, .regular ⟨.polynomial 20,[42, 43, 34, 48, 40, 15, 10],⟨areaIndex (2,3,7),true,(37721/200000)⟩⟩,
   .regular ⟨.polynomial 21,[66, 41, 59, 50, 65, 0, 24],⟨areaIndex (0,2,7),true,(110161/1000000)⟩⟩, .regular ⟨.polynomial 22,[36, 49, 9, 43, 2, 40, 25],⟨areaIndex (2,7,9),true,(53351/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(53351/500000)⟩, ⟨areaIndex (0,2,7),true,(110161/1000000)⟩, ⟨areaIndex (2,3,7),true,(37721/200000)⟩,
   ⟨areaIndex (1,3,7),true,(214351/1000000)⟩, ⟨areaIndex (1,5,7),true,(46817/500000)⟩, ⟨areaIndex (0,2,4),true,(19511/125000)⟩,
   ⟨areaIndex (0,4,7),true,(3993/20000)⟩, ⟨areaIndex (0,2,7),true,(3807/40000)⟩, ⟨areaIndex (4,5,8),true,(52147/500000)⟩,
   ⟨areaIndex (0,4,7),true,(25653/200000)⟩, ⟨areaIndex (1,4,7),true,(104061/1000000)⟩, ⟨areaIndex (0,4,8),true,(47831/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[69, 28, 50, 56, 62, 46, 23],⟨areaIndex (0,1,9),true,(96199/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 12, 37],⟨areaIndex (0,3,8),false,(103349/200000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 20, 38],⟨areaIndex (1,4,8),false,(556697/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 49, 34],⟨areaIndex (1,4,8),true,(290061/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 50, 33],⟨areaIndex (1,5,8),true,(139817/500000)⟩⟩, .regular ⟨.polynomial 28,[48, 5, 35],⟨areaIndex (2,4,9),true,(146351/500000)⟩⟩,
   .regular ⟨.polynomial 29,[42, 39, 14],⟨areaIndex (3,4,5),true,(145147/500000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [71, 4] ⟨areaIndex (0,1,4),true,(127173/1000000)⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,3,5),false,(354853/500000)⟩⟩, .regular ⟨.polynomial 32,[54],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 46, 21, 68, 2, 36],⟨areaIndex (1,4,8),false,(30531/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[38, 47, 22, 69, 16, 35],⟨areaIndex (2,4,8),false,(471413/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(471413/1000000)⟩, ⟨areaIndex (1,4,8),false,(30531/62500)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(354853/500000)⟩, ⟨areaIndex (0,1,4),true,(127173/1000000)⟩, ⟨areaIndex (3,4,5),true,(145147/500000)⟩,
   ⟨areaIndex (2,4,9),true,(146351/500000)⟩, ⟨areaIndex (1,5,8),true,(139817/500000)⟩, ⟨areaIndex (1,4,8),true,(290061/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(556697/1000000)⟩, ⟨areaIndex (0,3,8),false,(103349/200000)⟩, ⟨areaIndex (0,1,9),true,(96199/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[39, 48, 23, 70, 13, 32, 55],⟨areaIndex (2,7,8),false,(47379/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[40, 49, 24, 71, 75, 57, 7],⟨areaIndex (2,8,9),true,(79317/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[12, 46, 70, 73, 71, 7, 22],⟨areaIndex (4,5,7),true,(6527/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[41, 52, 25, 18, 81, 75, 72],⟨areaIndex (0,5,7),true,(57321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[5, 47, 62, 26, 5],⟨areaIndex (1,4,7),false,(9453/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[6, 48, 63, 27, 67, 11, 3],⟨areaIndex (2,7,9),true,(29/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[42, 54, 60, 34, 81, 45],⟨areaIndex (0,3,8),false,(115287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[43, 55, 61, 35, 74, 45],⟨areaIndex (1,3,8),false,(501799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, false⟩,[44, 56, 62, 36, 32, 13],⟨areaIndex (4,5,8),true,(10669/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[9, 52, 60, 64, 90, 13, 85],⟨areaIndex (0,1,7),true,(27287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[10, 53, 61, 65, 75, 36, 17],⟨areaIndex (1,5,7),true,(133321/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 79, 69],⟨areaIndex (0,1,8),true,(64487/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(64487/200000)⟩, ⟨areaIndex (1,5,7),true,(133321/1000000)⟩, ⟨areaIndex (0,1,7),true,(27287/200000)⟩,
   ⟨areaIndex (4,5,8),true,(10669/100000)⟩, ⟨areaIndex (1,3,8),false,(501799/1000000)⟩, ⟨areaIndex (0,3,8),false,(115287/250000)⟩,
   ⟨areaIndex (2,7,9),true,(29/200)⟩, ⟨areaIndex (1,4,7),false,(9453/31250)⟩, ⟨areaIndex (0,5,7),true,(57321/500000)⟩,
   ⟨areaIndex (4,5,7),true,(6527/50000)⟩, ⟨areaIndex (2,8,9),true,(79317/500000)⟩, ⟨areaIndex (2,7,8),false,(47379/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 34,[83, 8, 58],⟨areaIndex (0,3,5),true,(150321/500000)⟩⟩, .regular ⟨.polynomial 35,[28, 2, 59],⟨areaIndex (1,3,5),true,(13771/31250)⟩⟩,
   .regular ⟨.polynomial 36,[3, 72, 55],⟨areaIndex (1,5,8),true,(319321/1000000)⟩⟩, .regular ⟨.polynomial 37,[70, 9, 57],⟨areaIndex (2,4,9),true,(331/1000)⟩⟩,
   .regular ⟨.polynomial 38,[64, 61, 7],⟨areaIndex (3,4,5),true,(29269/100000)⟩⟩, .regular ⟨.polynomial 39,[84, 41, 82, 74, 20],⟨areaIndex (1,2,4),true,(13443/125000)⟩⟩,
   .regular ⟨.polynomial 7,[22, 75, 91, 0, 56],⟨areaIndex (0,2,4),true,(91069/500000)⟩⟩, .regular ⟨.polynomial 8,[23, 2, 88, 80, 58],⟨areaIndex (1,4,5),true,(119877/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 3, 89, 77, 59],⟨areaIndex (2,4,5),true,(138829/1000000)⟩⟩, .regular ⟨.polynomial 10,[60, 23, 2, 4, 78],⟨areaIndex (0,4,5),false,(74371/250000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 70, 95, 76, 58],⟨areaIndex (0,4,8),true,(242147/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 72, 84, 78, 59],⟨areaIndex (1,4,7),true,(13591/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13591/125000)⟩, ⟨areaIndex (0,4,8),true,(242147/1000000)⟩, ⟨areaIndex (0,4,5),false,(74371/250000)⟩,
   ⟨areaIndex (2,4,5),true,(138829/1000000)⟩, ⟨areaIndex (1,4,5),true,(119877/1000000)⟩, ⟨areaIndex (0,2,4),true,(91069/500000)⟩,
   ⟨areaIndex (1,2,4),true,(13443/125000)⟩, ⟨areaIndex (3,4,5),true,(29269/100000)⟩, ⟨areaIndex (2,4,9),true,(331/1000)⟩,
   ⟨areaIndex (1,5,8),true,(319321/1000000)⟩, ⟨areaIndex (1,3,5),true,(13771/31250)⟩, ⟨areaIndex (0,3,5),true,(150321/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 40,[32, 69, 9, 72, 16],⟨areaIndex (4,5,8),true,(56469/500000)⟩⟩, .regular ⟨.polynomial 15,[92, 43, 82, 15, 7, 96, 63],⟨areaIndex (0,2,7),true,(17227/125000)⟩⟩,
   .regular ⟨.polynomial 41,[87, 94, 74, 16, 34, 97, 18],⟨areaIndex (0,4,7),true,(41533/200000)⟩⟩, .regular ⟨.polynomial 19,[100, 85, 75, 17, 97, 3, 60],⟨areaIndex (1,3,7),true,(225551/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[109, 70, 90, 1, 39, 83, 23],⟨areaIndex (0,2,9),true,(30503/250000)⟩⟩, .regular ⟨.polynomial 43,[96, 26, 15, 84, 94, 78, 32],⟨areaIndex (1,4,7),true,(111411/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[111, 70, 92, 98, 1, 88, 29],⟨areaIndex (0,1,9),true,(120919/1000000)⟩⟩, .regular ⟨.polynomial 44,[98, 74, 88, 89, 13, 75, 69],⟨areaIndex (2,7,8),true,(93021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 90, 75],⟨areaIndex (1,4,8),true,(297411/1000000)⟩⟩, .regular ⟨.polynomial 45,[88, 1, 76],⟨areaIndex (2,4,8),true,(279021/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[82, 79, 9],⟨areaIndex (3,4,5),true,(149469/500000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [23, 28] ⟨areaIndex (0,1,3),true,(177087/1000000)⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(177087/1000000)⟩, ⟨areaIndex (3,4,5),true,(149469/500000)⟩, ⟨areaIndex (2,4,8),true,(279021/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(297411/1000000)⟩, ⟨areaIndex (2,7,8),true,(93021/1000000)⟩, ⟨areaIndex (0,1,9),true,(120919/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(111411/1000000)⟩, ⟨areaIndex (0,2,9),true,(30503/250000)⟩, ⟨areaIndex (1,3,7),true,(225551/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(41533/200000)⟩, ⟨areaIndex (0,2,7),true,(17227/125000)⟩, ⟨areaIndex (4,5,8),true,(56469/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 37] ⟨areaIndex (0,1,4),true,(42117/250000)⟩, .regular ⟨.polynomial 47,[15],⟨areaIndex (0,1,5),false,(74371/250000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(350531/500000)⟩⟩, .regular ⟨.polynomial 32,[18],⟨areaIndex (2,3,4),false,(861171/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[79, 88, 17, 110, 4, 101],⟨areaIndex (1,3,8),true,(24749/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[80, 89, 18, 111, 4, 79],⟨areaIndex (1,4,8),false,(120993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[81, 90, 19, 112, 23, 2],⟨areaIndex (2,4,8),false,(2899/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[82, 91, 20, 113, 17, 75, 98],⟨areaIndex (2,7,8),false,(116933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[83, 92, 21, 114, 15, 100, 28],⟨areaIndex (2,8,9),true,(174399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[38, 89, 113, 116, 114, 10, 20],⟨areaIndex (4,5,7),true,(17319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[84, 95, 16, 18, 124, 33, 115],⟨areaIndex (0,5,7),true,(59433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[85, 95, 14, 6, 10, 120],⟨areaIndex (0,4,8),true,(124153/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(124153/500000)⟩, ⟨areaIndex (0,5,7),true,(59433/500000)⟩, ⟨areaIndex (4,5,7),true,(17319/125000)⟩,
   ⟨areaIndex (2,8,9),true,(174399/1000000)⟩, ⟨areaIndex (2,7,8),false,(116933/500000)⟩, ⟨areaIndex (2,4,8),false,(2899/6250)⟩,
   ⟨areaIndex (1,4,8),false,(120993/250000)⟩, ⟨areaIndex (1,3,8),true,(24749/100000)⟩, ⟨areaIndex (2,3,4),false,(861171/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(350531/500000)⟩, ⟨areaIndex (0,1,5),false,(74371/250000)⟩, ⟨areaIndex (0,1,4),true,(42117/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[6, 91, 106, 18, 6],⟨areaIndex (1,4,7),false,(74493/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 92, 107, 19, 111, 33, 4],⟨areaIndex (2,7,9),true,(4921/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[10, 98, 16, 78, 125, 89],⟨areaIndex (0,3,8),false,(91469/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[11, 99, 17, 79, 118, 89],⟨areaIndex (1,3,8),false,(124487/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[12, 100, 18, 80, 12],⟨areaIndex (2,3,8),false,(9783/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[10, 96, 21, 108, 134, 16, 41],⟨areaIndex (0,1,7),true,(19267/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[11, 97, 22, 109, 119, 34, 39],⟨areaIndex (1,5,7),true,(143767/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 123, 113],⟨areaIndex (0,1,8),true,(42517/125000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 9, 102],⟨areaIndex (0,3,5),true,(152433/500000)⟩⟩, .regular ⟨.polynomial 35,[29, 2, 103],⟨areaIndex (1,3,5),true,(231159/500000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 116, 99],⟨areaIndex (1,5,8),true,(329767/1000000)⟩⟩, .regular ⟨.polynomial 37,[114, 9, 101],⟨areaIndex (2,4,9),true,(21467/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(21467/62500)⟩, ⟨areaIndex (1,5,8),true,(329767/1000000)⟩, ⟨areaIndex (1,3,5),true,(231159/500000)⟩,
   ⟨areaIndex (0,3,5),true,(152433/500000)⟩, ⟨areaIndex (0,1,8),true,(42517/125000)⟩, ⟨areaIndex (1,5,7),true,(143767/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(19267/125000)⟩, ⟨areaIndex (2,3,8),false,(9783/20000)⟩, ⟨areaIndex (1,3,8),false,(124487/250000)⟩,
   ⟨areaIndex (0,3,8),false,(91469/200000)⟩, ⟨areaIndex (2,7,9),true,(4921/31250)⟩, ⟨areaIndex (1,4,7),false,(74493/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[127, 39, 125, 117, 21],⟨areaIndex (1,2,4),true,(110479/1000000)⟩⟩, .regular ⟨.polynomial 7,[24, 118, 134, 0, 99],⟨areaIndex (0,2,4),true,(10823/50000)⟩⟩,
   .regular ⟨.polynomial 8,[25, 27, 131, 123, 101],⟨areaIndex (1,4,5),true,(27071/200000)⟩⟩, .regular ⟨.polynomial 10,[1, 28, 132, 120, 102],⟨areaIndex (2,4,5),true,(2379/15625)⟩⟩,
   .regular ⟨.polynomial 10,[103, 66, 2, 29, 121],⟨areaIndex (0,4,5),false,(14053/50000)⟩⟩, .regular ⟨.polynomial 48,[103, 67, 4, 30, 122],⟨areaIndex (1,4,5),false,(346747/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 111, 7, 114, 14],⟨areaIndex (4,5,8),true,(23427/200000)⟩⟩, .regular ⟨.polynomial 15,[134, 40, 124, 13, 6, 138, 105],⟨areaIndex (0,2,7),true,(15269/100000)⟩⟩,
   .regular ⟨.polynomial 16,[125, 136, 116, 0, 34, 139, 15],⟨areaIndex (0,4,7),true,(107013/500000)⟩⟩, .regular ⟨.polynomial 19,[142, 127, 117, 15, 139, 39, 102],⟨areaIndex (1,3,7),true,(230573/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[151, 112, 132, 1, 39, 125, 21],⟨areaIndex (0,2,9),true,(26713/200000)⟩⟩, .regular ⟨.polynomial 43,[138, 25, 13, 126, 136, 120, 32],⟨areaIndex (1,4,7),true,(116719/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(116719/1000000)⟩, ⟨areaIndex (0,2,9),true,(26713/200000)⟩, ⟨areaIndex (1,3,7),true,(230573/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(107013/500000)⟩, ⟨areaIndex (0,2,7),true,(15269/100000)⟩, ⟨areaIndex (4,5,8),true,(23427/200000)⟩,
   ⟨areaIndex (1,4,5),false,(346747/1000000)⟩, ⟨areaIndex (0,4,5),false,(14053/50000)⟩, ⟨areaIndex (2,4,5),true,(2379/15625)⟩,
   ⟨areaIndex (1,4,5),true,(27071/200000)⟩, ⟨areaIndex (0,2,4),true,(10823/50000)⟩, ⟨areaIndex (1,2,4),true,(110479/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[153, 112, 134, 140, 1, 130, 28],⟨areaIndex (0,1,9),true,(127079/1000000)⟩⟩, .regular ⟨.polynomial 44,[140, 116, 130, 131, 12, 117, 111],⟨areaIndex (2,7,8),true,(46663/500000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 143, 8],⟨areaIndex (0,1,4),false,(551231/1000000)⟩⟩, .regular ⟨.polynomial 26,[3, 133, 118],⟨areaIndex (1,4,8),true,(302719/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[131, 2, 119],⟨areaIndex (2,4,8),true,(139663/500000)⟩⟩, .regular ⟨.polynomial 29,[125, 122, 10],⟨areaIndex (3,4,5),true,(60627/200000)⟩⟩,
   .support 46 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [22, 27] ⟨areaIndex (0,1,3),true,(188073/1000000)⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [23, 37] ⟨areaIndex (0,1,4),true,(8961/50000)⟩,
   .regular ⟨.polynomial 47,[15],⟨areaIndex (0,1,5),false,(14053/50000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(139373/200000)⟩⟩,
   .regular ⟨.polynomial 32,[18],⟨areaIndex (2,3,4),false,(13246/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[122, 132, 14, 154, 164, 150, 22],⟨areaIndex (1,2,7),true,(47457/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47457/500000)⟩, ⟨areaIndex (2,3,4),false,(13246/15625)⟩, ⟨areaIndex (2,3,5),false,(139373/200000)⟩,
   ⟨areaIndex (0,1,5),false,(14053/50000)⟩, ⟨areaIndex (0,1,4),true,(8961/50000)⟩, ⟨areaIndex (0,1,3),true,(188073/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(60627/200000)⟩, ⟨areaIndex (2,4,8),true,(139663/500000)⟩, ⟨areaIndex (1,4,8),true,(302719/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(551231/1000000)⟩, ⟨areaIndex (2,7,8),true,(46663/500000)⟩, ⟨areaIndex (0,1,9),true,(127079/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[123, 132, 36, 154, 5, 145],⟨areaIndex (1,3,8),true,(124347/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[124, 133, 37, 155, 5, 123],⟨areaIndex (1,4,8),false,(241397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[125, 134, 38, 156, 24, 3],⟨areaIndex (2,4,8),false,(452537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[126, 135, 39, 157, 16, 143, 27],⟨areaIndex (2,8,9),true,(44941/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[126, 137, 16, 18, 166, 31, 157],⟨areaIndex (0,5,7),true,(2413/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[127, 137, 13, 4, 9, 162],⟨areaIndex (0,4,8),true,(253543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[4, 133, 148, 18, 15, 123],⟨areaIndex (0,4,7),false,(427079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[5, 134, 149, 19, 5],⟨areaIndex (1,4,7),false,(148397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 135, 150, 20, 159, 149, 120],⟨areaIndex (2,3,7),true,(247519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 136, 151, 21, 155, 33, 5],⟨areaIndex (2,7,9),true,(162223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[11, 143, 149, 1, 11],⟨areaIndex (2,3,7),false,(14867/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,8, true⟩,[12, 144, 150, 2, 123, 8],⟨areaIndex (2,7,8),false,(226173/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,8),false,(226173/1000000)⟩, ⟨areaIndex (2,3,7),false,(14867/31250)⟩, ⟨areaIndex (2,7,9),true,(162223/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(247519/1000000)⟩, ⟨areaIndex (1,4,7),false,(148397/500000)⟩, ⟨areaIndex (0,4,7),false,(427079/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(253543/1000000)⟩, ⟨areaIndex (0,5,7),true,(2413/20000)⟩, ⟨areaIndex (2,8,9),true,(44941/250000)⟩,
   ⟨areaIndex (2,4,8),false,(452537/1000000)⟩, ⟨areaIndex (1,4,8),false,(241397/500000)⟩, ⟨areaIndex (1,3,8),true,(124347/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 144, 19, 124, 163, 134],⟨areaIndex (1,3,8),false,(122837/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[14, 145, 20, 125, 14],⟨areaIndex (2,3,8),false,(237709/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 141, 24, 153, 179, 18, 42],⟨areaIndex (0,1,7),true,(161569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[12, 142, 25, 154, 164, 36, 40],⟨areaIndex (1,5,7),true,(18799/125000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 168, 158],⟨areaIndex (0,1,8),true,(347569/1000000)⟩⟩, .regular ⟨.polynomial 34,[172, 12, 147],⟨areaIndex (0,3,5),true,(6133/20000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 2, 148],⟨areaIndex (1,3,5),true,(94793/200000)⟩⟩, .regular ⟨.polynomial 36,[3, 161, 144],⟨areaIndex (1,5,8),true,(42049/125000)⟩⟩,
   .regular ⟨.polynomial 37,[159, 10, 146],⟨areaIndex (2,4,9),true,(348223/1000000)⟩⟩, .regular ⟨.polynomial 39,[172, 41, 170, 162, 23],⟨areaIndex (1,2,4),true,(14117/125000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 163, 179, 0, 144],⟨areaIndex (0,2,4),true,(22671/100000)⟩⟩, .regular ⟨.polynomial 8,[27, 29, 176, 168, 146],⟨areaIndex (1,4,5),true,(35007/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(35007/250000)⟩, ⟨areaIndex (0,2,4),true,(22671/100000)⟩, ⟨areaIndex (1,2,4),true,(14117/125000)⟩,
   ⟨areaIndex (2,4,9),true,(348223/1000000)⟩, ⟨areaIndex (1,5,8),true,(42049/125000)⟩, ⟨areaIndex (1,3,5),true,(94793/200000)⟩,
   ⟨areaIndex (0,3,5),true,(6133/20000)⟩, ⟨areaIndex (0,1,8),true,(347569/1000000)⟩, ⟨areaIndex (1,5,7),true,(18799/125000)⟩,
   ⟨areaIndex (0,1,7),true,(161569/1000000)⟩, ⟨areaIndex (2,3,8),false,(237709/500000)⟩, ⟨areaIndex (1,3,8),false,(122837/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[1, 30, 177, 165, 147],⟨areaIndex (2,4,5),true,(78493/500000)⟩⟩, .regular ⟨.polynomial 10,[148, 111, 2, 31, 166],⟨areaIndex (0,4,5),false,(137637/500000)⟩⟩,
   .regular ⟨.polynomial 48,[148, 112, 4, 32, 167],⟨areaIndex (1,4,5),false,(172503/500000)⟩⟩, .regular ⟨.polynomial 40,[35, 156, 7, 159, 14],⟨areaIndex (4,5,8),true,(120967/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[179, 43, 169, 13, 6, 183, 150],⟨areaIndex (0,2,7),true,(51/320)⟩⟩, .regular ⟨.polynomial 41,[174, 181, 161, 14, 37, 184, 22],⟨areaIndex (1,3,8),true,(126113/500000)⟩⟩,
   .regular ⟨.polynomial 16,[171, 182, 162, 1, 37, 185, 16],⟨areaIndex (0,4,7),true,(8863/40000)⟩⟩, .regular ⟨.polynomial 19,[188, 173, 163, 16, 185, 43, 148],⟨areaIndex (1,3,7),true,(235127/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 162, 171, 13, 32, 38, 34],⟨areaIndex (1,4,7),true,(29903/250000)⟩⟩, .regular ⟨.polynomial 42,[198, 159, 179, 2, 44, 172, 25],⟨areaIndex (0,2,9),true,(138391/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[199, 158, 180, 186, 0, 176, 22],⟨areaIndex (0,1,9),true,(66693/500000)⟩⟩, .regular ⟨.polynomial 44,[186, 162, 176, 177, 13, 163, 157],⟨areaIndex (2,7,8),true,(93581/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93581/1000000)⟩, ⟨areaIndex (0,1,9),true,(66693/500000)⟩, ⟨areaIndex (0,2,9),true,(138391/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(29903/250000)⟩, ⟨areaIndex (1,3,7),true,(235127/1000000)⟩, ⟨areaIndex (0,4,7),true,(8863/40000)⟩,
   ⟨areaIndex (1,3,8),true,(126113/500000)⟩, ⟨areaIndex (0,2,7),true,(51/320)⟩, ⟨areaIndex (4,5,8),true,(120967/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(172503/500000)⟩, ⟨areaIndex (0,4,5),false,(137637/500000)⟩, ⟨areaIndex (2,4,5),true,(78493/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[45, 193, 158],⟨areaIndex (0,1,3),false,(187893/250000)⟩⟩, .regular ⟨.polynomial 49,[40, 190, 10],⟨areaIndex (0,1,4),false,(266533/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 180, 165],⟨areaIndex (1,4,8),true,(76403/250000)⟩⟩, .regular ⟨.polynomial 45,[178, 3, 166],⟨areaIndex (2,4,8),true,(279581/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[172, 169, 12],⟨areaIndex (3,4,5),true,(306967/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [24, 39] ⟨areaIndex (0,1,4),true,(183537/1000000)⟩,
   .regular ⟨.polynomial 47,[16],⟨areaIndex (0,1,5),false,(137637/500000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(693033/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19],⟨areaIndex (2,3,4),false,(421507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[168, 178, 14, 200, 210, 196, 23],⟨areaIndex (1,2,7),true,(5949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[169, 178, 40, 200, 9, 8],⟨areaIndex (0,1,8),false,(597421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[170, 179, 41, 201, 5, 169],⟨areaIndex (1,4,8),false,(482321/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(482321/1000000)⟩, ⟨areaIndex (0,1,8),false,(597421/1000000)⟩, ⟨areaIndex (1,2,7),true,(5949/62500)⟩,
   ⟨areaIndex (2,3,4),false,(421507/500000)⟩, ⟨areaIndex (2,3,5),false,(693033/1000000)⟩, ⟨areaIndex (0,1,5),false,(137637/500000)⟩,
   ⟨areaIndex (0,1,4),true,(183537/1000000)⟩, ⟨areaIndex (3,4,5),true,(306967/1000000)⟩, ⟨areaIndex (2,4,8),true,(279581/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(76403/250000)⟩, ⟨areaIndex (0,1,4),false,(266533/500000)⟩, ⟨areaIndex (0,1,3),false,(187893/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[171, 180, 42, 202, 25, 3],⟨areaIndex (2,4,8),false,(448757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[172, 181, 43, 203, 20, 38, 188],⟨areaIndex (2,7,8),false,(219241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[173, 182, 44, 204, 16, 190, 29],⟨areaIndex (2,8,9),true,(90927/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[173, 184, 18, 19, 213, 33, 204],⟨areaIndex (0,5,7),true,(60787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[174, 184, 13, 22, 10, 209],⟨areaIndex (0,4,8),true,(256237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[5, 180, 195, 20, 15, 170],⟨areaIndex (0,4,7),false,(416353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[6, 181, 196, 21, 6],⟨areaIndex (1,4,7),false,(296321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 182, 197, 22, 206, 196, 167],⟨areaIndex (2,3,7),true,(31079/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[8, 183, 198, 23, 202, 35, 5],⟨areaIndex (2,7,9),true,(82123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[12, 190, 196, 1, 12],⟨areaIndex (2,3,7),false,(235507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 190, 18, 170, 209, 180],⟨areaIndex (1,3,8),false,(30551/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[14, 191, 19, 171, 14],⟨areaIndex (2,3,8),false,(470433/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(470433/1000000)⟩, ⟨areaIndex (1,3,8),false,(30551/62500)⟩, ⟨areaIndex (2,3,7),false,(235507/500000)⟩,
   ⟨areaIndex (2,7,9),true,(82123/500000)⟩, ⟨areaIndex (2,3,7),true,(31079/125000)⟩, ⟨areaIndex (1,4,7),false,(296321/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(416353/1000000)⟩, ⟨areaIndex (0,4,8),true,(256237/1000000)⟩, ⟨areaIndex (0,5,7),true,(60787/500000)⟩,
   ⟨areaIndex (2,8,9),true,(90927/500000)⟩, ⟨areaIndex (2,7,8),false,(219241/1000000)⟩, ⟨areaIndex (2,4,8),false,(448757/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 187, 24, 199, 225, 18, 43],⟨areaIndex (0,1,7),true,(41159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[12, 188, 25, 200, 210, 37, 41],⟨areaIndex (1,5,7),true,(153247/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 214, 204],⟨areaIndex (0,1,8),true,(87659/250000)⟩⟩, .regular ⟨.polynomial 34,[218, 11, 193],⟨areaIndex (0,3,5),true,(153787/500000)⟩⟩,
   .regular ⟨.polynomial 35,[32, 2, 194],⟨areaIndex (1,3,5),true,(240687/500000)⟩⟩, .regular ⟨.polynomial 36,[3, 207, 190],⟨areaIndex (1,5,8),true,(339247/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[205, 9, 192],⟨areaIndex (2,4,9),true,(175123/500000)⟩⟩, .regular ⟨.polynomial 39,[218, 42, 216, 208, 23],⟨areaIndex (1,2,4),true,(28549/250000)⟩⟩,
   .regular ⟨.polynomial 7,[26, 209, 225, 0, 190],⟨areaIndex (0,2,4),true,(231037/1000000)⟩⟩, .regular ⟨.polynomial 8,[27, 28, 222, 214, 192],⟨areaIndex (1,4,5),true,(71199/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 29, 223, 211, 193],⟨areaIndex (2,4,5),true,(79787/500000)⟩⟩, .regular ⟨.polynomial 10,[194, 157, 2, 30, 212],⟨areaIndex (0,4,5),false,(68027/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(68027/250000)⟩, ⟨areaIndex (2,4,5),true,(79787/500000)⟩, ⟨areaIndex (1,4,5),true,(71199/500000)⟩,
   ⟨areaIndex (0,2,4),true,(231037/1000000)⟩, ⟨areaIndex (1,2,4),true,(28549/250000)⟩, ⟨areaIndex (2,4,9),true,(175123/500000)⟩,
   ⟨areaIndex (1,5,8),true,(339247/1000000)⟩, ⟨areaIndex (1,3,5),true,(240687/500000)⟩, ⟨areaIndex (0,3,5),true,(153787/500000)⟩,
   ⟨areaIndex (0,1,8),true,(87659/250000)⟩, ⟨areaIndex (1,5,7),true,(153247/1000000)⟩, ⟨areaIndex (0,1,7),true,(41159/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 48,[194, 158, 4, 31, 213],⟨areaIndex (1,4,5),false,(13753/40000)⟩⟩, .regular ⟨.polynomial 40,[34, 202, 7, 205, 14],⟨areaIndex (4,5,8),true,(1917/15625)⟩⟩,
   .regular ⟨.polynomial 15,[225, 43, 215, 13, 6, 229, 196],⟨areaIndex (0,2,7),true,(162671/1000000)⟩⟩, .regular ⟨.polynomial 41,[220, 227, 207, 14, 36, 230, 21],⟨areaIndex (1,3,8),true,(52011/200000)⟩⟩,
   .regular ⟨.polynomial 16,[217, 228, 208, 1, 36, 231, 22],⟨areaIndex (2,3,8),true,(126901/500000)⟩⟩, .regular ⟨.polynomial 16,[218, 229, 209, 2, 37, 232, 17],⟨areaIndex (0,4,7),true,(1797/8000)⟩⟩,
   .regular ⟨.polynomial 19,[235, 220, 210, 17, 232, 45, 195],⟨areaIndex (1,3,7),true,(118709/500000)⟩⟩, .regular ⟨.polynomial 50,[11, 209, 218, 14, 33, 38, 35],⟨areaIndex (1,4,7),true,(122081/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[245, 206, 226, 2, 45, 219, 25],⟨areaIndex (0,2,9),true,(141549/1000000)⟩⟩, .regular ⟨.polynomial 23,[246, 205, 227, 233, 0, 223, 31],⟨areaIndex (0,1,9),true,(138943/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[233, 209, 223, 224, 14, 210, 204],⟨areaIndex (2,7,8),true,(5857/62500)⟩⟩, .regular ⟨.polynomial 51,[45, 240, 205],⟨areaIndex (0,1,3),false,(733407/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(733407/1000000)⟩, ⟨areaIndex (2,7,8),true,(5857/62500)⟩, ⟨areaIndex (0,1,9),true,(138943/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(141549/1000000)⟩, ⟨areaIndex (1,4,7),true,(122081/1000000)⟩, ⟨areaIndex (1,3,7),true,(118709/500000)⟩,
   ⟨areaIndex (0,4,7),true,(1797/8000)⟩, ⟨areaIndex (2,3,8),true,(126901/500000)⟩, ⟨areaIndex (1,3,8),true,(52011/200000)⟩,
   ⟨areaIndex (0,2,7),true,(162671/1000000)⟩, ⟨areaIndex (4,5,8),true,(1917/15625)⟩, ⟨areaIndex (1,4,5),false,(13753/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 49,[41, 237, 11],⟨areaIndex (0,1,4),false,(526099/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 227, 212],⟨areaIndex (1,4,8),true,(308081/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[225, 3, 213],⟨areaIndex (2,4,8),true,(8741/31250)⟩⟩, .regular ⟨.polynomial 29,[219, 216, 13],⟨areaIndex (3,4,5),true,(19293/62500)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 40] ⟨areaIndex (0,1,4),true,(185319/1000000)⟩, .regular ⟨.polynomial 47,[17],⟨areaIndex (0,1,5),false,(68027/250000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(43207/62500)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (2,3,4),false,(420213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[45, 234, 244, 31, 249, 237, 224],⟨areaIndex (3,4,7),true,(140057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[216, 0, 15, 248, 258, 244, 25],⟨areaIndex (1,2,7),true,(47661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[217, 226, 41, 248, 10, 9],⟨areaIndex (0,1,8),false,(292463/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[218, 227, 42, 249, 6, 217],⟨areaIndex (1,4,8),false,(241063/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(241063/500000)⟩, ⟨areaIndex (0,1,8),false,(292463/500000)⟩, ⟨areaIndex (1,2,7),true,(47661/500000)⟩,
   ⟨areaIndex (3,4,7),true,(140057/500000)⟩, ⟨areaIndex (2,3,4),false,(420213/500000)⟩, ⟨areaIndex (2,3,5),false,(43207/62500)⟩,
   ⟨areaIndex (0,1,5),false,(68027/250000)⟩, ⟨areaIndex (0,1,4),true,(185319/1000000)⟩, ⟨areaIndex (3,4,5),true,(19293/62500)⟩,
   ⟨areaIndex (2,4,8),true,(8741/31250)⟩, ⟨areaIndex (1,4,8),true,(308081/1000000)⟩, ⟨areaIndex (0,1,4),false,(526099/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[219, 228, 43, 250, 27, 4],⟨areaIndex (2,4,8),false,(446829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[220, 229, 44, 251, 22, 39, 236],⟨areaIndex (2,7,8),false,(216223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[221, 230, 45, 252, 17, 238, 31],⟨areaIndex (2,8,9),true,(36573/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[221, 6, 19, 20, 261, 35, 252],⟨areaIndex (0,5,7),true,(12229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[222, 232, 14, 24, 11, 257],⟨areaIndex (0,4,8),true,(129169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[5, 228, 243, 21, 16, 218],⟨areaIndex (0,4,7),false,(412159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[6, 229, 244, 22, 6],⟨areaIndex (1,4,7),false,(148063/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 230, 245, 23, 254, 244, 26],⟨areaIndex (2,3,7),true,(249647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[8, 231, 246, 24, 250, 37, 5],⟨areaIndex (2,7,9),true,(2584/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[13, 12, 244, 1, 13],⟨areaIndex (2,3,7),false,(29207/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[14, 238, 19, 29, 257, 228],⟨areaIndex (1,3,8),false,(121857/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[15, 239, 20, 30, 15],⟨areaIndex (2,3,8),false,(233857/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(233857/500000)⟩, ⟨areaIndex (1,3,8),false,(121857/250000)⟩, ⟨areaIndex (2,3,7),false,(29207/62500)⟩,
   ⟨areaIndex (2,7,9),true,(2584/15625)⟩, ⟨areaIndex (2,3,7),true,(249647/1000000)⟩, ⟨areaIndex (1,4,7),false,(148063/500000)⟩,
   ⟨areaIndex (0,4,7),false,(412159/1000000)⟩, ⟨areaIndex (0,4,8),true,(129169/500000)⟩, ⟨areaIndex (0,5,7),true,(12229/100000)⟩,
   ⟨areaIndex (2,8,9),true,(36573/200000)⟩, ⟨areaIndex (2,7,8),false,(216223/1000000)⟩, ⟨areaIndex (2,4,8),false,(446829/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[11, 235, 25, 247, 273, 19, 45],⟨areaIndex (0,1,7),true,(5187/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[12, 236, 26, 248, 258, 39, 43],⟨areaIndex (1,5,7),true,(38653/250000)⟩⟩,
   .regular ⟨.polynomial 33,[1, 262, 252],⟨areaIndex (0,1,8),true,(21999/62500)⟩⟩, .regular ⟨.polynomial 34,[266, 11, 241],⟨areaIndex (0,3,5),true,(30829/100000)⟩⟩,
   .regular ⟨.polynomial 35,[33, 2, 242],⟨areaIndex (1,3,5),true,(48503/100000)⟩⟩, .regular ⟨.polynomial 36,[3, 255, 238],⟨areaIndex (1,5,8),true,(85153/250000)⟩⟩,
   .regular ⟨.polynomial 37,[253, 9, 240],⟨areaIndex (2,4,9),true,(21961/62500)⟩⟩, .regular ⟨.polynomial 39,[266, 44, 264, 256, 24],⟨areaIndex (1,2,4),true,(28707/250000)⟩⟩,
   .regular ⟨.polynomial 7,[27, 257, 273, 0, 238],⟨areaIndex (0,2,4),true,(232911/1000000)⟩⟩, .regular ⟨.polynomial 8,[28, 29, 270, 262, 240],⟨areaIndex (1,4,5),true,(71709/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 30, 271, 259, 241],⟨areaIndex (2,4,5),true,(40181/250000)⟩⟩, .regular ⟨.polynomial 10,[242, 205, 2, 31, 260],⟨areaIndex (0,4,5),false,(135351/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,4,5),false,(135351/500000)⟩, ⟨areaIndex (2,4,5),true,(40181/250000)⟩, ⟨areaIndex (1,4,5),true,(71709/500000)⟩,
   ⟨areaIndex (0,2,4),true,(232911/1000000)⟩, ⟨areaIndex (1,2,4),true,(28707/250000)⟩, ⟨areaIndex (2,4,9),true,(21961/62500)⟩,
   ⟨areaIndex (1,5,8),true,(85153/250000)⟩, ⟨areaIndex (1,3,5),true,(48503/100000)⟩, ⟨areaIndex (0,3,5),true,(30829/100000)⟩,
   ⟨areaIndex (0,1,8),true,(21999/62500)⟩, ⟨areaIndex (1,5,7),true,(38653/250000)⟩, ⟨areaIndex (0,1,7),true,(5187/31250)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 48,[242, 206, 4, 32, 261],⟨areaIndex (1,4,5),false,(17163/50000)⟩⟩, .regular ⟨.polynomial 40,[35, 250, 7, 253, 14],⟨areaIndex (4,5,8),true,(15471/125000)⟩⟩,
   .regular ⟨.polynomial 15,[273, 44, 263, 13, 6, 277, 244],⟨areaIndex (0,2,7),true,(1641/10000)⟩⟩, .regular ⟨.polynomial 41,[268, 275, 255, 14, 37, 278, 21],⟨areaIndex (1,3,8),true,(263563/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[265, 276, 256, 1, 37, 279, 22],⟨areaIndex (2,3,8),true,(256737/1000000)⟩⟩, .regular ⟨.polynomial 16,[266, 277, 257, 2, 38, 280, 17],⟨areaIndex (0,4,7),true,(226241/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[283, 268, 258, 17, 280, 46, 243],⟨areaIndex (1,3,7),true,(1913/8000)⟩⟩, .regular ⟨.polynomial 50,[11, 257, 266, 14, 33, 39, 36],⟨areaIndex (1,4,7),true,(6163/50000)⟩⟩,
   .regular ⟨.polynomial 42,[293, 254, 274, 2, 46, 267, 25],⟨areaIndex (0,2,9),true,(28779/200000)⟩⟩, .regular ⟨.polynomial 23,[294, 253, 275, 281, 0, 271, 31],⟨areaIndex (0,1,9),true,(141891/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[281, 257, 271, 272, 14, 258, 252],⟨areaIndex (2,7,8),true,(46889/500000)⟩⟩, .regular ⟨.polynomial 51,[46, 288, 253],⟨areaIndex (0,1,3),false,(18161/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(18161/25000)⟩, ⟨areaIndex (2,7,8),true,(46889/500000)⟩, ⟨areaIndex (0,1,9),true,(141891/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(28779/200000)⟩, ⟨areaIndex (1,4,7),true,(6163/50000)⟩, ⟨areaIndex (1,3,7),true,(1913/8000)⟩,
   ⟨areaIndex (0,4,7),true,(226241/1000000)⟩, ⟨areaIndex (2,3,8),true,(256737/1000000)⟩, ⟨areaIndex (1,3,8),true,(263563/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1641/10000)⟩, ⟨areaIndex (4,5,8),true,(15471/125000)⟩, ⟨areaIndex (1,4,5),false,(17163/50000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 49,[42, 285, 11],⟨areaIndex (0,1,4),false,(8162/15625)⟩⟩, .regular ⟨.polynomial 26,[5, 275, 260],⟨areaIndex (1,4,8),true,(15463/50000)⟩⟩,
   .regular ⟨.polynomial 45,[273, 3, 261],⟨areaIndex (2,4,8),true,(139889/500000)⟩⟩, .regular ⟨.polynomial 29,[267, 264, 13],⟨areaIndex (3,4,5),true,(38721/125000)⟩⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 40] ⟨areaIndex (0,1,4),true,(93049/500000)⟩, .regular ⟨.polynomial 47,[17],⟨areaIndex (0,1,5),false,(135351/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(86279/125000)⟩⟩, .regular ⟨.polynomial 32,[20],⟨areaIndex (2,3,4),false,(209819/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[45, 282, 292, 31, 297, 285, 272],⟨areaIndex (3,4,7),true,(284111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[264, 0, 15, 296, 306, 292, 25],⟨areaIndex (1,2,7),true,(95391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[265, 274, 41, 296, 10, 9],⟨areaIndex (0,1,8),false,(289893/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[266, 275, 42, 297, 6, 265],⟨areaIndex (1,4,8),false,(482041/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(482041/1000000)⟩, ⟨areaIndex (0,1,8),false,(289893/500000)⟩, ⟨areaIndex (1,2,7),true,(95391/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(284111/1000000)⟩, ⟨areaIndex (2,3,4),false,(209819/250000)⟩, ⟨areaIndex (2,3,5),false,(86279/125000)⟩,
   ⟨areaIndex (0,1,5),false,(135351/500000)⟩, ⟨areaIndex (0,1,4),true,(93049/500000)⟩, ⟨areaIndex (3,4,5),true,(38721/125000)⟩,
   ⟨areaIndex (2,4,8),true,(139889/500000)⟩, ⟨areaIndex (1,4,8),true,(15463/50000)⟩, ⟨areaIndex (0,1,4),false,(8162/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[267, 276, 43, 298, 27, 4],⟨areaIndex (2,4,8),false,(222989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[268, 277, 44, 299, 22, 39, 284],⟨areaIndex (2,7,8),false,(213987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[269, 278, 45, 300, 17, 286, 31],⟨areaIndex (2,8,9),true,(183493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[269, 6, 19, 20, 309, 35, 300],⟨areaIndex (0,5,7),true,(122671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[270, 280, 14, 24, 11, 305],⟨areaIndex (0,4,8),true,(129667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[5, 276, 291, 21, 16, 266],⟨areaIndex (0,4,7),false,(204981/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[6, 277, 292, 22, 6],⟨areaIndex (1,4,7),false,(296041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[7, 278, 293, 23, 302, 292, 26],⟨areaIndex (2,3,7),true,(125409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[8, 279, 294, 24, 298, 37, 5],⟨areaIndex (2,7,9),true,(165987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[13, 12, 292, 1, 13],⟨areaIndex (2,3,7),false,(92433/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,3, true⟩,[14, 286, 19, 29, 313, 277],⟨areaIndex (0,3,8),false,(89273/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 287, 20, 30, 306, 277],⟨areaIndex (1,3,8),false,(1217/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(1217/2500)⟩, ⟨areaIndex (0,3,8),false,(89273/200000)⟩, ⟨areaIndex (2,3,7),false,(92433/200000)⟩,
   ⟨areaIndex (2,7,9),true,(165987/1000000)⟩, ⟨areaIndex (2,3,7),true,(125409/500000)⟩, ⟨areaIndex (1,4,7),false,(296041/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(204981/500000)⟩, ⟨areaIndex (0,4,8),true,(129667/500000)⟩, ⟨areaIndex (0,5,7),true,(122671/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(183493/1000000)⟩, ⟨areaIndex (2,7,8),false,(213987/1000000)⟩, ⟨areaIndex (2,4,8),false,(222989/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 288, 21, 31, 16],⟨areaIndex (2,3,8),false,(233249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[12, 284, 26, 296, 322, 20, 46],⟨areaIndex (0,1,7),true,(83291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[13, 285, 27, 297, 307, 40, 44],⟨areaIndex (1,5,7),true,(38809/250000)⟩⟩, .regular ⟨.polynomial 33,[1, 311, 301],⟨areaIndex (0,1,8),true,(176291/500000)⟩⟩,
   .regular ⟨.polynomial 34,[315, 12, 290],⟨areaIndex (0,3,5),true,(308671/1000000)⟩⟩, .regular ⟨.polynomial 35,[34, 2, 291],⟨areaIndex (1,3,5),true,(487361/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 304, 287],⟨areaIndex (1,5,8),true,(85309/250000)⟩⟩, .regular ⟨.polynomial 37,[302, 10, 289],⟨areaIndex (2,4,9),true,(351987/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[315, 45, 313, 305, 25],⟨areaIndex (1,2,4),true,(115163/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 306, 322, 0, 287],⟨areaIndex (0,2,4),true,(9351/40000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 30, 319, 311, 289],⟨areaIndex (1,4,5),true,(71969/500000)⟩⟩, .regular ⟨.polynomial 10,[1, 31, 320, 308, 290],⟨areaIndex (2,4,5),true,(32267/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(32267/200000)⟩, ⟨areaIndex (1,4,5),true,(71969/500000)⟩, ⟨areaIndex (0,2,4),true,(9351/40000)⟩,
   ⟨areaIndex (1,2,4),true,(115163/1000000)⟩, ⟨areaIndex (2,4,9),true,(351987/1000000)⟩, ⟨areaIndex (1,5,8),true,(85309/250000)⟩,
   ⟨areaIndex (1,3,5),true,(487361/1000000)⟩, ⟨areaIndex (0,3,5),true,(308671/1000000)⟩, ⟨areaIndex (0,1,8),true,(176291/500000)⟩,
   ⟨areaIndex (1,5,7),true,(38809/250000)⟩, ⟨areaIndex (0,1,7),true,(83291/500000)⟩, ⟨areaIndex (2,3,8),false,(233249/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 10,[291, 254, 2, 32, 309],⟨areaIndex (0,4,5),false,(134977/500000)⟩⟩, .regular ⟨.polynomial 48,[291, 255, 4, 33, 310],⟨areaIndex (1,4,5),false,(85733/250000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 299, 7, 302, 14],⟨areaIndex (4,5,8),true,(124273/1000000)⟩⟩, .regular ⟨.polynomial 15,[322, 45, 312, 13, 6, 326, 293],⟨areaIndex (0,2,7),true,(164767/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[317, 324, 304, 14, 38, 327, 22],⟨areaIndex (1,3,8),true,(265379/1000000)⟩⟩, .regular ⟨.polynomial 16,[314, 325, 305, 1, 38, 328, 23],⟨areaIndex (2,3,8),true,(258279/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[315, 326, 306, 2, 39, 329, 17],⟨areaIndex (0,4,7),true,(226977/1000000)⟩⟩, .regular ⟨.polynomial 19,[332, 317, 307, 17, 329, 47, 292],⟨areaIndex (1,3,7),true,(59983/250000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 306, 315, 14, 34, 40, 37],⟨areaIndex (1,4,7),true,(15499/125000)⟩⟩, .regular ⟨.polynomial 42,[342, 303, 323, 2, 47, 316, 26],⟨areaIndex (0,2,9),true,(145093/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[343, 302, 324, 330, 0, 320, 32],⟨areaIndex (0,1,9),true,(71947/500000)⟩⟩, .regular ⟨.polynomial 44,[330, 306, 320, 321, 14, 307, 301],⟨areaIndex (2,7,8),true,(93813/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93813/1000000)⟩, ⟨areaIndex (0,1,9),true,(71947/500000)⟩, ⟨areaIndex (0,2,9),true,(145093/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15499/125000)⟩, ⟨areaIndex (1,3,7),true,(59983/250000)⟩, ⟨areaIndex (0,4,7),true,(226977/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(258279/1000000)⟩, ⟨areaIndex (1,3,8),true,(265379/1000000)⟩, ⟨areaIndex (0,2,7),true,(164767/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(124273/1000000)⟩, ⟨areaIndex (1,4,5),false,(85733/250000)⟩, ⟨areaIndex (0,4,5),false,(134977/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 51,[47, 337, 302],⟨areaIndex (0,1,3),false,(722709/1000000)⟩⟩, .regular ⟨.polynomial 49,[43, 334, 11],⟨areaIndex (0,1,4),false,(260317/500000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 324, 309],⟨areaIndex (1,4,8),true,(38749/125000)⟩⟩, .regular ⟨.polynomial 45,[322, 3, 310],⟨areaIndex (2,4,8),true,(279813/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[316, 313, 13],⟨areaIndex (3,4,5),true,(310273/1000000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [25, 30] ⟨areaIndex (0,1,3),true,(9937/50000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 42] ⟨areaIndex (0,1,4),true,(46611/250000)⟩, .regular ⟨.polynomial 47,[18],⟨areaIndex (0,1,5),false,(134977/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(689727/1000000)⟩⟩, .regular ⟨.polynomial 32,[21],⟨areaIndex (2,3,4),false,(167733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[47, 332, 342, 32, 347, 335, 322],⟨areaIndex (3,4,7),true,(57161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[314, 0, 16, 346, 356, 342, 26],⟨areaIndex (1,2,7),true,(23857/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(23857/250000)⟩, ⟨areaIndex (3,4,7),true,(57161/200000)⟩, ⟨areaIndex (2,3,4),false,(167733/200000)⟩,
   ⟨areaIndex (2,3,5),false,(689727/1000000)⟩, ⟨areaIndex (0,1,5),false,(134977/500000)⟩, ⟨areaIndex (0,1,4),true,(46611/250000)⟩,
   ⟨areaIndex (0,1,3),true,(9937/50000)⟩, ⟨areaIndex (3,4,5),true,(310273/1000000)⟩, ⟨areaIndex (2,4,8),true,(279813/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(38749/125000)⟩, ⟨areaIndex (0,1,4),false,(260317/500000)⟩, ⟨areaIndex (0,1,3),false,(722709/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[315, 324, 43, 346, 11, 10],⟨areaIndex (0,1,8),false,(3607/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[316, 325, 44, 347, 6, 315],⟨areaIndex (1,4,8),false,(482003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[317, 326, 45, 348, 28, 4],⟨areaIndex (2,4,8),false,(22277/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[318, 327, 46, 349, 23, 41, 334],⟨areaIndex (2,7,8),false,(105511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[319, 328, 47, 350, 18, 336, 32],⟨areaIndex (2,8,9),true,(7353/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[319, 6, 20, 21, 359, 36, 350],⟨areaIndex (0,5,7),true,(1229/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[320, 330, 15, 25, 12, 321],⟨areaIndex (0,3,8),false,(222859/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[321, 331, 16, 26, 12, 356],⟨areaIndex (0,4,8),true,(129969/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[6, 327, 342, 23, 18, 317],⟨areaIndex (0,4,7),false,(408931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[7, 328, 343, 24, 7],⟨areaIndex (1,4,7),false,(296003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[8, 329, 344, 25, 353, 343, 28],⟨areaIndex (2,3,7),true,(62869/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[9, 330, 345, 26, 349, 39, 6],⟨areaIndex (2,7,9),true,(83167/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(83167/500000)⟩, ⟨areaIndex (2,3,7),true,(62869/250000)⟩, ⟨areaIndex (1,4,7),false,(296003/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(408931/1000000)⟩, ⟨areaIndex (0,4,8),true,(129969/500000)⟩, ⟨areaIndex (0,3,8),false,(222859/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1229/10000)⟩, ⟨areaIndex (2,8,9),true,(7353/40000)⟩, ⟨areaIndex (2,7,8),false,(105511/500000)⟩,
   ⟨areaIndex (2,4,8),false,(22277/50000)⟩, ⟨areaIndex (1,4,8),false,(482003/1000000)⟩, ⟨areaIndex (0,1,8),false,(3607/6250)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[14, 13, 343, 1, 14],⟨areaIndex (2,3,7),false,(22993/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[15, 337, 21, 31, 356, 327],⟨areaIndex (1,3,8),false,(243233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[16, 338, 22, 32, 16],⟨areaIndex (2,3,8),false,(116463/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[12, 334, 27, 346, 372, 20, 47],⟨areaIndex (0,1,7),true,(166859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[13, 335, 28, 347, 357, 41, 45],⟨areaIndex (1,5,7),true,(155541/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 361, 351],⟨areaIndex (0,1,8),true,(352859/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[365, 12, 340],⟨areaIndex (0,3,5),true,(3089/10000)⟩⟩, .regular ⟨.polynomial 35,[35, 2, 341],⟨areaIndex (1,3,5),true,(488473/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 354, 337],⟨areaIndex (1,5,8),true,(341541/1000000)⟩⟩, .regular ⟨.polynomial 37,[352, 9, 339],⟨areaIndex (2,4,9),true,(176167/500000)⟩⟩,
   .regular ⟨.polynomial 39,[365, 46, 363, 355, 25],⟨areaIndex (1,2,4),true,(115329/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 356, 372, 0, 337],⟨areaIndex (0,2,4),true,(58543/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(58543/250000)⟩, ⟨areaIndex (1,2,4),true,(115329/1000000)⟩, ⟨areaIndex (2,4,9),true,(176167/500000)⟩,
   ⟨areaIndex (1,5,8),true,(341541/1000000)⟩, ⟨areaIndex (1,3,5),true,(488473/1000000)⟩, ⟨areaIndex (0,3,5),true,(3089/10000)⟩,
   ⟨areaIndex (0,1,8),true,(352859/1000000)⟩, ⟨areaIndex (1,5,7),true,(155541/1000000)⟩, ⟨areaIndex (0,1,7),true,(166859/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(116463/250000)⟩, ⟨areaIndex (1,3,8),false,(243233/500000)⟩, ⟨areaIndex (2,3,7),false,(22993/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[29, 31, 369, 361, 339],⟨areaIndex (1,4,5),true,(5767/40000)⟩⟩, .regular ⟨.polynomial 10,[1, 32, 370, 358, 340],⟨areaIndex (2,4,5),true,(8081/50000)⟩⟩,
   .regular ⟨.polynomial 10,[341, 304, 2, 33, 359],⟨areaIndex (0,4,5),false,(134803/500000)⟩⟩, .regular ⟨.polynomial 48,[341, 305, 4, 34, 360],⟨areaIndex (1,4,5),false,(171387/500000)⟩⟩,
   .regular ⟨.polynomial 40,[37, 349, 7, 352, 14],⟨areaIndex (4,5,8),true,(31139/250000)⟩⟩, .regular ⟨.polynomial 15,[372, 46, 362, 13, 6, 376, 343],⟨areaIndex (0,2,7),true,(41269/250000)⟩⟩,
   .regular ⟨.polynomial 41,[367, 374, 354, 14, 39, 377, 21],⟨areaIndex (1,3,8),true,(266277/1000000)⟩⟩, .regular ⟨.polynomial 16,[364, 375, 355, 1, 39, 378, 22],⟨areaIndex (2,3,8),true,(4047/15625)⟩⟩,
   .regular ⟨.polynomial 16,[365, 376, 356, 2, 40, 379, 17],⟨areaIndex (0,4,7),true,(227361/1000000)⟩⟩, .regular ⟨.polynomial 19,[382, 367, 357, 17, 379, 48, 342],⟨areaIndex (1,3,7),true,(120207/500000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 356, 365, 14, 34, 41, 37],⟨areaIndex (1,4,7),true,(62171/500000)⟩⟩, .regular ⟨.polynomial 42,[392, 353, 373, 2, 48, 366, 25],⟨areaIndex (0,2,9),true,(72931/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(72931/500000)⟩, ⟨areaIndex (1,4,7),true,(62171/500000)⟩, ⟨areaIndex (1,3,7),true,(120207/500000)⟩,
   ⟨areaIndex (0,4,7),true,(227361/1000000)⟩, ⟨areaIndex (2,3,8),true,(4047/15625)⟩, ⟨areaIndex (1,3,8),true,(266277/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(41269/250000)⟩, ⟨areaIndex (4,5,8),true,(31139/250000)⟩, ⟨areaIndex (1,4,5),false,(171387/500000)⟩,
   ⟨areaIndex (0,4,5),false,(134803/500000)⟩, ⟨areaIndex (2,4,5),true,(8081/50000)⟩, ⟨areaIndex (1,4,5),true,(5767/40000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 23,[393, 352, 374, 380, 0, 370, 32],⟨areaIndex (0,1,9),true,(29251/200000)⟩⟩, .regular ⟨.polynomial 44,[380, 356, 370, 371, 14, 357, 351],⟨areaIndex (2,7,8),true,(9383/100000)⟩⟩,
   .regular ⟨.polynomial 51,[48, 387, 352],⟨areaIndex (0,1,3),false,(28839/40000)⟩⟩, .regular ⟨.polynomial 49,[43, 384, 11],⟨areaIndex (0,1,4),false,(32483/62500)⟩⟩,
   .regular ⟨.polynomial 26,[5, 374, 359],⟨areaIndex (1,4,8),true,(155171/500000)⟩⟩, .regular ⟨.polynomial 45,[372, 3, 360],⟨areaIndex (2,4,8),true,(27983/100000)⟩⟩,
   .regular ⟨.polynomial 29,[366, 363, 13],⟨areaIndex (3,4,5),true,(77639/250000)⟩⟩, .support 46 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [25, 36] ⟨areaIndex (0,1,3),true,(199119/1000000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [26, 42] ⟨areaIndex (0,1,4),true,(186603/1000000)⟩, .regular ⟨.polynomial 47,[18],⟨areaIndex (0,1,5),false,(134803/500000)⟩⟩,
   .regular ⟨.polynomial 31,[3],⟨areaIndex (2,3,5),false,(172361/250000)⟩⟩, .regular ⟨.polynomial 32,[21],⟨areaIndex (2,3,4),false,(41919/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(41919/50000)⟩, ⟨areaIndex (2,3,5),false,(172361/250000)⟩, ⟨areaIndex (0,1,5),false,(134803/500000)⟩,
   ⟨areaIndex (0,1,4),true,(186603/1000000)⟩, ⟨areaIndex (0,1,3),true,(199119/1000000)⟩, ⟨areaIndex (3,4,5),true,(77639/250000)⟩,
   ⟨areaIndex (2,4,8),true,(27983/100000)⟩, ⟨areaIndex (1,4,8),true,(155171/500000)⟩, ⟨areaIndex (0,1,4),false,(32483/62500)⟩,
   ⟨areaIndex (0,1,3),false,(28839/40000)⟩, ⟨areaIndex (2,7,8),true,(9383/100000)⟩, ⟨areaIndex (0,1,9),true,(29251/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[47, 382, 392, 32, 397, 385, 372],⟨areaIndex (3,4,7),true,(35837/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[364, 0, 16, 396, 406, 392, 26],⟨areaIndex (1,2,7),true,(47723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[365, 374, 42, 396, 11, 10],⟨areaIndex (0,1,8),false,(71981/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[366, 375, 43, 397, 6, 365],⟨areaIndex (1,4,8),false,(240993/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[367, 376, 44, 398, 28, 4],⟨areaIndex (2,4,8),false,(55667/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,7, false⟩,[368, 377, 45, 399, 23, 40, 384],⟨areaIndex (2,7,8),false,(209693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[369, 378, 46, 400, 18, 386, 32],⟨areaIndex (2,8,9),true,(23003/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[369, 6, 20, 21, 409, 36, 400],⟨areaIndex (0,5,7),true,(123017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[370, 380, 15, 25, 12, 371],⟨areaIndex (0,3,8),false,(222673/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[371, 381, 16, 26, 12, 406],⟨areaIndex (0,4,8),true,(130113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[6, 377, 392, 23, 18, 367],⟨areaIndex (0,4,7),false,(408397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[7, 378, 393, 24, 7],⟨areaIndex (1,4,7),false,(147993/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(147993/500000)⟩, ⟨areaIndex (0,4,7),false,(408397/1000000)⟩, ⟨areaIndex (0,4,8),true,(130113/500000)⟩,
   ⟨areaIndex (0,3,8),false,(222673/500000)⟩, ⟨areaIndex (0,5,7),true,(123017/1000000)⟩, ⟨areaIndex (2,8,9),true,(23003/125000)⟩,
   ⟨areaIndex (2,7,8),false,(209693/1000000)⟩, ⟨areaIndex (2,4,8),false,(55667/125000)⟩, ⟨areaIndex (1,4,8),false,(240993/500000)⟩,
   ⟨areaIndex (0,1,8),false,(71981/125000)⟩, ⟨areaIndex (1,2,7),true,(47723/500000)⟩, ⟨areaIndex (3,4,7),true,(35837/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[8, 379, 394, 25, 398, 38, 5],⟨areaIndex (2,7,9),true,(166521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[13, 385, 19, 29, 404, 375],⟨areaIndex (1,3,8),false,(486309/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[14, 386, 20, 30, 14],⟨areaIndex (2,3,8),false,(9311/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[10, 382, 25, 394, 420, 18, 45],⟨areaIndex (0,1,7),true,(41747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[11, 383, 26, 395, 405, 39, 43],⟨areaIndex (1,5,7),true,(31137/200000)⟩⟩, .regular ⟨.polynomial 33,[1, 409, 399],⟨areaIndex (0,1,8),true,(88247/250000)⟩⟩,
   .regular ⟨.polynomial 34,[413, 10, 388],⟨areaIndex (0,3,5),true,(309017/1000000)⟩⟩, .regular ⟨.polynomial 35,[33, 2, 389],⟨areaIndex (1,3,5),true,(489099/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 402, 385],⟨areaIndex (1,5,8),true,(68337/200000)⟩⟩, .regular ⟨.polynomial 37,[400, 8, 387],⟨areaIndex (2,4,9),true,(352521/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[413, 44, 411, 403, 23],⟨areaIndex (1,2,4),true,(23083/200000)⟩⟩, .regular ⟨.polynomial 7,[26, 404, 420, 0, 385],⟨areaIndex (0,2,4),true,(234363/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(234363/1000000)⟩, ⟨areaIndex (1,2,4),true,(23083/200000)⟩, ⟨areaIndex (2,4,9),true,(352521/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(68337/200000)⟩, ⟨areaIndex (1,3,5),true,(489099/1000000)⟩, ⟨areaIndex (0,3,5),true,(309017/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(88247/250000)⟩, ⟨areaIndex (1,5,7),true,(31137/200000)⟩, ⟨areaIndex (0,1,7),true,(41747/250000)⟩,
   ⟨areaIndex (2,3,8),false,(9311/20000)⟩, ⟨areaIndex (1,3,8),false,(486309/1000000)⟩, ⟨areaIndex (2,7,9),true,(166521/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 8,[27, 29, 417, 409, 387],⟨areaIndex (1,4,5),true,(28859/200000)⟩⟩, .regular ⟨.polynomial 10,[1, 30, 418, 406, 388],⟨areaIndex (2,4,5),true,(161767/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[389, 352, 2, 31, 407],⟨areaIndex (0,4,5),false,(10777/40000)⟩⟩, .regular ⟨.polynomial 48,[389, 353, 4, 32, 408],⟨areaIndex (1,4,5),false,(342689/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[35, 397, 7, 400, 14],⟨areaIndex (4,5,8),true,(124691/1000000)⟩⟩, .regular ⟨.polynomial 15,[420, 44, 410, 13, 6, 424, 391],⟨areaIndex (0,2,7),true,(6609/40000)⟩⟩,
   .regular ⟨.polynomial 41,[415, 422, 402, 14, 37, 425, 19],⟨areaIndex (1,3,8),true,(133367/500000)⟩⟩, .regular ⟨.polynomial 16,[412, 423, 403, 1, 37, 426, 20],⟨areaIndex (2,3,8),true,(51877/200000)⟩⟩,
   .regular ⟨.polynomial 16,[413, 424, 404, 2, 38, 427, 17],⟨areaIndex (0,4,7),true,(227541/1000000)⟩⟩, .regular ⟨.polynomial 19,[430, 415, 405, 17, 427, 46, 390],⟨areaIndex (1,3,7),true,(60161/250000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 404, 413, 14, 32, 39, 35],⟨areaIndex (1,4,7),true,(15567/125000)⟩⟩, .regular ⟨.polynomial 42,[440, 401, 421, 2, 46, 414, 23],⟨areaIndex (0,2,9),true,(146669/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(146669/1000000)⟩, ⟨areaIndex (1,4,7),true,(15567/125000)⟩, ⟨areaIndex (1,3,7),true,(60161/250000)⟩,
   ⟨areaIndex (0,4,7),true,(227541/1000000)⟩, ⟨areaIndex (2,3,8),true,(51877/200000)⟩, ⟨areaIndex (1,3,8),true,(133367/500000)⟩,
   ⟨areaIndex (0,2,7),true,(6609/40000)⟩, ⟨areaIndex (4,5,8),true,(124691/1000000)⟩, ⟨areaIndex (1,4,5),false,(342689/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(10777/40000)⟩, ⟨areaIndex (2,4,5),true,(161767/1000000)⟩, ⟨areaIndex (1,4,5),true,(28859/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 23,[441, 400, 422, 428, 0, 418, 30],⟨areaIndex (0,1,9),true,(7377/50000)⟩⟩, .regular ⟨.polynomial 44,[428, 404, 418, 419, 14, 405, 399],⟨areaIndex (2,7,8),true,(93839/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[46, 435, 400],⟨areaIndex (0,1,3),false,(720069/1000000)⟩⟩, .regular ⟨.polynomial 49,[41, 432, 11],⟨areaIndex (0,1,4),false,(103859/200000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 422, 407],⟨areaIndex (1,4,8),true,(38817/125000)⟩⟩, .regular ⟨.polynomial 45,[420, 3, 408],⟨areaIndex (2,4,8),true,(279839/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[414, 411, 13],⟨areaIndex (3,4,5),true,(310691/1000000)⟩⟩, .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 39] ⟨areaIndex (0,1,4),true,(186677/1000000)⟩,
   .regular ⟨.polynomial 47,[17],⟨areaIndex (0,1,5),false,(10777/40000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(689309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20],⟨areaIndex (2,3,4),false,(838233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[44, 429, 439, 31, 444, 432, 419],⟨areaIndex (3,4,7),true,(71781/250000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71781/250000)⟩, ⟨areaIndex (2,3,4),false,(838233/1000000)⟩, ⟨areaIndex (2,3,5),false,(689309/1000000)⟩,
   ⟨areaIndex (0,1,5),false,(10777/40000)⟩, ⟨areaIndex (0,1,4),true,(186677/1000000)⟩, ⟨areaIndex (3,4,5),true,(310691/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(279839/1000000)⟩, ⟨areaIndex (1,4,8),true,(38817/125000)⟩, ⟨areaIndex (0,1,4),false,(103859/200000)⟩,
   ⟨areaIndex (0,1,3),false,(720069/1000000)⟩, ⟨areaIndex (2,7,8),true,(93839/1000000)⟩, ⟨areaIndex (0,1,9),true,(7377/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[411, 0, 15, 443, 453, 439, 25],⟨areaIndex (1,2,7),true,(19091/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[412, 421, 39, 443, 10, 9],⟨areaIndex (0,1,8),false,(575197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[413, 422, 40, 444, 6, 412],⟨areaIndex (1,4,8),false,(481977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[414, 423, 41, 445, 27, 4],⟨areaIndex (2,4,8),false,(445233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[415, 424, 42, 446, 16, 432, 30],⟨areaIndex (2,8,9),true,(184173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[44, 421, 445, 448, 446, 10, 24],⟨areaIndex (4,5,7),true,(145077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[416, 6, 19, 20, 456, 35, 447],⟨areaIndex (0,5,7),true,(3077/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[417, 427, 14, 24, 11, 452],⟨areaIndex (0,4,8),true,(8137/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[5, 423, 438, 21, 16, 413],⟨areaIndex (0,4,7),false,(408141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,1,4, false⟩,[6, 424, 439, 22, 6],⟨areaIndex (1,4,7),false,(295977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,9, false⟩,[7, 425, 440, 23, 444, 36, 5],⟨areaIndex (2,7,9),true,(166633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[12, 431, 17, 27, 450, 421],⟨areaIndex (1,3,8),false,(121557/250000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(121557/250000)⟩, ⟨areaIndex (2,7,9),true,(166633/1000000)⟩, ⟨areaIndex (1,4,7),false,(295977/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(408141/1000000)⟩, ⟨areaIndex (0,4,8),true,(8137/31250)⟩, ⟨areaIndex (0,5,7),true,(3077/25000)⟩,
   ⟨areaIndex (4,5,7),true,(145077/1000000)⟩, ⟨areaIndex (2,8,9),true,(184173/1000000)⟩, ⟨areaIndex (2,4,8),false,(445233/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(481977/1000000)⟩, ⟨areaIndex (0,1,8),false,(575197/1000000)⟩, ⟨areaIndex (1,2,7),true,(19091/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[13, 432, 18, 28, 13],⟨areaIndex (2,3,8),false,(232697/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,1, false⟩,[9, 428, 23, 440, 466, 17, 43],⟨areaIndex (0,1,7),true,(167049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,5, true⟩,[10, 429, 24, 441, 451, 37, 41],⟨areaIndex (1,5,7),true,(38939/250000)⟩⟩, .regular ⟨.polynomial 33,[1, 455, 445],⟨areaIndex (0,1,8),true,(353049/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[459, 9, 434],⟨areaIndex (0,3,5),true,(7727/25000)⟩⟩, .regular ⟨.polynomial 35,[31, 2, 435],⟨areaIndex (1,3,5),true,(2447/5000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 448, 431],⟨areaIndex (1,5,8),true,(85439/250000)⟩⟩, .regular ⟨.polynomial 37,[446, 8, 433],⟨areaIndex (2,4,9),true,(352633/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[459, 42, 457, 449, 22],⟨areaIndex (1,2,4),true,(57729/500000)⟩⟩, .regular ⟨.polynomial 52,[468, 440, 466, 449, 22],⟨areaIndex (0,3,9),true,(6407/62500)⟩⟩,
   .regular ⟨.polynomial 8,[26, 27, 463, 455, 433],⟨areaIndex (1,4,5),true,(4511/31250)⟩⟩, .regular ⟨.polynomial 10,[434, 397, 464, 452, 28],⟨areaIndex (0,2,4),false,(314173/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,2,4),false,(314173/500000)⟩, ⟨areaIndex (1,4,5),true,(4511/31250)⟩, ⟨areaIndex (0,3,9),true,(6407/62500)⟩,
   ⟨areaIndex (1,2,4),true,(57729/500000)⟩, ⟨areaIndex (2,4,9),true,(352633/1000000)⟩, ⟨areaIndex (1,5,8),true,(85439/250000)⟩,
   ⟨areaIndex (1,3,5),true,(2447/5000)⟩, ⟨areaIndex (0,3,5),true,(7727/25000)⟩, ⟨areaIndex (0,1,8),true,(353049/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(38939/250000)⟩, ⟨areaIndex (0,1,7),true,(167049/1000000)⟩, ⟨areaIndex (2,3,8),false,(232697/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 48,[434, 398, 3, 29, 453],⟨areaIndex (1,4,5),false,(342647/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 399, 2, 452, 19],⟨areaIndex (1,2,4),false,(531747/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[33, 443, 7, 446, 14],⟨areaIndex (4,5,8),true,(62381/500000)⟩⟩, .regular ⟨.polynomial 15,[466, 42, 456, 13, 6, 470, 437],⟨areaIndex (0,2,7),true,(33059/200000)⟩⟩,
   .regular ⟨.polynomial 41,[461, 468, 448, 14, 35, 471, 19],⟨areaIndex (1,3,8),true,(3337/12500)⟩⟩, .regular ⟨.polynomial 16,[458, 469, 449, 1, 35, 472, 20],⟨areaIndex (2,3,8),true,(51913/200000)⟩⟩,
   .regular ⟨.polynomial 16,[459, 470, 450, 2, 36, 473, 17],⟨areaIndex (0,4,7),true,(227633/1000000)⟩⟩, .regular ⟨.polynomial 19,[476, 461, 451, 17, 473, 44, 436],⟨areaIndex (1,3,7),true,(240769/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 450, 459, 14, 31, 37, 34],⟨areaIndex (1,4,7),true,(12463/100000)⟩⟩, .regular ⟨.polynomial 42,[486, 447, 467, 2, 44, 460, 23],⟨areaIndex (0,2,9),true,(73553/500000)⟩⟩,
   .regular ⟨.polynomial 49,[37, 475, 9],⟨areaIndex (0,1,4),false,(16221/31250)⟩⟩, .regular ⟨.polynomial 26,[2, 465, 450],⟨areaIndex (1,4,8),true,(31063/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(31063/100000)⟩, ⟨areaIndex (0,1,4),false,(16221/31250)⟩, ⟨areaIndex (0,2,9),true,(73553/500000)⟩,
   ⟨areaIndex (1,4,7),true,(12463/100000)⟩, ⟨areaIndex (1,3,7),true,(240769/1000000)⟩, ⟨areaIndex (0,4,7),true,(227633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(51913/200000)⟩, ⟨areaIndex (1,3,8),true,(3337/12500)⟩, ⟨areaIndex (0,2,7),true,(33059/200000)⟩,
   ⟨areaIndex (4,5,8),true,(62381/500000)⟩, ⟨areaIndex (1,2,4),false,(531747/1000000)⟩, ⟨areaIndex (1,4,5),false,(342647/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 29,[456, 453, 9],⟨areaIndex (3,4,5),true,(155381/500000)⟩⟩, .support 54 ⟨areaIndex (0,3,5), areaIndex (2,3,5), areaIndex (0,2,5), (1023/1000)⟩ [20, 39] ⟨areaIndex (0,2,5),true,(50409/500000)⟩,
   .support 30 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [22, 35] ⟨areaIndex (0,1,4),true,(186713/1000000)⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (2,3,5),false,(344619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,1,4, false⟩,[38, 470, 480, 26, 1, 37],⟨areaIndex (1,4,7),false,(295933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[39, 471, 481, 27, 486, 474, 461],⟨areaIndex (3,4,7),true,(287343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[453, 0, 11, 485, 495, 481, 21],⟨areaIndex (1,2,7),true,(4773/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[454, 463, 35, 485, 4, 453],⟨areaIndex (1,4,8),false,(240987/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[455, 464, 36, 486, 6, 4, 418],⟨areaIndex (2,5,8),false,(47673/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[456, 465, 37, 487, 11, 473, 25],⟨areaIndex (2,8,9),true,(92129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[456, 4, 13, 14, 496, 29, 487],⟨areaIndex (0,5,7),true,(123111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[457, 467, 11, 18, 8, 492],⟨areaIndex (0,4,8),true,(260461/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(260461/1000000)⟩, ⟨areaIndex (0,5,7),true,(123111/1000000)⟩, ⟨areaIndex (2,8,9),true,(92129/500000)⟩,
   ⟨areaIndex (2,5,8),false,(47673/100000)⟩, ⟨areaIndex (1,4,8),false,(240987/500000)⟩, ⟨areaIndex (1,2,7),true,(4773/50000)⟩,
   ⟨areaIndex (3,4,7),true,(287343/1000000)⟩, ⟨areaIndex (1,4,7),false,(295933/1000000)⟩, ⟨areaIndex (2,3,5),false,(344619/500000)⟩,
   ⟨areaIndex (0,1,4),true,(186713/1000000)⟩, ⟨areaIndex (0,2,5),true,(50409/500000)⟩, ⟨areaIndex (3,4,5),true,(155381/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[458, 468, 12, 19, 498, 31, 489],⟨areaIndex (0,5,8),true,(3361/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,0,4, false⟩,[5, 464, 479, 16, 14, 454],⟨areaIndex (0,4,7),false,(408009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,2,3, false⟩,[6, 465, 480, 17, 489, 479, 20],⟨areaIndex (2,3,7),true,(252037/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(252037/1000000)⟩, ⟨areaIndex (0,4,7),false,(408009/1000000)⟩, ⟨areaIndex (0,5,8),true,(3361/20000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(186713/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(353049/1000000)⟩, ⟨areaIndex (0,2,4),false,(314173/500000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),true,(7727/25000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩,
   ⟨areaIndex (0,3,9),true,(6407/62500)⟩, ⟨areaIndex (0,4,7),true,(227633/1000000)⟩, ⟨areaIndex (0,4,7),false,(408009/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(260461/1000000)⟩, ⟨areaIndex (0,5,7),true,(123111/1000000)⟩, ⟨areaIndex (0,5,8),true,(3361/20000)⟩,
   ⟨areaIndex (1,2,4),false,(531747/1000000)⟩, ⟨areaIndex (1,2,7),true,(4773/50000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(240769/1000000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(295933/1000000)⟩, ⟨areaIndex (1,4,8),true,(31063/100000)⟩, ⟨areaIndex (1,4,8),false,(240987/500000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(252037/1000000)⟩, ⟨areaIndex (2,3,8),true,(51913/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),false,(47673/100000)⟩, ⟨areaIndex (2,8,9),true,(92129/500000)⟩, ⟨areaIndex (3,4,5),true,(155381/500000)⟩,
   ⟨areaIndex (3,4,7),true,(287343/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RpmpmpStage0
