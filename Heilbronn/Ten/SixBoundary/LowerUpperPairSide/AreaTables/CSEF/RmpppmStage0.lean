module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmStage0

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
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(440094394341/500000000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(19580844907/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (869571287/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (377188576001/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (19580844907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 8

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 8 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 3 5 1 4 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 4 7 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 1 2 3 4

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 8 2 3 4 5

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (1,7,8,9)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (2,3,7,8)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (3,4,7,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,4) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,3,5) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,8,9) 7

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 3 5 2 4 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32]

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
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 29, 13],⟨areaIndex (1,3,8),false,(708341/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 25, 21],⟨areaIndex (3,4,7),false,(170893/250000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 21, 15],⟨areaIndex (2,3,8),false,(170893/250000)⟩⟩, .regular ⟨.polynomial 3,[3, 27, 21],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 37, 49, 40, 8],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩, .regular ⟨.polynomial 5,[31, 22, 29, 24, 2],⟨areaIndex (2,4,7),true,(107071/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 20, 37, 32, 8],⟨areaIndex (2,3,7),true,(101179/1000000)⟩⟩, .regular ⟨.polynomial 7,[33, 19, 30, 22, 7],⟨areaIndex (3,4,8),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 16, 2, 0, 6],⟨areaIndex (2,4,8),true,(1091/10000)⟩⟩, .regular ⟨.polynomial 9,[30, 39, 18, 45, 0, 41, 11],⟨areaIndex (2,5,8),true,(31823/250000)⟩⟩,
   .regular ⟨.polynomial 10,[18, 46, 27, 43, 1, 41, 9],⟨areaIndex (2,4,7),true,(118539/1000000)⟩⟩, .regular ⟨.polynomial 11,[17, 47, 28, 43, 1, 42, 10],⟨areaIndex (2,5,7),true,(120039/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(120039/1000000)⟩, ⟨areaIndex (2,4,7),true,(118539/1000000)⟩, ⟨areaIndex (2,5,8),true,(31823/250000)⟩,
   ⟨areaIndex (2,4,8),true,(1091/10000)⟩, ⟨areaIndex (3,4,8),true,(93731/1000000)⟩, ⟨areaIndex (2,3,7),true,(101179/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(107071/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩,
   ⟨areaIndex (2,3,8),false,(170893/250000)⟩, ⟨areaIndex (3,4,7),false,(170893/250000)⟩, ⟨areaIndex (1,3,8),false,(708341/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 29, 26, 47, 43, 3, 9],⟨areaIndex (1,4,7),true,(7407/50000)⟩⟩, .regular ⟨.polynomial 13,[0, 25, 21, 45, 41, 28, 9],⟨areaIndex (1,4,8),true,(55791/500000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 22, 26, 3, 37, 24, 12],⟨areaIndex (2,5,8),true,(148503/1000000)⟩⟩, .regular ⟨.polynomial 15,[51, 23, 48, 32, 10, 26, 16],⟨areaIndex (1,7,8),true,(3821/40000)⟩⟩,
   .regular ⟨.polynomial 16,[31, 33, 37, 27, 41, 24, 17],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 3, 9],⟨areaIndex (1,3,8),false,(172257/250000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 2, 29],⟨areaIndex (1,3,8),true,(11261/40000)⟩⟩, .regular ⟨.polynomial 19,[3, 46, 24],⟨areaIndex (1,8,9),true,(11261/40000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 37, 31],⟨areaIndex (2,3,8),true,(287179/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 32, 29],⟨areaIndex (3,4,7),true,(279731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[26, 30, 61, 62, 69, 18, 57],⟨areaIndex (1,2,7),true,(93677/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(93677/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(279731/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(287179/1000000)⟩, ⟨areaIndex (1,8,9),true,(11261/40000)⟩, ⟨areaIndex (1,3,8),true,(11261/40000)⟩,
   ⟨areaIndex (1,3,8),false,(172257/250000)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩, ⟨areaIndex (1,7,8),true,(3821/40000)⟩,
   ⟨areaIndex (2,5,8),true,(148503/1000000)⟩, ⟨areaIndex (1,4,8),true,(55791/500000)⟩, ⟨areaIndex (1,4,7),true,(7407/50000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[26, 2, 11, 55, 68, 67, 64],⟨areaIndex (0,5,7),true,(123809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[27, 3, 12, 56, 61, 51],⟨areaIndex (2,3,7),true,(20251/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 37, 10, 57, 60, 48, 42],⟨areaIndex (2,7,9),true,(14763/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[28, 5, 16, 1, 28],⟨areaIndex (3,4,7),false,(324889/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[29, 6, 17, 2, 5, 43],⟨areaIndex (3,5,7),false,(666917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 41, 14, 8, 6],⟨areaIndex (2,3,8),false,(665497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[7, 42, 15, 9, 56, 45],⟨areaIndex (3,4,8),true,(50303/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[1, 42, 48, 5, 26, 64, 17],⟨areaIndex (1,4,7),true,(92651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[4, 40, 43, 1, 75, 72, 7],⟨areaIndex (0,5,8),true,(124391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,4, true⟩,[5, 41, 44, 2, 66, 1],⟨areaIndex (1,4,8),true,(32247/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[6, 42, 45, 3, 60, 23],⟨areaIndex (2,4,8),true,(58841/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[7, 43, 46, 4, 60, 56, 23],⟨areaIndex (2,5,8),true,(48023/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(48023/250000)⟩, ⟨areaIndex (2,4,8),true,(58841/500000)⟩, ⟨areaIndex (1,4,8),true,(32247/250000)⟩,
   ⟨areaIndex (0,5,8),true,(124391/1000000)⟩, ⟨areaIndex (1,4,7),true,(92651/500000)⟩, ⟨areaIndex (3,4,8),true,(50303/500000)⟩,
   ⟨areaIndex (2,3,8),false,(665497/1000000)⟩, ⟨areaIndex (3,5,7),false,(666917/1000000)⟩, ⟨areaIndex (3,4,7),false,(324889/500000)⟩,
   ⟨areaIndex (2,7,9),true,(14763/125000)⟩, ⟨areaIndex (2,3,7),true,(20251/200000)⟩, ⟨areaIndex (0,5,7),true,(123809/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[20, 19],⟨areaIndex (1,3,5),true,(174461/250000)⟩⟩, .regular ⟨.polynomial 24,[54, 20],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 5, 50],⟨areaIndex (0,3,5),true,(310391/1000000)⟩⟩, .regular ⟨.polynomial 26,[41, 70, 7],⟨areaIndex (3,4,7),false,(616039/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[42, 6, 9],⟨areaIndex (1,3,8),false,(664747/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 5, 53],⟨areaIndex (2,3,8),false,(155477/250000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 59, 53],⟨areaIndex (2,3,8),true,(57451/200000)⟩⟩, .regular ⟨.polynomial 29,[60, 16, 48],⟨areaIndex (2,8,9),true,(38013/125000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 55, 52],⟨areaIndex (3,4,7),true,(143303/500000)⟩⟩, .regular ⟨.polynomial 5,[71, 62, 19, 10, 3],⟨areaIndex (2,4,7),true,(6147/50000)⟩⟩,
   .regular ⟨.polynomial 6,[82, 1, 77, 72, 48],⟨areaIndex (2,3,7),true,(10197/100000)⟩⟩, .regular ⟨.polynomial 7,[73, 59, 4, 62, 24],⟨areaIndex (3,4,8),true,(100613/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(100613/1000000)⟩, ⟨areaIndex (2,3,7),true,(10197/100000)⟩, ⟨areaIndex (2,4,7),true,(6147/50000)⟩,
   ⟨areaIndex (3,4,7),true,(143303/500000)⟩, ⟨areaIndex (2,8,9),true,(38013/125000)⟩, ⟨areaIndex (2,3,8),true,(57451/200000)⟩,
   ⟨areaIndex (2,3,8),false,(155477/250000)⟩, ⟨areaIndex (1,3,8),false,(664747/1000000)⟩, ⟨areaIndex (3,4,7),false,(616039/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(310391/1000000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩, ⟨areaIndex (1,3,5),true,(174461/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 8,[74, 56, 2, 0, 8],⟨areaIndex (2,4,8),true,(7803/62500)⟩⟩, .regular ⟨.polynomial 10,[57, 85, 66, 82, 0, 80, 8],⟨areaIndex (2,4,7),true,(32129/250000)⟩⟩,
   .regular ⟨.polynomial 11,[33, 86, 67, 13, 14, 81, 9],⟨areaIndex (2,5,7),true,(6893/50000)⟩⟩, .regular ⟨.polynomial 13,[19, 63, 59, 14, 35, 66, 22],⟨areaIndex (1,4,8),true,(136473/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 64, 60, 14, 69, 67, 23],⟨areaIndex (2,4,8),true,(2557/20000)⟩⟩, .regular ⟨.polynomial 16,[68, 70, 74, 64, 15, 61, 54],⟨areaIndex (5,7,8),true,(9561/100000)⟩⟩,
   .regular ⟨.polynomial 17,[56, 2, 6],⟨areaIndex (1,3,8),false,(131451/200000)⟩⟩, .regular ⟨.polynomial 20,[8, 72, 66],⟨areaIndex (2,3,8),true,(28797/100000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 67, 64],⟨areaIndex (3,4,7),true,(286613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[59, 0, 25, 88, 101, 18, 97],⟨areaIndex (0,5,7),true,(69021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[60, 1, 26, 89, 94, 84],⟨areaIndex (2,3,7),true,(101971/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 70, 43, 90, 93, 81, 15],⟨areaIndex (2,7,9),true,(12287/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12287/100000)⟩, ⟨areaIndex (2,3,7),true,(101971/1000000)⟩, ⟨areaIndex (0,5,7),true,(69021/500000)⟩,
   ⟨areaIndex (3,4,7),true,(286613/1000000)⟩, ⟨areaIndex (2,3,8),true,(28797/100000)⟩, ⟨areaIndex (1,3,8),false,(131451/200000)⟩,
   ⟨areaIndex (5,7,8),true,(9561/100000)⟩, ⟨areaIndex (2,4,8),true,(2557/20000)⟩, ⟨areaIndex (1,4,8),true,(136473/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6893/50000)⟩, ⟨areaIndex (2,4,7),true,(32129/250000)⟩, ⟨areaIndex (2,4,8),true,(7803/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[61, 3, 10, 1, 37, 75],⟨areaIndex (3,5,7),false,(655687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[62, 13, 8, 5, 97, 63],⟨areaIndex (1,3,8),false,(64861/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[39, 74, 26, 6, 88, 77],⟨areaIndex (3,4,8),true,(100687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[21, 74, 80, 4, 58, 96, 11],⟨areaIndex (1,4,7),true,(195417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[24, 72, 75, 1, 25, 104, 6],⟨areaIndex (0,5,8),true,(6659/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[25, 73, 76, 2, 27, 86, 14],⟨areaIndex (2,5,8),true,(199939/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[50, 12],⟨areaIndex (1,3,5),true,(139597/200000)⟩⟩, .regular ⟨.polynomial 24,[84, 13],⟨areaIndex (2,3,5),true,(34773/50000)⟩⟩,
   .regular ⟨.polynomial 25,[110, 3, 80],⟨areaIndex (0,3,5),true,(15959/50000)⟩⟩, .regular ⟨.polynomial 26,[71, 100, 5],⟨areaIndex (3,4,7),false,(151481/250000)⟩⟩,
   .regular ⟨.polynomial 0,[72, 51, 7],⟨areaIndex (1,4,8),false,(512129/1000000)⟩⟩, .regular ⟨.polynomial 27,[48, 5, 83],⟨areaIndex (2,3,8),false,(614061/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(614061/1000000)⟩, ⟨areaIndex (1,4,8),false,(512129/1000000)⟩, ⟨areaIndex (3,4,7),false,(151481/250000)⟩,
   ⟨areaIndex (0,3,5),true,(15959/50000)⟩, ⟨areaIndex (2,3,5),true,(34773/50000)⟩, ⟨areaIndex (1,3,5),true,(139597/200000)⟩,
   ⟨areaIndex (2,5,8),true,(199939/1000000)⟩, ⟨areaIndex (0,5,8),true,(6659/50000)⟩, ⟨areaIndex (1,4,7),true,(195417/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(100687/1000000)⟩, ⟨areaIndex (1,3,8),false,(64861/100000)⟩, ⟨areaIndex (3,5,7),false,(655687/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 29,[89, 12, 77],⟨areaIndex (2,8,9),true,(30887/100000)⟩⟩, .regular ⟨.polynomial 30,[10, 84, 81],⟨areaIndex (3,4,7),true,(286687/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[110, 0, 105, 100, 76],⟨areaIndex (2,3,7),true,(50989/500000)⟩⟩, .regular ⟨.polynomial 8,[101, 83, 25, 12, 5],⟨areaIndex (2,4,8),true,(127873/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[84, 112, 93, 109, 0, 107, 14],⟨areaIndex (2,4,7),true,(33037/250000)⟩⟩, .regular ⟨.polynomial 11,[23, 113, 94, 10, 11, 108, 15],⟨areaIndex (2,5,7),true,(17807/125000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 90, 86, 11, 62, 93, 17],⟨areaIndex (1,4,8),true,(28053/200000)⟩⟩, .regular ⟨.polynomial 31,[2, 91, 87, 11, 96, 94, 18],⟨areaIndex (2,4,8),true,(5223/40000)⟩⟩,
   .regular ⟨.polynomial 16,[95, 97, 101, 91, 12, 88, 81],⟨areaIndex (5,7,8),true,(153/1600)⟩⟩, .regular ⟨.polynomial 32,[83, 112, 7],⟨areaIndex (1,4,7),false,(257327/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7, 99, 93],⟨areaIndex (2,3,8),true,(143989/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[85, 9, 19, 114, 127, 14, 123],⟨areaIndex (0,5,7),true,(142421/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(142421/1000000)⟩, ⟨areaIndex (2,3,8),true,(143989/500000)⟩, ⟨areaIndex (1,4,7),false,(257327/500000)⟩,
   ⟨areaIndex (5,7,8),true,(153/1600)⟩, ⟨areaIndex (2,4,8),true,(5223/40000)⟩, ⟨areaIndex (1,4,8),true,(28053/200000)⟩,
   ⟨areaIndex (2,5,7),true,(17807/125000)⟩, ⟨areaIndex (2,4,7),true,(33037/250000)⟩, ⟨areaIndex (2,4,8),true,(127873/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(50989/500000)⟩, ⟨areaIndex (3,4,7),true,(286687/1000000)⟩, ⟨areaIndex (2,8,9),true,(30887/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[22, 95, 68, 115, 118, 106, 11],⟨areaIndex (2,7,9),true,(7747/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[86, 11, 8, 10, 62, 100],⟨areaIndex (3,5,7),false,(651891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[87, 23, 6, 3, 122, 88],⟨areaIndex (1,3,8),false,(161431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[15, 98, 104, 12, 82, 120, 8],⟨areaIndex (1,4,7),true,(98637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[18, 96, 99, 25, 19, 128, 4],⟨areaIndex (0,5,8),true,(135927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[19, 97, 100, 26, 21, 110, 11],⟨areaIndex (2,5,8),true,(101149/500000)⟩⟩,
   .regular ⟨.polynomial 23,[74, 9],⟨areaIndex (1,3,5),true,(349/500)⟩⟩, .regular ⟨.polynomial 24,[108, 10],⟨areaIndex (2,3,5),true,(27819/40000)⟩⟩,
   .regular ⟨.polynomial 25,[134, 3, 104],⟨areaIndex (0,3,5),true,(321927/1000000)⟩⟩, .regular ⟨.polynomial 26,[95, 124, 5],⟨areaIndex (3,4,7),false,(604067/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[71, 4, 106],⟨areaIndex (2,3,8),false,(305851/500000)⟩⟩, .regular ⟨.polynomial 29,[112, 10, 100],⟨areaIndex (2,8,9),true,(4843/15625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(4843/15625)⟩, ⟨areaIndex (2,3,8),false,(305851/500000)⟩, ⟨areaIndex (3,4,7),false,(604067/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(321927/1000000)⟩, ⟨areaIndex (2,3,5),true,(27819/40000)⟩, ⟨areaIndex (1,3,5),true,(349/500)⟩,
   ⟨areaIndex (2,5,8),true,(101149/500000)⟩, ⟨areaIndex (0,5,8),true,(135927/1000000)⟩, ⟨areaIndex (1,4,7),true,(98637/500000)⟩,
   ⟨areaIndex (1,3,8),false,(161431/250000)⟩, ⟨areaIndex (3,5,7),false,(651891/1000000)⟩, ⟨areaIndex (2,7,9),true,(7747/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 10,[104, 132, 113, 129, 16, 127, 9],⟨areaIndex (2,4,7),true,(133127/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 133, 114, 6, 7, 128, 10],⟨areaIndex (2,5,7),true,(143437/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 110, 106, 7, 82, 113, 12],⟨areaIndex (1,4,8),true,(141349/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 111, 107, 7, 116, 114, 13],⟨areaIndex (2,4,8),true,(131477/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[115, 117, 121, 111, 8, 108, 101],⟨areaIndex (5,7,8),true,(47813/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[103, 27, 13, 132, 145, 8, 141],⟨areaIndex (0,5,7),true,(17937/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 113, 86, 133, 136, 124, 6],⟨areaIndex (2,7,9),true,(62123/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[104, 29, 6, 28, 80, 118],⟨areaIndex (3,5,7),false,(650869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[105, 41, 4, 21, 140, 106],⟨areaIndex (1,3,8),false,(161199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[10, 116, 122, 30, 100, 138, 6],⟨areaIndex (1,4,7),true,(197833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 114, 117, 43, 13, 146, 4],⟨areaIndex (0,5,8),true,(136661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[13, 115, 118, 44, 15, 128, 9],⟨areaIndex (2,5,8),true,(202761/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(202761/1000000)⟩, ⟨areaIndex (0,5,8),true,(136661/1000000)⟩, ⟨areaIndex (1,4,7),true,(197833/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(161199/250000)⟩, ⟨areaIndex (3,5,7),false,(650869/1000000)⟩, ⟨areaIndex (2,7,9),true,(62123/500000)⟩,
   ⟨areaIndex (0,5,7),true,(17937/125000)⟩, ⟨areaIndex (5,7,8),true,(47813/500000)⟩, ⟨areaIndex (2,4,8),true,(131477/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(141349/1000000)⟩, ⟨areaIndex (2,5,7),true,(143437/1000000)⟩, ⟨areaIndex (2,4,7),true,(133127/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[92, 7],⟨areaIndex (1,3,5),true,(698001/1000000)⟩⟩, .regular ⟨.polynomial 24,[126, 8],⟨areaIndex (2,3,5),true,(173869/250000)⟩⟩,
   .regular ⟨.polynomial 25,[152, 3, 122],⟨areaIndex (0,3,5),true,(322661/1000000)⟩⟩, .regular ⟨.polynomial 26,[113, 142, 5],⟨areaIndex (3,4,7),false,(150877/250000)⟩⟩,
   .regular ⟨.polynomial 27,[89, 4, 124],⟨areaIndex (2,3,8),false,(611239/1000000)⟩⟩, .regular ⟨.polynomial 29,[130, 10, 118],⟨areaIndex (2,8,9),true,(155123/500000)⟩⟩,
   .regular ⟨.polynomial 10,[122, 150, 131, 147, 14, 145, 9],⟨areaIndex (2,4,7),true,(133449/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 151, 132, 6, 7, 146, 10],⟨areaIndex (2,5,7),true,(14371/100000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 128, 124, 7, 100, 131, 12],⟨areaIndex (1,4,8),true,(141651/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 129, 125, 7, 134, 132, 13],⟨areaIndex (2,4,8),true,(13173/100000)⟩⟩,
   .regular ⟨.polynomial 16,[133, 135, 139, 129, 8, 126, 119],⟨areaIndex (5,7,8),true,(95627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[121, 45, 13, 150, 163, 8, 159],⟨areaIndex (0,5,7),true,(71901/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(71901/500000)⟩, ⟨areaIndex (5,7,8),true,(95627/1000000)⟩, ⟨areaIndex (2,4,8),true,(13173/100000)⟩,
   ⟨areaIndex (1,4,8),true,(141651/1000000)⟩, ⟨areaIndex (2,5,7),true,(14371/100000)⟩, ⟨areaIndex (2,4,7),true,(133449/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(155123/500000)⟩, ⟨areaIndex (2,3,8),false,(611239/1000000)⟩, ⟨areaIndex (3,4,7),false,(150877/250000)⟩,
   ⟨areaIndex (0,3,5),true,(322661/1000000)⟩, ⟨areaIndex (2,3,5),true,(173869/250000)⟩, ⟨areaIndex (1,3,5),true,(698001/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 131, 104, 151, 154, 142, 6],⟨areaIndex (2,7,9),true,(124333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[122, 47, 6, 46, 98, 136],⟨areaIndex (3,5,7),false,(325267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[123, 59, 4, 39, 158, 124],⟨areaIndex (1,3,8),false,(80567/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[10, 134, 140, 48, 118, 156, 6],⟨areaIndex (1,4,7),true,(197957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[12, 132, 135, 61, 13, 164, 4],⟨areaIndex (0,5,8),true,(68433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[13, 133, 136, 62, 161, 120, 101],⟨areaIndex (1,2,8),true,(94101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[14, 134, 137, 63, 16, 147, 10],⟨areaIndex (2,5,8),true,(202897/1000000)⟩⟩, .regular ⟨.polynomial 23,[111, 8],⟨areaIndex (1,3,5),true,(349001/500000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 9],⟨areaIndex (2,3,5),true,(695477/1000000)⟩⟩, .regular ⟨.polynomial 25,[171, 4, 141],⟨areaIndex (0,3,5),true,(161433/500000)⟩⟩,
   .regular ⟨.polynomial 26,[132, 161, 6],⟨areaIndex (3,4,7),false,(75423/125000)⟩⟩, .regular ⟨.polynomial 27,[108, 4, 143],⟨areaIndex (2,3,8),false,(611103/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(611103/1000000)⟩, ⟨areaIndex (3,4,7),false,(75423/125000)⟩, ⟨areaIndex (0,3,5),true,(161433/500000)⟩,
   ⟨areaIndex (2,3,5),true,(695477/1000000)⟩, ⟨areaIndex (1,3,5),true,(349001/500000)⟩, ⟨areaIndex (2,5,8),true,(202897/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(94101/1000000)⟩, ⟨areaIndex (0,5,8),true,(68433/500000)⟩, ⟨areaIndex (1,4,7),true,(197957/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(80567/125000)⟩, ⟨areaIndex (3,5,7),false,(325267/500000)⟩, ⟨areaIndex (2,7,9),true,(124333/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[149, 11, 137],⟨areaIndex (2,8,9),true,(310333/1000000)⟩⟩, .regular ⟨.polynomial 10,[141, 169, 150, 166, 15, 164, 10],⟨areaIndex (2,4,7),true,(133539/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 170, 151, 6, 7, 165, 11],⟨areaIndex (2,5,7),true,(35947/250000)⟩⟩, .regular ⟨.polynomial 13,[11, 147, 143, 7, 119, 150, 13],⟨areaIndex (1,4,8),true,(70871/500000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 148, 144, 7, 153, 151, 14],⟨areaIndex (2,4,8),true,(13181/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[139, 63, 13, 168, 181, 7, 177],⟨areaIndex (0,5,7),true,(143879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[15, 149, 122, 169, 172, 160, 5],⟨areaIndex (2,7,9),true,(62179/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[140, 65, 5, 64, 116, 154],⟨areaIndex (3,5,7),false,(16261/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[141, 77, 3, 57, 176, 142],⟨areaIndex (1,3,8),false,(644453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 152, 158, 66, 136, 174, 5],⟨areaIndex (1,4,7),true,(39599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 150, 153, 79, 12, 182, 4],⟨areaIndex (0,5,8),true,(136919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 151, 154, 80, 14, 164, 8],⟨areaIndex (2,5,8),true,(20293/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(20293/100000)⟩, ⟨areaIndex (0,5,8),true,(136919/1000000)⟩, ⟨areaIndex (1,4,7),true,(39599/200000)⟩,
   ⟨areaIndex (1,3,8),false,(644453/1000000)⟩, ⟨areaIndex (3,5,7),false,(16261/25000)⟩, ⟨areaIndex (2,7,9),true,(62179/500000)⟩,
   ⟨areaIndex (0,5,7),true,(143879/1000000)⟩, ⟨areaIndex (2,4,8),true,(13181/100000)⟩, ⟨areaIndex (1,4,8),true,(70871/500000)⟩,
   ⟨areaIndex (2,5,7),true,(35947/250000)⟩, ⟨areaIndex (2,4,7),true,(133539/1000000)⟩, ⟨areaIndex (2,8,9),true,(310333/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 25,[186, 1, 156],⟨areaIndex (0,3,5),true,(322919/1000000)⟩⟩, .regular ⟨.polynomial 26,[147, 176, 3],⟨areaIndex (3,4,7),false,(301673/500000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 2, 158],⟨areaIndex (2,3,8),false,(61107/100000)⟩⟩, .regular ⟨.polynomial 29,[164, 8, 152],⟨areaIndex (2,8,9),true,(155179/500000)⟩⟩,
   .regular ⟨.polynomial 10,[156, 184, 165, 181, 11, 179, 7],⟨areaIndex (2,4,7),true,(2087/15625)⟩⟩, .regular ⟨.polynomial 11,[30, 185, 166, 21, 5, 180, 8],⟨areaIndex (2,5,7),true,(143811/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 162, 158, 22, 134, 165, 10],⟨areaIndex (1,4,8),true,(141767/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 163, 159, 22, 168, 166, 11],⟨areaIndex (2,4,8),true,(65917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[154, 78, 10, 183, 196, 7, 192],⟨areaIndex (0,5,7),true,(1439/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 164, 137, 184, 187, 175, 5],⟨areaIndex (2,7,9),true,(62183/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[155, 80, 5, 79, 131, 169],⟨areaIndex (3,5,7),false,(650409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[156, 92, 3, 72, 191, 157],⟨areaIndex (1,3,8),false,(644429/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(644429/1000000)⟩, ⟨areaIndex (3,5,7),false,(650409/1000000)⟩, ⟨areaIndex (2,7,9),true,(62183/500000)⟩,
   ⟨areaIndex (0,5,7),true,(1439/10000)⟩, ⟨areaIndex (2,4,8),true,(65917/500000)⟩, ⟨areaIndex (1,4,8),true,(141767/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(143811/1000000)⟩, ⟨areaIndex (2,4,7),true,(2087/15625)⟩, ⟨areaIndex (2,8,9),true,(155179/500000)⟩,
   ⟨areaIndex (2,3,8),false,(61107/100000)⟩, ⟨areaIndex (3,4,7),false,(301673/500000)⟩, ⟨areaIndex (0,3,5),true,(322919/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[9, 167, 173, 81, 151, 189, 5],⟨areaIndex (1,4,7),true,(49501/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[11, 165, 168, 94, 12, 197, 4],⟨areaIndex (0,5,8),true,(68467/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[12, 166, 169, 95, 29, 179, 8],⟨areaIndex (2,5,8),true,(10147/50000)⟩⟩, .regular ⟨.polynomial 25,[201, 1, 171],⟨areaIndex (0,3,5),true,(161467/500000)⟩⟩,
   .regular ⟨.polynomial 26,[162, 191, 3],⟨areaIndex (3,4,7),false,(603337/1000000)⟩⟩, .regular ⟨.polynomial 27,[138, 2, 173],⟨areaIndex (2,3,8),false,(30553/50000)⟩⟩,
   .regular ⟨.polynomial 29,[179, 8, 167],⟨areaIndex (2,8,9),true,(155183/500000)⟩⟩, .regular ⟨.polynomial 10,[171, 199, 180, 196, 11, 194, 7],⟨areaIndex (2,4,7),true,(133577/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[7, 176, 172, 36, 148, 179, 9],⟨areaIndex (1,4,8),true,(5671/40000)⟩⟩, .regular ⟨.polynomial 31,[1, 177, 173, 36, 182, 180, 10],⟨areaIndex (2,4,8),true,(131841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[168, 92, 9, 197, 210, 6, 206],⟨areaIndex (0,5,7),true,(71953/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[11, 178, 151, 198, 201, 189, 4],⟨areaIndex (2,7,9),true,(7773/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(7773/62500)⟩, ⟨areaIndex (0,5,7),true,(71953/500000)⟩, ⟨areaIndex (2,4,8),true,(131841/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(5671/40000)⟩, ⟨areaIndex (2,4,7),true,(133577/1000000)⟩, ⟨areaIndex (2,8,9),true,(155183/500000)⟩,
   ⟨areaIndex (2,3,8),false,(30553/50000)⟩, ⟨areaIndex (3,4,7),false,(603337/1000000)⟩, ⟨areaIndex (0,3,5),true,(161467/500000)⟩,
   ⟨areaIndex (2,5,8),true,(10147/50000)⟩, ⟨areaIndex (0,5,8),true,(68467/500000)⟩, ⟨areaIndex (1,4,7),true,(49501/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[169, 94, 4, 93, 145, 183],⟨areaIndex (3,5,7),false,(813/1250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[170, 106, 3, 86, 205, 171],⟨areaIndex (1,3,8),false,(322211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[8, 181, 187, 95, 165, 203, 5],⟨areaIndex (1,4,7),true,(198007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[10, 179, 182, 108, 11, 211, 4],⟨areaIndex (0,5,8),true,(68469/500000)⟩⟩,
   .regular ⟨.polynomial 25,[214, 0, 184],⟨areaIndex (0,3,5),true,(161469/500000)⟩⟩, .regular ⟨.polynomial 26,[175, 204, 2],⟨areaIndex (3,4,7),false,(301667/500000)⟩⟩,
   .regular ⟨.polynomial 29,[191, 6, 179],⟨areaIndex (2,8,9),true,(9699/31250)⟩⟩, .regular ⟨.polynomial 10,[183, 211, 192, 208, 9, 206, 5],⟨areaIndex (2,4,7),true,(133579/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 188, 184, 47, 193, 191, 7],⟨areaIndex (2,4,8),true,(131843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[179, 103, 6, 208, 221, 4, 217],⟨areaIndex (0,5,7),true,(35977/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[8, 189, 162, 209, 212, 200, 3],⟨areaIndex (2,7,9),true,(124369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[180, 105, 3, 104, 156, 194],⟨areaIndex (3,5,7),false,(325199/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(325199/500000)⟩, ⟨areaIndex (2,7,9),true,(124369/1000000)⟩, ⟨areaIndex (0,5,7),true,(35977/250000)⟩,
   ⟨areaIndex (2,4,8),true,(131843/1000000)⟩, ⟨areaIndex (2,4,7),true,(133579/1000000)⟩, ⟨areaIndex (2,8,9),true,(9699/31250)⟩,
   ⟨areaIndex (3,4,7),false,(301667/500000)⟩, ⟨areaIndex (0,3,5),true,(161469/500000)⟩, ⟨areaIndex (0,5,8),true,(68469/500000)⟩,
   ⟨areaIndex (1,4,7),true,(198007/1000000)⟩, ⟨areaIndex (1,3,8),false,(322211/500000)⟩, ⟨areaIndex (3,5,7),false,(813/1250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[181, 117, 3, 97, 216, 182],⟨areaIndex (1,3,8),false,(644419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[7, 189, 192, 118, 8, 221, 3],⟨areaIndex (0,5,8),true,(136939/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[224, 0, 194],⟨areaIndex (0,3,5),true,(322939/1000000)⟩⟩, .regular ⟨.polynomial 29,[200, 4, 188],⟨areaIndex (2,8,9),true,(310369/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[192, 220, 201, 217, 7, 215, 3],⟨areaIndex (2,4,7),true,(6679/50000)⟩⟩, .regular ⟨.polynomial 31,[0, 197, 193, 56, 202, 200, 5],⟨areaIndex (2,4,8),true,(32961/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(32961/250000)⟩, ⟨areaIndex (2,4,7),true,(6679/50000)⟩, ⟨areaIndex (2,8,9),true,(310369/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(322939/1000000)⟩, ⟨areaIndex (0,5,8),true,(136939/1000000)⟩, ⟨areaIndex (1,3,8),false,(644419/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(322939/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93677/1000000)⟩, ⟨areaIndex (1,2,8),true,(94101/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(349001/500000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(11261/40000)⟩,
   ⟨areaIndex (1,4,7),false,(257327/500000)⟩, ⟨areaIndex (1,4,8),false,(512129/1000000)⟩, ⟨areaIndex (1,8,9),true,(11261/40000)⟩,
   ⟨areaIndex (2,4,7),true,(6679/50000)⟩, ⟨areaIndex (2,4,8),true,(32961/250000)⟩, ⟨areaIndex (2,8,9),true,(310369/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(286687/1000000)⟩, ⟨areaIndex (3,4,8),true,(100687/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state15.contains) = true := by decide +kernel
  intro e he
  exact hb16 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpppmStage0
