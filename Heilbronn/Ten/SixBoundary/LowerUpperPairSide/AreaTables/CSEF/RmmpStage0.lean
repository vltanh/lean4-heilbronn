module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmpStage0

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
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(440635670699/500000000000)⟩,
   ⟨areaIndex (0,1,5),false,(263381595037/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (0,1,3),false,(377188576001/500000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(19580844907/200000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(122811423999/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440635670699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (263381595037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (19580844907/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (122811423999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,1,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,1,3,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 3 1 2 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 3 1 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 2 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 2 4 5 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 3 2 4 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 1 3 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 7 0 1 3 4

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 4 8 0 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 2 3 4

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 2 3 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 3 4 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 1 2 3 4

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 8 2 3 4 5

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,1,3,4)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,1,3,5)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,1,3,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,7,8)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (3,4,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[(0,2,3),(0,1,3)]), ((-897/1000),[(0,2,3)]), ((897/1000),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 3) (b := 0) (c := 1) (d := 2) (sg := true) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(0,1,8),(0,7,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,7)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[(0,1,3),(1,3,4)]), ((-1226511/1000000),[(0,1,3)]), ((1226511/1000000),[(0,1,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 3) (b := 4)
        (c := 5) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      have hl := UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at hl
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at hl
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hl
      have hu := box_seed hbox hs (0,1,4) true false
          [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at hu
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at hu
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at hu
      have hg : (394767/1000000) ≤ sarea (W 3) (W 4) (W 1) - sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [hl,hu]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (38/125)) (g := (394767/1000000)) h0 h1 h2 (by norm_num) (fun _ => hg)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,3,7) 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,4) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,3,5) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,4,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨1,0,2,7,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨4,0,3,5,7⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,4,5,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 0 1 2 3 4 7

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 1 2 3 4 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 0 1 2 4 5 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 3 2 4 5 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hbox hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 17],⟨areaIndex (0,7,8),false,(4829/31250)⟩⟩, .regular ⟨.polynomial 0,[9, 27],⟨areaIndex (1,7,8),false,(4829/31250)⟩⟩,
   .regular ⟨.polynomial 1,[10, 39, 22],⟨areaIndex (0,3,7),false,(284189/500000)⟩⟩, .regular ⟨.polynomial 2,[11, 32, 22],⟨areaIndex (0,1,8),false,(191189/500000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 40, 33],⟨areaIndex (1,3,8),false,(284189/500000)⟩⟩, .regular ⟨.polynomial 3,[46, 36, 43, 40, 13],⟨areaIndex (0,2,5),true,(97021/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 36, 46, 39, 11],⟨areaIndex (0,1,7),true,(2567/25000)⟩⟩, .regular ⟨.polynomial 5,[47, 35, 45, 39, 14],⟨areaIndex (0,3,5),true,(292029/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 34, 1, 37, 5],⟨areaIndex (0,1,8),true,(26071/200000)⟩⟩, .regular ⟨.polynomial 7,[50, 31, 48, 34, 17],⟨areaIndex (1,2,4),true,(12427/125000)⟩⟩,
   .regular ⟨.polynomial 8,[50, 28, 48, 32, 12],⟨areaIndex (0,1,4),true,(139873/1000000)⟩⟩, .regular ⟨.polynomial 9,[7, 14, 0, 30, 51],⟨areaIndex (1,4,8),false,(43653/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(43653/100000)⟩, ⟨areaIndex (0,1,4),true,(139873/1000000)⟩, ⟨areaIndex (1,2,4),true,(12427/125000)⟩,
   ⟨areaIndex (0,1,8),true,(26071/200000)⟩, ⟨areaIndex (0,3,5),true,(292029/1000000)⟩, ⟨areaIndex (0,1,7),true,(2567/25000)⟩,
   ⟨areaIndex (0,2,5),true,(97021/1000000)⟩, ⟨areaIndex (1,3,8),false,(284189/500000)⟩, ⟨areaIndex (0,1,8),false,(191189/500000)⟩,
   ⟨areaIndex (0,3,7),false,(284189/500000)⟩, ⟨areaIndex (1,7,8),false,(4829/31250)⟩, ⟨areaIndex (0,7,8),false,(4829/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[52, 29, 3, 32, 7],⟨areaIndex (0,1,7),true,(134883/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 27, 48, 36, 17],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 12,[49, 34, 44, 0, 22],⟨areaIndex (2,3,7),true,(1557/12500)⟩⟩, .regular ⟨.polynomial 13,[55, 26, 7, 37, 17],⟨areaIndex (0,3,4),true,(271857/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 35, 45, 38, 24],⟨areaIndex (3,4,8),true,(93467/500000)⟩⟩, .regular ⟨.polynomial 15,[52, 28, 9, 33, 17],⟨areaIndex (0,3,4),true,(55357/200000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 30, 44, 42, 16],⟨areaIndex (0,2,7),true,(137147/1000000)⟩⟩, .regular ⟨.polynomial 17,[0, 28, 46, 31, 18],⟨areaIndex (2,4,7),true,(141461/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 29, 37, 3, 8],⟨areaIndex (3,7,8),true,(1551/15625)⟩⟩, .regular ⟨.polynomial 19,[11, 51, 1, 61, 45, 3, 26],⟨areaIndex (1,4,7),true,(172083/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 51, 31, 62, 39, 4, 19],⟨areaIndex (1,4,8),true,(187/1000)⟩⟩, .regular ⟨.polynomial 21,[3, 52, 32, 58, 35, 5, 20],⟨areaIndex (2,4,8),true,(181989/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(181989/1000000)⟩, ⟨areaIndex (1,4,8),true,(187/1000)⟩, ⟨areaIndex (1,4,7),true,(172083/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1551/15625)⟩, ⟨areaIndex (2,4,7),true,(141461/1000000)⟩, ⟨areaIndex (0,2,7),true,(137147/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(55357/200000)⟩, ⟨areaIndex (3,4,8),true,(93467/500000)⟩, ⟨areaIndex (0,3,4),true,(271857/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1557/12500)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,1,7),true,(134883/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[37, 43, 34, 10, 0, 45, 27],⟨areaIndex (2,5,8),true,(185149/1000000)⟩⟩, .regular ⟨.polynomial 23,[34, 11, 37, 47, 1, 45, 20],⟨areaIndex (2,4,7),true,(32339/200000)⟩⟩,
   .regular ⟨.polynomial 24,[66, 2, 45, 60, 55, 16, 27],⟨areaIndex (0,1,8),true,(13521/62500)⟩⟩, .regular ⟨.polynomial 25,[67, 1, 9, 51, 16, 12, 30],⟨areaIndex (0,2,7),true,(21717/125000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 38, 20, 4, 22, 11, 28],⟨areaIndex (0,4,8),true,(140691/1000000)⟩⟩, .regular ⟨.polynomial 27,[64, 38, 11, 41, 63, 8, 28],⟨areaIndex (2,3,4),true,(141059/200000)⟩⟩,
   .regular ⟨.polynomial 27,[65, 39, 12, 42, 64, 9, 31],⟨areaIndex (0,7,8),true,(25067/200000)⟩⟩, .regular ⟨.polynomial 28,[31, 30, 23, 43, 25, 10, 66],⟨areaIndex (5,7,8),false,(161949/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[43, 1, 60, 11, 24, 41, 0],⟨areaIndex (0,3,4),true,(74169/250000)⟩⟩, .regular ⟨.polynomial 30,[19, 42, 55, 45, 23, 12, 34],⟨areaIndex (1,7,8),true,(48787/500000)⟩⟩,
   .regular ⟨.polynomial 31,[45, 46, 47, 13, 49, 43, 35],⟨areaIndex (5,7,8),true,(9623/100000)⟩⟩, .regular ⟨.polynomial 32,[75, 42, 38],⟨areaIndex (0,3,4),false,(249787/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(249787/500000)⟩, ⟨areaIndex (5,7,8),true,(9623/100000)⟩, ⟨areaIndex (1,7,8),true,(48787/500000)⟩,
   ⟨areaIndex (0,3,4),true,(74169/250000)⟩, ⟨areaIndex (5,7,8),false,(161949/1000000)⟩, ⟨areaIndex (0,7,8),true,(25067/200000)⟩,
   ⟨areaIndex (2,3,4),true,(141059/200000)⟩, ⟨areaIndex (0,4,8),true,(140691/1000000)⟩, ⟨areaIndex (0,2,7),true,(21717/125000)⟩,
   ⟨areaIndex (0,1,8),true,(13521/62500)⟩, ⟨areaIndex (2,4,7),true,(32339/200000)⟩, ⟨areaIndex (2,5,8),true,(185149/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[76, 42, 28],⟨areaIndex (1,3,5),true,(722647/1000000)⟩⟩, .regular ⟨.polynomial 34,[45, 10, 66],⟨areaIndex (1,3,8),false,(222521/500000)⟩⟩,
   .regular ⟨.polynomial 35,[67, 7, 17],⟨areaIndex (0,3,7),true,(317599/1000000)⟩⟩, .regular ⟨.polynomial 36,[59, 5, 18],⟨areaIndex (1,3,8),true,(144919/500000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 52, 19],⟨areaIndex (2,3,8),true,(39603/125000)⟩⟩, .regular ⟨.polynomial 38,[24, 20, 50],⟨areaIndex (3,4,7),true,(189599/500000)⟩⟩,
   .support 39 ⟨areaIndex (0,2,3), areaIndex (0,1,3), areaIndex (1,2,3), (897/1000)⟩ [77, 50] ⟨areaIndex (1,2,3),true,(22069/200000)⟩, .support 40 ⟨areaIndex (0,1,8), areaIndex (0,7,8), areaIndex (0,1,7), (1023/1000)⟩ [16, 42] ⟨areaIndex (0,1,7),true,(183657/1000000)⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (1,2,5),true,(22069/200000)⟩⟩, .regular ⟨.polynomial 42,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[54, 66, 7, 2, 54],⟨areaIndex (0,1,7),false,(343779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,2, true⟩,[55, 67, 8, 3, 88, 52],⟨areaIndex (0,2,7),false,(90613/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(90613/250000)⟩, ⟨areaIndex (0,1,7),false,(343779/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(22069/200000)⟩, ⟨areaIndex (0,1,7),true,(183657/1000000)⟩, ⟨areaIndex (1,2,3),true,(22069/200000)⟩,
   ⟨areaIndex (3,4,7),true,(189599/500000)⟩, ⟨areaIndex (2,3,8),true,(39603/125000)⟩, ⟨areaIndex (1,3,8),true,(144919/500000)⟩,
   ⟨areaIndex (0,3,7),true,(317599/1000000)⟩, ⟨areaIndex (1,3,8),false,(222521/500000)⟩, ⟨areaIndex (1,3,5),true,(722647/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,0,3, false⟩,[56, 68, 9, 4, 56],⟨areaIndex (0,3,7),false,(477721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[57, 69, 10, 5, 84, 6],⟨areaIndex (2,3,7),true,(33003/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,4, false⟩,[58, 70, 11, 6, 84, 40, 51],⟨areaIndex (2,4,7),false,(82797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[59, 71, 12, 7, 45, 6, 5],⟨areaIndex (2,5,7),false,(177457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[60, 12, 81, 25, 60],⟨areaIndex (0,1,8),false,(18577/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[61, 13, 82, 26, 20, 75],⟨areaIndex (3,4,8),true,(25047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[62, 14, 83, 27, 46, 17],⟨areaIndex (3,5,8),true,(25161/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[63, 15, 84, 28, 83, 73, 66],⟨areaIndex (4,5,8),true,(591/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, false⟩,[7, 35, 25, 85, 91, 28],⟨areaIndex (0,2,8),true,(215899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[60, 3, 34, 17, 95, 49, 85],⟨areaIndex (0,5,8),true,(26923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[20, 37, 24, 78, 96, 50, 0],⟨areaIndex (0,5,7),true,(36333/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[60, 5, 35, 18, 100, 99, 48],⟨areaIndex (0,1,8),true,(117929/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(117929/500000)⟩, ⟨areaIndex (0,5,7),true,(36333/250000)⟩, ⟨areaIndex (0,5,8),true,(26923/200000)⟩,
   ⟨areaIndex (0,2,8),true,(215899/1000000)⟩, ⟨areaIndex (4,5,8),true,(591/6250)⟩, ⟨areaIndex (3,5,8),true,(25161/125000)⟩,
   ⟨areaIndex (3,4,8),true,(25047/125000)⟩, ⟨areaIndex (0,1,8),false,(18577/50000)⟩, ⟨areaIndex (2,5,7),false,(177457/500000)⟩,
   ⟨areaIndex (2,4,7),false,(82797/250000)⟩, ⟨areaIndex (2,3,7),true,(33003/250000)⟩, ⟨areaIndex (0,3,7),false,(477721/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[61, 6, 36, 19, 61],⟨areaIndex (2,3,8),false,(487207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[62, 7, 37, 20, 62],⟨areaIndex (3,4,8),false,(370759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[16, 7, 37, 21, 63, 75],⟨areaIndex (2,4,8),false,(335933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[17, 8, 38, 22, 17],⟨areaIndex (2,5,8),false,(48611/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[3, 43, 76, 14, 105, 104, 4],⟨areaIndex (0,1,7),true,(246429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,2, false⟩,[4, 44, 77, 15, 100, 8],⟨areaIndex (0,2,7),true,(47743/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,4, true⟩,[5, 45, 78, 16, 100, 33, 37],⟨areaIndex (0,4,7),true,(180193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[6, 46, 79, 17, 57, 89, 44],⟨areaIndex (1,4,7),true,(47587/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[7, 47, 80, 18, 38, 44],⟨areaIndex (2,4,7),true,(9197/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[8, 48, 81, 19, 84, 44],⟨areaIndex (2,5,7),true,(2283/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[9, 49, 82, 20, 71, 8],⟨areaIndex (3,4,7),false,(142107/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 80, 50, 17, 106, 105, 5],⟨areaIndex (0,2,8),true,(68011/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(68011/250000)⟩, ⟨areaIndex (3,4,7),false,(142107/250000)⟩, ⟨areaIndex (2,5,7),true,(2283/12500)⟩,
   ⟨areaIndex (2,4,7),true,(9197/50000)⟩, ⟨areaIndex (1,4,7),true,(47587/200000)⟩, ⟨areaIndex (0,4,7),true,(180193/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(47743/250000)⟩, ⟨areaIndex (0,1,7),true,(246429/1000000)⟩, ⟨areaIndex (2,5,8),false,(48611/125000)⟩,
   ⟨areaIndex (2,4,8),false,(335933/1000000)⟩, ⟨areaIndex (3,4,8),false,(370759/1000000)⟩, ⟨areaIndex (2,3,8),false,(487207/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[1, 81, 51, 18, 64, 100, 13],⟨areaIndex (0,5,8),true,(14401/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 82, 52, 19, 88, 86, 3],⟨areaIndex (2,5,8),true,(229053/1000000)⟩⟩,
   .support 43 ⟨areaIndex (0,1,3), areaIndex (1,3,4), areaIndex (0,1,4), (1226511/1000000)⟩ [114, 77] ⟨areaIndex (0,1,4),true,(11747/62500)⟩, .regular ⟨.polynomial 0,[44, 41],⟨areaIndex (0,1,3),true,(729759/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[84, 42],⟨areaIndex (0,7,8),false,(74977/500000)⟩⟩, .regular ⟨.polynomial 0,[85, 46],⟨areaIndex (1,7,8),false,(122193/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 90],⟨areaIndex (0,2,3),true,(145037/200000)⟩⟩, .regular ⟨.polynomial 1,[87, 14, 99],⟨areaIndex (0,3,7),false,(414949/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 109, 49],⟨areaIndex (3,7,8),false,(98307/500000)⟩⟩, .regular ⟨.polynomial 46,[101, 13, 39],⟨areaIndex (1,3,4),true,(710133/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[83, 32, 13],⟨areaIndex (3,4,7),false,(27681/50000)⟩⟩, .regular ⟨.polynomial 48,[37, 9, 28],⟨areaIndex (2,3,8),false,(476659/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(476659/1000000)⟩, ⟨areaIndex (3,4,7),false,(27681/50000)⟩, ⟨areaIndex (1,3,4),true,(710133/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(98307/500000)⟩, ⟨areaIndex (0,3,7),false,(414949/1000000)⟩, ⟨areaIndex (0,2,3),true,(145037/200000)⟩,
   ⟨areaIndex (1,7,8),false,(122193/1000000)⟩, ⟨areaIndex (0,7,8),false,(74977/500000)⟩, ⟨areaIndex (0,1,3),true,(729759/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(11747/62500)⟩, ⟨areaIndex (2,5,8),true,(229053/1000000)⟩, ⟨areaIndex (0,5,8),true,(14401/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[30, 63, 93],⟨areaIndex (3,4,7),true,(1227/3125)⟩⟩, .regular ⟨.polynomial 50,[30, 64, 50],⟨areaIndex (3,5,7),true,(198391/500000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 114, 124, 53, 93],⟨areaIndex (0,3,5),true,(31901/100000)⟩⟩, .regular ⟨.polynomial 6,[11, 56, 22, 116, 7],⟨areaIndex (0,1,8),true,(275653/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[129, 20, 13, 112, 41],⟨areaIndex (1,2,4),true,(28803/250000)⟩⟩, .regular ⟨.polynomial 52,[130, 55, 1, 113, 42],⟨areaIndex (1,2,8),true,(50483/500000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 102, 18, 40, 6],⟨areaIndex (0,2,7),true,(3388/15625)⟩⟩, .regular ⟨.polynomial 54,[61, 103, 41, 67, 7],⟨areaIndex (2,4,7),true,(188011/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[16, 103, 5, 10, 94],⟨areaIndex (0,3,4),true,(18583/62500)⟩⟩, .regular ⟨.polynomial 14,[0, 53, 122, 11, 101],⟨areaIndex (3,4,8),true,(201781/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 105, 7, 64, 48],⟨areaIndex (0,3,4),true,(322423/1000000)⟩⟩, .regular ⟨.polynomial 55,[123, 10, 28, 106, 59],⟨areaIndex (4,5,7),true,(106637/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(106637/1000000)⟩, ⟨areaIndex (0,3,4),true,(322423/1000000)⟩, ⟨areaIndex (3,4,8),true,(201781/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(18583/62500)⟩, ⟨areaIndex (2,4,7),true,(188011/1000000)⟩, ⟨areaIndex (0,2,7),true,(3388/15625)⟩,
   ⟨areaIndex (1,2,8),true,(50483/500000)⟩, ⟨areaIndex (1,2,4),true,(28803/250000)⟩, ⟨areaIndex (0,1,8),true,(275653/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(31901/100000)⟩, ⟨areaIndex (3,5,7),true,(198391/500000)⟩, ⟨areaIndex (3,4,7),true,(1227/3125)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[66, 105, 4, 2, 13],⟨areaIndex (2,4,8),true,(46751/250000)⟩⟩, .regular ⟨.polynomial 57,[6, 117, 58, 121, 50],⟨areaIndex (2,3,7),true,(5783/40000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 110, 67, 122, 20],⟨areaIndex (0,2,7),true,(141473/500000)⟩⟩, .regular ⟨.polynomial 58,[34, 108, 32, 65, 22],⟨areaIndex (1,4,7),true,(270083/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[61, 112, 69, 2, 52],⟨areaIndex (3,7,8),true,(26297/200000)⟩⟩, .regular ⟨.polynomial 17,[2, 110, 34, 113, 50],⟨areaIndex (0,7,8),true,(32513/250000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 111, 35, 114, 25],⟨areaIndex (2,4,7),true,(143617/500000)⟩⟩, .regular ⟨.polynomial 17,[26, 52, 4, 112, 115],⟨areaIndex (0,4,7),false,(50213/200000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 52, 45, 116, 5],⟨areaIndex (5,7,8),false,(140327/1000000)⟩⟩, .regular ⟨.polynomial 61,[46, 114, 3, 9, 1],⟨areaIndex (5,7,8),true,(6817/62500)⟩⟩,
   .regular ⟨.polynomial 62,[130, 5, 126, 118, 28],⟨areaIndex (2,3,7),true,(170853/1000000)⟩⟩, .regular ⟨.polynomial 63,[131, 116, 7, 119, 56],⟨areaIndex (1,7,8),true,(25489/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(25489/250000)⟩, ⟨areaIndex (2,3,7),true,(170853/1000000)⟩, ⟨areaIndex (5,7,8),true,(6817/62500)⟩,
   ⟨areaIndex (5,7,8),false,(140327/1000000)⟩, ⟨areaIndex (0,4,7),false,(50213/200000)⟩, ⟨areaIndex (2,4,7),true,(143617/500000)⟩,
   ⟨areaIndex (0,7,8),true,(32513/250000)⟩, ⟨areaIndex (3,7,8),true,(26297/200000)⟩, ⟨areaIndex (1,4,7),true,(270083/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(141473/500000)⟩, ⟨areaIndex (2,3,7),true,(5783/40000)⟩, ⟨areaIndex (2,4,8),true,(46751/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 63,[30, 57, 132, 117, 120],⟨areaIndex (1,4,7),false,(342149/1000000)⟩⟩, .regular ⟨.polynomial 64,[2, 118, 121, 24, 58],⟨areaIndex (3,7,8),true,(19779/125000)⟩⟩,
   .regular ⟨.polynomial 65,[3, 4, 122, 24, 29],⟨areaIndex (2,5,7),true,(141231/500000)⟩⟩, .regular ⟨.polynomial 66,[0, 120, 123, 15, 60],⟨areaIndex (5,7,8),true,(109261/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 124, 10, 22, 34],⟨areaIndex (0,2,8),true,(39657/125000)⟩⟩, .regular ⟨.polynomial 68,[0, 57, 40, 16, 49],⟨areaIndex (0,4,8),true,(18299/125000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 123, 0, 126, 37],⟨areaIndex (2,4,8),true,(287549/1000000)⟩⟩, .regular ⟨.polynomial 69,[38, 52, 2, 124, 127],⟨areaIndex (0,4,8),false,(112203/500000)⟩⟩,
   .regular ⟨.polynomial 70,[145, 4, 43, 6, 39],⟨areaIndex (3,5,8),true,(109861/500000)⟩⟩, .regular ⟨.polynomial 71,[1, 12, 44, 126, 15],⟨areaIndex (4,5,8),false,(27831/200000)⟩⟩,
   .regular ⟨.polynomial 72,[28, 8, 78, 130, 40],⟨areaIndex (2,3,8),true,(351337/1000000)⟩⟩, .regular ⟨.polynomial 73,[41, 56, 29, 128, 131],⟨areaIndex (1,4,8),false,(170209/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(170209/500000)⟩, ⟨areaIndex (2,3,8),true,(351337/1000000)⟩, ⟨areaIndex (4,5,8),false,(27831/200000)⟩,
   ⟨areaIndex (3,5,8),true,(109861/500000)⟩, ⟨areaIndex (0,4,8),false,(112203/500000)⟩, ⟨areaIndex (2,4,8),true,(287549/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(18299/125000)⟩, ⟨areaIndex (0,2,8),true,(39657/125000)⟩, ⟨areaIndex (5,7,8),true,(109261/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(141231/500000)⟩, ⟨areaIndex (3,7,8),true,(19779/125000)⟩, ⟨areaIndex (1,4,7),false,(342149/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 74,[1, 64, 5, 3, 56],⟨areaIndex (3,4,8),true,(123947/500000)⟩⟩, .regular ⟨.polynomial 75,[2, 130, 133, 0, 58],⟨areaIndex (3,7,8),true,(165891/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[5, 131, 0, 66, 17],⟨areaIndex (3,4,8),true,(64351/250000)⟩⟩, .regular ⟨.polynomial 77,[124, 76, 20, 47, 16, 48, 38],⟨areaIndex (0,1,2),false,(145723/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[1, 165, 9, 48, 5, 49, 125],⟨areaIndex (0,1,8),true,(21549/62500)⟩⟩, .regular ⟨.polynomial 78,[126, 72, 2, 166, 6, 50, 49],⟨areaIndex (2,4,8),false,(319431/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[127, 73, 3, 167, 11, 50, 7],⟨areaIndex (0,1,4),false,(127087/500000)⟩⟩, .regular ⟨.polynomial 79,[9, 3, 63, 0, 12, 165, 2],⟨areaIndex (2,4,5),false,(13397/50000)⟩⟩,
   .regular ⟨.polynomial 19,[39, 89, 25, 52, 152, 33, 133],⟨areaIndex (1,4,7),true,(313397/1000000)⟩⟩, .regular ⟨.polynomial 19,[40, 90, 26, 53, 153, 34, 20],⟨areaIndex (0,2,3),true,(50451/62500)⟩⟩,
   .regular ⟨.polynomial 20,[10, 50, 139, 54, 22, 35, 1],⟨areaIndex (0,3,8),false,(129279/1000000)⟩⟩, .regular ⟨.polynomial 80,[75, 1, 16, 44, 3, 0, 67],⟨areaIndex (0,3,4),true,(171543/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(171543/500000)⟩, ⟨areaIndex (0,3,8),false,(129279/1000000)⟩, ⟨areaIndex (0,2,3),true,(50451/62500)⟩,
   ⟨areaIndex (1,4,7),true,(313397/1000000)⟩, ⟨areaIndex (2,4,5),false,(13397/50000)⟩, ⟨areaIndex (0,1,4),false,(127087/500000)⟩,
   ⟨areaIndex (2,4,8),false,(319431/1000000)⟩, ⟨areaIndex (0,1,8),true,(21549/62500)⟩, ⟨areaIndex (0,1,2),false,(145723/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(64351/250000)⟩, ⟨areaIndex (3,7,8),true,(165891/1000000)⟩, ⟨areaIndex (3,4,8),true,(123947/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[6, 52, 141, 2, 144, 0, 161],⟨areaIndex (2,4,7),false,(274941/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(274941/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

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
  exact false_of_endpoints (l := 30) (u := 0)
    (index := areaIndex (2,4,7)) (low := (143617/500000))
    (high := (274941/1000000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmpStage0
