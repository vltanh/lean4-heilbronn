module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmpmStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,9),false,(123588359/250000000)⟩, ⟨areaIndex (2,3,4),false,(869571287/1000000000)⟩, ⟨areaIndex (1,4,5),false,(299233/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (0,3,9),false,(787187/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(212224997253/250000000000)⟩, ⟨areaIndex (0,2,4),false,(406030518913/500000000000)⟩, ⟨areaIndex (0,2,3),false,(440635670699/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(299233/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(700767/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(122811423999/500000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(94218092377/500000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(105659/1000000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (123588359/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (299233/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787187/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (406030518913/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440635670699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (700767/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (122811423999/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (94218092377/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 8 0 2 3 4

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 7 8 2 3 4 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 7 9 0 2 3 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .affine (0,1,3,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (0,3,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,3,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,8,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,7,8,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,7,8,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (1,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (3,4,7) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 3 2 4 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 1 5 0 2 3 4

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 7 0 3 8 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (0,2,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,3,4,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,3,7,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (3,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (2,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (2,3,8,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,4,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (2,3,4) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 3 8 0 1 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def terms53 : SignedPoly := [((1),[(3,4,5),(3,4,8)]), ((-1023/1000),[(3,4,5)]), ((1023/1000),[(4,5,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 8) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation54 : Relation := .fan (2,3,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 8 1 2 3 4

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (2,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def terms58 : SignedPoly := [((1),[(1,3,4),(3,4,5)]), ((-20164/15625),[(1,3,4)]), ((20164/15625),[(1,3,5)])]

def clause58 : Clause := [(terms58.index facts).getD []]

theorem clause58_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause58).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms58 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 4) (b := 5)
        (c := 0) (d := 1) (e := 3) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,1,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 5) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,3) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 0) (W 1) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms58,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation59 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 1 5 0 2 3 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,2,3,7)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,3,7,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,4,7,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   clause58_holds S hs,
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 14],⟨areaIndex (0,7,8),false,(140711/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 11],⟨areaIndex (3,7,8),false,(187337/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 34, 19],⟨areaIndex (0,2,8),false,(63659/125000)⟩⟩, .regular ⟨.polynomial 3,[8, 35, 31],⟨areaIndex (3,8,9),false,(415187/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 34, 42, 38, 13],⟨areaIndex (0,3,5),true,(163049/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 33, 40, 37, 10],⟨areaIndex (0,2,8),true,(256959/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 23, 38, 26, 14],⟨areaIndex (3,4,8),true,(75499/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 24, 39, 26, 15],⟨areaIndex (3,5,8),true,(15607/125000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 24, 39, 25, 16],⟨areaIndex (3,8,9),true,(114763/500000)⟩⟩, .regular ⟨.polynomial 9,[48, 22, 39, 34, 11],⟨areaIndex (0,3,4),true,(31329/125000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 20, 39, 22, 9],⟨areaIndex (3,7,9),true,(30733/250000)⟩⟩, .regular ⟨.polynomial 11,[29, 21, 25, 0, 9],⟨areaIndex (2,7,9),true,(21439/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(21439/200000)⟩, ⟨areaIndex (3,7,9),true,(30733/250000)⟩, ⟨areaIndex (0,3,4),true,(31329/125000)⟩,
   ⟨areaIndex (3,8,9),true,(114763/500000)⟩, ⟨areaIndex (3,5,8),true,(15607/125000)⟩, ⟨areaIndex (3,4,8),true,(75499/500000)⟩,
   ⟨areaIndex (0,2,8),true,(256959/1000000)⟩, ⟨areaIndex (0,3,5),true,(163049/1000000)⟩, ⟨areaIndex (3,8,9),false,(415187/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(63659/125000)⟩, ⟨areaIndex (3,7,8),false,(187337/1000000)⟩, ⟨areaIndex (0,7,8),false,(140711/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[44, 33, 40, 35, 8],⟨areaIndex (0,1,8),true,(124989/1000000)⟩⟩, .regular ⟨.polynomial 13,[30, 24, 27, 6, 11],⟨areaIndex (2,4,8),true,(26683/125000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 25, 4, 28, 50, 26, 15],⟨areaIndex (0,7,8),true,(6059/50000)⟩⟩, .regular ⟨.polynomial 15,[28, 29, 30, 27, 34, 26, 16],⟨areaIndex (5,7,8),true,(95469/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 26, 33, 45, 48, 4, 13],⟨areaIndex (3,7,9),true,(98629/500000)⟩⟩, .regular ⟨.polynomial 17,[4, 49, 40],⟨areaIndex (0,1,3),true,(310989/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 3, 30],⟨areaIndex (0,3,7),true,(15359/50000)⟩⟩, .regular ⟨.polynomial 19,[24, 48, 2],⟨areaIndex (0,3,7),false,(496929/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[52, 25, 11],⟨areaIndex (0,8,9),false,(464661/1000000)⟩⟩, .regular ⟨.polynomial 21,[6, 50, 31],⟨areaIndex (0,8,9),true,(15359/50000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 39, 8],⟨areaIndex (3,4,8),false,(94277/250000)⟩⟩, .regular ⟨.polynomial 23,[37, 11, 33],⟨areaIndex (2,8,9),true,(58639/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(58639/200000)⟩, ⟨areaIndex (3,4,8),false,(94277/250000)⟩, ⟨areaIndex (0,8,9),true,(15359/50000)⟩,
   ⟨areaIndex (0,8,9),false,(464661/1000000)⟩, ⟨areaIndex (0,3,7),false,(496929/1000000)⟩, ⟨areaIndex (0,3,7),true,(15359/50000)⟩,
   ⟨areaIndex (0,1,3),true,(310989/1000000)⟩, ⟨areaIndex (3,7,9),true,(98629/500000)⟩, ⟨areaIndex (5,7,8),true,(95469/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6059/50000)⟩, ⟨areaIndex (2,4,8),true,(26683/125000)⟩, ⟨areaIndex (0,1,8),true,(124989/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 3] ⟨areaIndex (0,2,9),true,(160021/1000000)⟩, .regular ⟨.polynomial 25,[52],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 26,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 27,[47],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[36, 45, 60, 22, 3, 33],⟨areaIndex (0,8,9),false,(87603/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[37, 46, 61, 23, 19, 49],⟨areaIndex (3,4,8),true,(19073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[35, 13, 59, 11, 71, 57, 56],⟨areaIndex (1,2,7),true,(57487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[36, 22, 9, 63, 39, 47],⟨areaIndex (2,3,8),false,(16891/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[37, 23, 10, 64, 37],⟨areaIndex (3,8,9),false,(387007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[4, 43, 62, 18, 4],⟨areaIndex (0,7,9),false,(44767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[35, 4, 20, 51, 75, 16, 73],⟨areaIndex (0,1,8),true,(150573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,5, true⟩,[36, 5, 21, 52, 54, 50],⟨areaIndex (2,5,8),true,(25533/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(25533/125000)⟩, ⟨areaIndex (0,1,8),true,(150573/1000000)⟩, ⟨areaIndex (0,7,9),false,(44767/200000)⟩,
   ⟨areaIndex (3,8,9),false,(387007/1000000)⟩, ⟨areaIndex (2,3,8),false,(16891/40000)⟩, ⟨areaIndex (1,2,7),true,(57487/500000)⟩,
   ⟨areaIndex (3,4,8),true,(19073/125000)⟩, ⟨areaIndex (0,8,9),false,(87603/200000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(160021/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[9, 28, 0, 53, 43, 42, 66],⟨areaIndex (0,4,8),false,(277047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 49, 51, 55, 78, 19, 2],⟨areaIndex (0,1,7),true,(19211/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[6, 50, 52, 56, 6],⟨areaIndex (2,3,7),false,(9451/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[7, 51, 53, 57, 58, 3],⟨areaIndex (2,5,7),true,(197829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[8, 52, 54, 58, 41, 17],⟨areaIndex (3,4,7),false,(569603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 52, 53, 11, 23, 80, 3],⟨areaIndex (0,1,8),true,(152049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 53, 54, 12, 61, 57, 2],⟨areaIndex (2,5,8),true,(28301/125000)⟩⟩, .support 28 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [17, 45] ⟨areaIndex (1,2,4),true,(62221/250000)⟩,
   .regular ⟨.polynomial 0,[29, 58],⟨areaIndex (0,2,3),true,(72103/100000)⟩⟩, .regular ⟨.polynomial 29,[59, 29],⟨areaIndex (2,3,5),true,(695319/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[4, 78, 69],⟨areaIndex (0,1,3),true,(338049/1000000)⟩⟩, .regular ⟨.polynomial 31,[16, 71, 65],⟨areaIndex (1,2,3),true,(150487/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(150487/500000)⟩, ⟨areaIndex (0,1,3),true,(338049/1000000)⟩, ⟨areaIndex (2,3,5),true,(695319/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(72103/100000)⟩, ⟨areaIndex (1,2,4),true,(62221/250000)⟩, ⟨areaIndex (2,5,8),true,(28301/125000)⟩,
   ⟨areaIndex (0,1,8),true,(152049/1000000)⟩, ⟨areaIndex (3,4,7),false,(569603/1000000)⟩, ⟨areaIndex (2,5,7),true,(197829/1000000)⟩,
   ⟨areaIndex (2,3,7),false,(9451/40000)⟩, ⟨areaIndex (0,1,7),true,(19211/125000)⟩, ⟨areaIndex (0,4,8),false,(277047/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 32,[18, 60, 59],⟨areaIndex (3,4,7),true,(42323/125000)⟩⟩, .regular ⟨.polynomial 5,[4, 27, 24, 81, 54],⟨areaIndex (0,2,8),true,(300269/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[86, 63, 80, 70, 22],⟨areaIndex (0,3,4),true,(268191/1000000)⟩⟩, .regular ⟨.polynomial 34,[7, 64, 73, 71, 55],⟨areaIndex (2,4,5),true,(107871/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[90, 0, 82, 26, 54],⟨areaIndex (0,2,5),true,(120237/1000000)⟩⟩, .regular ⟨.polynomial 36,[0, 66, 83, 7, 25],⟨areaIndex (0,3,5),true,(49573/200000)⟩⟩,
   .regular ⟨.polynomial 37,[72, 65, 68, 5, 52],⟨areaIndex (2,4,7),true,(214251/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 65, 69, 38, 53],⟨areaIndex (2,7,9),true,(144093/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1, 88, 67, 11, 70, 5, 36],⟨areaIndex (2,4,8),true,(225229/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 79, 77, 95, 6, 31, 60],⟨areaIndex (0,2,4),true,(217689/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 2, 36, 76, 89, 72, 25],⟨areaIndex (0,2,7),true,(55043/200000)⟩⟩, .regular ⟨.polynomial 14,[14, 70, 8, 73, 1, 71, 60],⟨areaIndex (0,7,8),true,(64539/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(64539/500000)⟩, ⟨areaIndex (0,2,7),true,(55043/200000)⟩, ⟨areaIndex (0,2,4),true,(217689/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(225229/1000000)⟩, ⟨areaIndex (2,7,9),true,(144093/1000000)⟩, ⟨areaIndex (2,4,7),true,(214251/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(49573/200000)⟩, ⟨areaIndex (0,2,5),true,(120237/1000000)⟩, ⟨areaIndex (2,4,5),true,(107871/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(268191/1000000)⟩, ⟨areaIndex (0,2,8),true,(300269/1000000)⟩, ⟨areaIndex (3,4,7),true,(42323/125000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[73, 74, 8, 72, 14, 71, 61],⟨areaIndex (5,7,8),true,(47923/500000)⟩⟩, .regular ⟨.polynomial 16,[16, 71, 78, 90, 93, 5, 58],⟨areaIndex (3,7,9),true,(52233/250000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 28, 6],⟨areaIndex (0,2,9),true,(195473/1000000)⟩⟩, .regular ⟨.polynomial 42,[95, 26, 40],⟨areaIndex (0,3,4),false,(419101/500000)⟩⟩,
   .regular ⟨.polynomial 18,[96, 4, 76],⟨areaIndex (0,3,7),true,(157539/500000)⟩⟩, .regular ⟨.polynomial 19,[70, 94, 3],⟨areaIndex (0,3,7),false,(97051/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 95, 76],⟨areaIndex (0,8,9),true,(157539/500000)⟩⟩, .regular ⟨.polynomial 22,[68, 84, 10],⟨areaIndex (3,4,8),false,(365343/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[29, 12, 6],⟨areaIndex (2,3,9),true,(467/4000)⟩⟩, .regular ⟨.polynomial 23,[83, 13, 79],⟨areaIndex (2,8,9),true,(330093/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22],⟨areaIndex (1,2,5),true,(150487/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[79, 88, 103, 21, 8, 76],⟨areaIndex (0,8,9),false,(217137/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(217137/500000)⟩, ⟨areaIndex (1,2,5),true,(150487/500000)⟩, ⟨areaIndex (2,8,9),true,(330093/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(467/4000)⟩, ⟨areaIndex (3,4,8),false,(365343/1000000)⟩, ⟨areaIndex (0,8,9),true,(157539/500000)⟩,
   ⟨areaIndex (0,3,7),false,(97051/200000)⟩, ⟨areaIndex (0,3,7),true,(157539/500000)⟩, ⟨areaIndex (0,3,4),false,(419101/500000)⟩,
   ⟨areaIndex (0,2,9),true,(195473/1000000)⟩, ⟨areaIndex (3,7,9),true,(52233/250000)⟩, ⟨areaIndex (5,7,8),true,(47923/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[80, 89, 104, 22, 21, 92],⟨areaIndex (3,4,8),true,(158143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[81, 90, 105, 23, 19, 27],⟨areaIndex (3,5,8),true,(151847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[82, 91, 106, 24, 105, 5],⟨areaIndex (3,8,9),true,(7251/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[80, 13, 104, 10, 116, 27, 101],⟨areaIndex (1,2,7),true,(11757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[81, 1, 9, 108, 84, 7],⟨areaIndex (2,3,8),false,(410627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[82, 2, 10, 109, 82],⟨areaIndex (3,8,9),false,(379109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[6, 88, 107, 18, 6],⟨areaIndex (0,7,9),false,(53049/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[80, 6, 22, 96, 120, 32, 118],⟨areaIndex (0,1,8),true,(40133/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[53, 6, 37, 97, 87, 16, 110],⟨areaIndex (0,4,8),false,(547381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[54, 7, 38, 98, 82, 29],⟨areaIndex (2,4,8),false,(211661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[5, 94, 96, 100, 123, 35, 2],⟨areaIndex (0,1,7),true,(81897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[6, 95, 97, 101, 37, 40],⟨areaIndex (2,5,7),true,(41751/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(41751/200000)⟩, ⟨areaIndex (0,1,7),true,(81897/500000)⟩, ⟨areaIndex (2,4,8),false,(211661/500000)⟩,
   ⟨areaIndex (0,4,8),false,(547381/1000000)⟩, ⟨areaIndex (0,1,8),true,(40133/250000)⟩, ⟨areaIndex (0,7,9),false,(53049/250000)⟩,
   ⟨areaIndex (3,8,9),false,(379109/1000000)⟩, ⟨areaIndex (2,3,8),false,(410627/1000000)⟩, ⟨areaIndex (1,2,7),true,(11757/100000)⟩,
   ⟨areaIndex (3,8,9),true,(7251/31250)⟩, ⟨areaIndex (3,5,8),true,(151847/1000000)⟩, ⟨areaIndex (3,4,8),true,(158143/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[7, 96, 98, 102, 85, 16],⟨areaIndex (3,4,7),false,(55843/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[0, 96, 97, 12, 38, 124, 2],⟨areaIndex (0,1,8),true,(20103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[1, 97, 98, 13, 41, 28, 27],⟨areaIndex (0,2,8),true,(63561/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[2, 98, 99, 14, 41, 35, 3],⟨areaIndex (2,5,8),true,(234273/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [17, 90] ⟨areaIndex (1,2,4),true,(134243/500000)⟩, .regular ⟨.polynomial 0,[29, 103],⟨areaIndex (0,2,3),true,(22779/31250)⟩⟩,
   .regular ⟨.polynomial 29,[104, 29],⟨areaIndex (2,3,5),true,(43481/62500)⟩⟩, .regular ⟨.polynomial 30,[5, 123, 114],⟨areaIndex (0,1,3),true,(43353/125000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 116, 110],⟨areaIndex (1,2,3),true,(30357/100000)⟩⟩, .regular ⟨.polynomial 32,[20, 105, 104],⟨areaIndex (3,4,7),true,(344143/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 106, 33],⟨areaIndex (3,5,7),true,(340693/1000000)⟩⟩, .regular ⟨.polynomial 33,[37, 108, 125, 115, 67],⟨areaIndex (0,3,4),true,(277081/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(277081/1000000)⟩, ⟨areaIndex (3,5,7),true,(340693/1000000)⟩, ⟨areaIndex (3,4,7),true,(344143/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30357/100000)⟩, ⟨areaIndex (0,1,3),true,(43353/125000)⟩, ⟨areaIndex (2,3,5),true,(43481/62500)⟩,
   ⟨areaIndex (0,2,3),true,(22779/31250)⟩, ⟨areaIndex (1,2,4),true,(134243/500000)⟩, ⟨areaIndex (2,5,8),true,(234273/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63561/200000)⟩, ⟨areaIndex (0,1,8),true,(20103/125000)⟩, ⟨areaIndex (3,4,7),false,(55843/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 34,[7, 109, 118, 116, 100],⟨areaIndex (2,4,5),true,(109909/1000000)⟩⟩, .regular ⟨.polynomial 45,[135, 6, 43, 26, 100],⟨areaIndex (0,2,5),true,(140683/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 111, 128, 7, 70],⟨areaIndex (0,3,5),true,(254193/1000000)⟩⟩, .regular ⟨.polynomial 37,[117, 110, 113, 5, 97],⟨areaIndex (2,4,7),true,(217011/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[118, 39, 114, 5, 98],⟨areaIndex (2,5,7),true,(216711/1000000)⟩⟩, .regular ⟨.polynomial 11,[119, 111, 115, 39, 99],⟨areaIndex (2,7,9),true,(2342/15625)⟩⟩,
   .regular ⟨.polynomial 47,[134, 32, 35, 119, 99],⟨areaIndex (3,8,9),true,(58223/250000)⟩⟩, .regular ⟨.polynomial 13,[120, 114, 117, 30, 21],⟨areaIndex (3,7,8),true,(24009/250000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 136, 115, 14, 118, 8, 38],⟨areaIndex (2,4,8),true,(234393/1000000)⟩⟩, .regular ⟨.polynomial 39,[15, 127, 125, 143, 9, 34, 108],⟨areaIndex (0,2,4),true,(113593/500000)⟩⟩,
   .regular ⟨.polynomial 40,[138, 4, 39, 124, 137, 120, 28],⟨areaIndex (0,2,7),true,(71077/250000)⟩⟩, .regular ⟨.polynomial 14,[17, 118, 11, 121, 1, 3, 108],⟨areaIndex (0,7,8),true,(66341/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66341/500000)⟩, ⟨areaIndex (0,2,7),true,(71077/250000)⟩, ⟨areaIndex (0,2,4),true,(113593/500000)⟩,
   ⟨areaIndex (2,4,8),true,(234393/1000000)⟩, ⟨areaIndex (3,7,8),true,(24009/250000)⟩, ⟨areaIndex (3,8,9),true,(58223/250000)⟩,
   ⟨areaIndex (2,7,9),true,(2342/15625)⟩, ⟨areaIndex (2,5,7),true,(216711/1000000)⟩, ⟨areaIndex (2,4,7),true,(217011/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(254193/1000000)⟩, ⟨areaIndex (0,2,5),true,(140683/1000000)⟩, ⟨areaIndex (2,4,5),true,(109909/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[121, 122, 11, 4, 17, 119, 109],⟨areaIndex (5,7,8),true,(12061/125000)⟩⟩, .regular ⟨.polynomial 16,[19, 119, 126, 138, 141, 7, 106],⟨areaIndex (3,7,9),true,(26429/125000)⟩⟩,
   .regular ⟨.polynomial 41,[3, 31, 8],⟨areaIndex (0,2,9),true,(111/500)⟩⟩, .regular ⟨.polynomial 42,[143, 30, 43],⟨areaIndex (0,3,4),false,(204931/250000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 4, 8],⟨areaIndex (0,3,7),true,(160859/500000)⟩⟩, .regular ⟨.polynomial 19,[118, 142, 3],⟨areaIndex (0,3,7),false,(96551/200000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 143, 124],⟨areaIndex (0,8,9),true,(159341/500000)⟩⟩, .regular ⟨.polynomial 48,[133, 129, 11],⟨areaIndex (2,3,8),true,(70509/250000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 46, 13],⟨areaIndex (2,3,9),true,(76179/500000)⟩⟩, .regular ⟨.polynomial 23,[131, 15, 127],⟨areaIndex (2,8,9),true,(20993/62500)⟩⟩,
   .regular ⟨.polynomial 25,[25],⟨areaIndex (1,2,5),true,(30357/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[127, 3, 151, 32, 127],⟨areaIndex (0,2,8),false,(126559/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(126559/250000)⟩, ⟨areaIndex (1,2,5),true,(30357/100000)⟩, ⟨areaIndex (2,8,9),true,(20993/62500)⟩,
   ⟨areaIndex (2,3,9),true,(76179/500000)⟩, ⟨areaIndex (2,3,8),true,(70509/250000)⟩, ⟨areaIndex (0,8,9),true,(159341/500000)⟩,
   ⟨areaIndex (0,3,7),false,(96551/200000)⟩, ⟨areaIndex (0,3,7),true,(160859/500000)⟩, ⟨areaIndex (0,3,4),false,(204931/250000)⟩,
   ⟨areaIndex (0,2,9),true,(111/500)⟩, ⟨areaIndex (3,7,9),true,(26429/125000)⟩, ⟨areaIndex (5,7,8),true,(12061/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[128, 4, 152, 33, 9, 125],⟨areaIndex (0,8,9),false,(428763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[129, 5, 153, 34, 25, 141],⟨areaIndex (3,4,8),true,(20239/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[130, 6, 154, 35, 23, 31],⟨areaIndex (3,5,8),true,(77383/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[131, 7, 155, 36, 154, 6],⟨areaIndex (3,8,9),true,(238181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[129, 14, 153, 11, 165, 31, 150],⟨areaIndex (1,2,7),true,(117877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[130, 1, 10, 157, 133, 8],⟨areaIndex (2,3,8),false,(201193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[131, 2, 11, 158, 131],⟨areaIndex (3,8,9),false,(75101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[6, 137, 156, 19, 6],⟨areaIndex (0,7,9),false,(203081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[129, 6, 23, 12, 169, 36, 167],⟨areaIndex (0,1,8),true,(41381/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[130, 7, 24, 13, 130],⟨areaIndex (3,4,8),false,(353143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[103, 7, 42, 14, 137, 18, 160],⟨areaIndex (0,4,8),false,(534601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[104, 8, 43, 15, 132, 34],⟨areaIndex (2,4,8),false,(208309/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(208309/500000)⟩, ⟨areaIndex (0,4,8),false,(534601/1000000)⟩, ⟨areaIndex (3,4,8),false,(353143/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(41381/250000)⟩, ⟨areaIndex (0,7,9),false,(203081/1000000)⟩, ⟨areaIndex (3,8,9),false,(75101/200000)⟩,
   ⟨areaIndex (2,3,8),false,(201193/500000)⟩, ⟨areaIndex (1,2,7),true,(117877/1000000)⟩, ⟨areaIndex (3,8,9),true,(238181/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(77383/500000)⟩, ⟨areaIndex (3,4,8),true,(20239/125000)⟩, ⟨areaIndex (0,8,9),false,(428763/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[6, 28, 146, 150, 133, 2],⟨areaIndex (3,4,7),false,(274619/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 144, 29, 11, 43, 27, 26],⟨areaIndex (0,2,8),true,(164491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 145, 30, 12, 43, 37, 33],⟨areaIndex (2,5,8),true,(120291/500000)⟩⟩, .support 28 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 137] ⟨areaIndex (1,2,4),true,(135401/500000)⟩,
   .regular ⟨.polynomial 0,[28, 150],⟨areaIndex (0,2,3),true,(183133/250000)⟩⟩, .regular ⟨.polynomial 1,[33, 147],⟨areaIndex (0,3,9),true,(347943/500000)⟩⟩,
   .regular ⟨.polynomial 29,[152, 29],⟨areaIndex (2,3,5),true,(348169/500000)⟩⟩, .regular ⟨.polynomial 30,[10, 171, 162],⟨areaIndex (0,1,3),true,(87881/250000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 164, 158],⟨areaIndex (1,2,3),true,(303877/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 37, 152],⟨areaIndex (3,4,7),true,(87737/250000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 38, 33],⟨areaIndex (3,5,7),true,(34729/100000)⟩⟩, .regular ⟨.polynomial 33,[37, 156, 173, 163, 115],⟨areaIndex (0,3,4),true,(8749/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(8749/31250)⟩, ⟨areaIndex (3,5,7),true,(34729/100000)⟩, ⟨areaIndex (3,4,7),true,(87737/250000)⟩,
   ⟨areaIndex (1,2,3),true,(303877/1000000)⟩, ⟨areaIndex (0,1,3),true,(87881/250000)⟩, ⟨areaIndex (2,3,5),true,(348169/500000)⟩,
   ⟨areaIndex (0,3,9),true,(347943/500000)⟩, ⟨areaIndex (0,2,3),true,(183133/250000)⟩, ⟨areaIndex (1,2,4),true,(135401/500000)⟩,
   ⟨areaIndex (2,5,8),true,(120291/500000)⟩, ⟨areaIndex (0,2,8),true,(164491/500000)⟩, ⟨areaIndex (3,4,7),false,(274619/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[8, 157, 166, 164, 148],⟨areaIndex (2,4,5),true,(2203/20000)⟩⟩, .regular ⟨.polynomial 45,[183, 6, 46, 26, 148],⟨areaIndex (0,2,5),true,(143333/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 159, 176, 7, 118],⟨areaIndex (0,3,5),true,(127597/500000)⟩⟩, .regular ⟨.polynomial 37,[165, 158, 161, 5, 145],⟨areaIndex (2,4,7),true,(220389/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[166, 39, 162, 5, 146],⟨areaIndex (2,5,7),true,(44061/200000)⟩⟩, .regular ⟨.polynomial 11,[167, 159, 163, 39, 147],⟨areaIndex (2,7,9),true,(151129/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[182, 32, 35, 34, 30],⟨areaIndex (3,8,9),true,(957/4000)⟩⟩, .regular ⟨.polynomial 13,[35, 162, 165, 29, 19],⟨areaIndex (3,7,8),true,(991/10000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 184, 163, 15, 166, 8, 38],⟨areaIndex (2,4,8),true,(237509/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 175, 173, 191, 9, 34, 156],⟨areaIndex (0,2,4),true,(114591/500000)⟩⟩,
   .regular ⟨.polynomial 40,[186, 4, 39, 172, 16, 168, 27],⟨areaIndex (0,2,7),true,(4511/15625)⟩⟩, .regular ⟨.polynomial 14,[18, 166, 11, 169, 1, 3, 156],⟨areaIndex (0,7,8),true,(33601/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(33601/250000)⟩, ⟨areaIndex (0,2,7),true,(4511/15625)⟩, ⟨areaIndex (0,2,4),true,(114591/500000)⟩,
   ⟨areaIndex (2,4,8),true,(237509/1000000)⟩, ⟨areaIndex (3,7,8),true,(991/10000)⟩, ⟨areaIndex (3,8,9),true,(957/4000)⟩,
   ⟨areaIndex (2,7,9),true,(151129/1000000)⟩, ⟨areaIndex (2,5,7),true,(44061/200000)⟩, ⟨areaIndex (2,4,7),true,(220389/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(127597/500000)⟩, ⟨areaIndex (0,2,5),true,(143333/1000000)⟩, ⟨areaIndex (2,4,5),true,(2203/20000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 15,[169, 170, 11, 4, 17, 167, 157],⟨areaIndex (5,7,8),true,(24243/250000)⟩⟩, .regular ⟨.polynomial 16,[20, 167, 41, 186, 189, 7, 37],⟨areaIndex (3,7,9),true,(53537/250000)⟩⟩,
   .regular ⟨.polynomial 50,[38, 27, 5],⟨areaIndex (0,2,4),false,(12552/15625)⟩⟩, .regular ⟨.polynomial 41,[4, 31, 9],⟨areaIndex (0,2,9),true,(14797/62500)⟩⟩,
   .regular ⟨.polynomial 42,[192, 29, 30],⟨areaIndex (0,3,4),false,(99343/125000)⟩⟩, .regular ⟨.polynomial 18,[193, 5, 9],⟨areaIndex (0,3,7),true,(40813/125000)⟩⟩,
   .regular ⟨.polynomial 19,[167, 191, 4],⟨areaIndex (0,3,7),false,(480039/1000000)⟩⟩, .regular ⟨.polynomial 21,[7, 192, 173],⟨areaIndex (0,8,9),true,(80101/250000)⟩⟩,
   .regular ⟨.polynomial 48,[182, 178, 12],⟨areaIndex (2,3,8),true,(2851/10000)⟩⟩, .regular ⟨.polynomial 49,[39, 47, 14],⟨areaIndex (2,3,9),true,(10797/62500)⟩⟩,
   .regular ⟨.polynomial 23,[180, 16, 176],⟨areaIndex (2,8,9),true,(337129/1000000)⟩⟩, .regular ⟨.polynomial 25,[26],⟨areaIndex (1,2,5),true,(303877/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(303877/1000000)⟩, ⟨areaIndex (2,8,9),true,(337129/1000000)⟩, ⟨areaIndex (2,3,9),true,(10797/62500)⟩,
   ⟨areaIndex (2,3,8),true,(2851/10000)⟩, ⟨areaIndex (0,8,9),true,(80101/250000)⟩, ⟨areaIndex (0,3,7),false,(480039/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(40813/125000)⟩, ⟨areaIndex (0,3,4),false,(99343/125000)⟩, ⟨areaIndex (0,2,9),true,(14797/62500)⟩,
   ⟨areaIndex (0,2,4),false,(12552/15625)⟩, ⟨areaIndex (3,7,9),true,(53537/250000)⟩, ⟨areaIndex (5,7,8),true,(24243/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[176, 3, 200, 34, 176],⟨areaIndex (0,2,8),false,(125793/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[177, 4, 201, 35, 9, 174],⟨areaIndex (0,8,9),false,(424469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[178, 5, 202, 36, 26, 190],⟨areaIndex (3,4,8),true,(163809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[179, 6, 203, 37, 24, 32],⟨areaIndex (3,5,8),true,(156041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[180, 7, 204, 38, 34, 6],⟨areaIndex (3,8,9),true,(60839/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[178, 15, 202, 11, 214, 32, 199],⟨areaIndex (1,2,7),true,(117913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[179, 1, 10, 206, 182, 8],⟨areaIndex (2,3,8),false,(398049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[180, 2, 11, 207, 180],⟨areaIndex (3,8,9),false,(373783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[6, 186, 205, 20, 6],⟨areaIndex (0,7,9),false,(39413/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[178, 6, 24, 12, 218, 37, 216],⟨areaIndex (0,1,8),true,(167761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[179, 7, 25, 13, 179],⟨areaIndex (3,4,8),false,(346963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[152, 7, 44, 14, 20, 18, 209],⟨areaIndex (0,4,8),false,(259653/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(259653/500000)⟩, ⟨areaIndex (3,4,8),false,(346963/1000000)⟩, ⟨areaIndex (0,1,8),true,(167761/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(39413/200000)⟩, ⟨areaIndex (3,8,9),false,(373783/1000000)⟩, ⟨areaIndex (2,3,8),false,(398049/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(117913/1000000)⟩, ⟨areaIndex (3,8,9),true,(60839/250000)⟩, ⟨areaIndex (3,5,8),true,(156041/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(163809/1000000)⟩, ⟨areaIndex (0,8,9),false,(424469/1000000)⟩, ⟨areaIndex (0,2,8),false,(125793/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[153, 8, 45, 15, 181, 35],⟨areaIndex (2,4,8),false,(412011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[6, 29, 195, 199, 182, 2],⟨areaIndex (3,4,7),false,(34019/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 193, 30, 11, 45, 28, 27],⟨areaIndex (0,2,8),true,(333097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 194, 31, 12, 44, 38, 34],⟨areaIndex (2,5,8),true,(243457/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [16, 186] ⟨areaIndex (1,2,4),true,(67769/250000)⟩, .regular ⟨.polynomial 0,[29, 199],⟨areaIndex (0,2,3),true,(367127/500000)⟩⟩,
   .regular ⟨.polynomial 1,[34, 196],⟨areaIndex (0,3,9),true,(13979/20000)⟩⟩, .regular ⟨.polynomial 29,[201, 30],⟨areaIndex (2,3,5),true,(348411/500000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 220, 211],⟨areaIndex (0,1,3),true,(353761/1000000)⟩⟩, .regular ⟨.polynomial 31,[15, 213, 207],⟨areaIndex (1,2,3),true,(303913/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 38, 201],⟨areaIndex (3,4,7),true,(355909/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 39, 34],⟨areaIndex (3,5,7),true,(352113/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(352113/1000000)⟩, ⟨areaIndex (3,4,7),true,(355909/1000000)⟩, ⟨areaIndex (1,2,3),true,(303913/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(353761/1000000)⟩, ⟨areaIndex (2,3,5),true,(348411/500000)⟩, ⟨areaIndex (0,3,9),true,(13979/20000)⟩,
   ⟨areaIndex (0,2,3),true,(367127/500000)⟩, ⟨areaIndex (1,2,4),true,(67769/250000)⟩, ⟨areaIndex (2,5,8),true,(243457/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(333097/1000000)⟩, ⟨areaIndex (3,4,7),false,(34019/62500)⟩, ⟨areaIndex (2,4,8),false,(412011/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 8,[224, 26, 5, 27, 200],⟨areaIndex (3,8,9),true,(244347/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 206, 223, 213, 165],⟨areaIndex (0,3,4),true,(140287/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 207, 216, 214, 198],⟨areaIndex (2,4,5),true,(55089/500000)⟩⟩, .regular ⟨.polynomial 45,[233, 7, 48, 27, 198],⟨areaIndex (0,2,5),true,(35941/250000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 209, 226, 8, 168],⟨areaIndex (0,3,5),true,(15967/62500)⟩⟩, .regular ⟨.polynomial 37,[215, 208, 211, 6, 195],⟨areaIndex (2,4,7),true,(55713/250000)⟩⟩,
   .regular ⟨.polynomial 46,[216, 41, 212, 6, 196],⟨areaIndex (2,5,7),true,(222939/1000000)⟩⟩, .regular ⟨.polynomial 11,[217, 209, 213, 41, 197],⟨areaIndex (2,7,9),true,(152477/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 211, 214, 29, 19],⟨areaIndex (3,7,8),true,(6333/62500)⟩⟩, .regular ⟨.polynomial 38,[3, 233, 212, 15, 215, 7, 38],⟨areaIndex (2,4,8),true,(239781/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 224, 222, 240, 8, 34, 205],⟨areaIndex (0,2,4),true,(229639/1000000)⟩⟩, .regular ⟨.polynomial 40,[235, 3, 39, 221, 16, 217, 27],⟨areaIndex (0,2,7),true,(7289/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(7289/25000)⟩, ⟨areaIndex (0,2,4),true,(229639/1000000)⟩, ⟨areaIndex (2,4,8),true,(239781/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(6333/62500)⟩, ⟨areaIndex (2,7,9),true,(152477/1000000)⟩, ⟨areaIndex (2,5,7),true,(222939/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(55713/250000)⟩, ⟨areaIndex (0,3,5),true,(15967/62500)⟩, ⟨areaIndex (0,2,5),true,(35941/250000)⟩,
   ⟨areaIndex (2,4,5),true,(55089/500000)⟩, ⟨areaIndex (0,3,4),true,(140287/500000)⟩, ⟨areaIndex (3,8,9),true,(244347/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 14,[18, 215, 10, 218, 1, 3, 205],⟨areaIndex (0,7,8),true,(67647/500000)⟩⟩, .regular ⟨.polynomial 15,[218, 219, 10, 4, 17, 216, 206],⟨areaIndex (5,7,8),true,(97309/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 216, 41, 235, 238, 6, 37],⟨areaIndex (3,7,9),true,(108293/500000)⟩⟩, .regular ⟨.polynomial 50,[38, 27, 5],⟨areaIndex (0,2,4),false,(782697/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 31, 8],⟨areaIndex (0,2,9),true,(61743/250000)⟩⟩, .regular ⟨.polynomial 42,[241, 29, 30],⟨areaIndex (0,3,4),false,(773269/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[242, 5, 9],⟨areaIndex (0,3,7),true,(164811/500000)⟩⟩, .regular ⟨.polynomial 19,[216, 240, 4],⟨areaIndex (0,3,7),false,(477601/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 241, 222],⟨areaIndex (0,8,9),true,(160647/500000)⟩⟩, .regular ⟨.polynomial 48,[231, 227, 12],⟨areaIndex (2,3,8),true,(8979/31250)⟩⟩,
   .regular ⟨.polynomial 49,[39, 47, 21],⟨areaIndex (2,3,9),true,(183427/1000000)⟩⟩, .regular ⟨.polynomial 23,[229, 15, 225],⟨areaIndex (2,8,9),true,(338477/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(338477/1000000)⟩, ⟨areaIndex (2,3,9),true,(183427/1000000)⟩, ⟨areaIndex (2,3,8),true,(8979/31250)⟩,
   ⟨areaIndex (0,8,9),true,(160647/500000)⟩, ⟨areaIndex (0,3,7),false,(477601/1000000)⟩, ⟨areaIndex (0,3,7),true,(164811/500000)⟩,
   ⟨areaIndex (0,3,4),false,(773269/1000000)⟩, ⟨areaIndex (0,2,9),true,(61743/250000)⟩, ⟨areaIndex (0,2,4),false,(782697/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(108293/500000)⟩, ⟨areaIndex (5,7,8),true,(97309/1000000)⟩, ⟨areaIndex (0,7,8),true,(67647/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[26],⟨areaIndex (1,2,5),true,(303913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[225, 3, 249, 34, 225],⟨areaIndex (0,2,8),false,(31309/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[226, 4, 250, 35, 9, 223],⟨areaIndex (0,8,9),false,(2107/5000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[227, 5, 251, 36, 25, 239],⟨areaIndex (3,4,8),true,(32943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[228, 6, 252, 37, 23, 32],⟨areaIndex (3,5,8),true,(39207/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[229, 7, 253, 38, 34, 6],⟨areaIndex (3,8,9),true,(247241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[227, 15, 251, 11, 263, 32, 248],⟨areaIndex (1,2,7),true,(117917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[228, 1, 10, 255, 231, 8],⟨areaIndex (2,3,8),false,(395791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[229, 2, 11, 256, 229],⟨areaIndex (3,8,9),false,(372893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[6, 235, 254, 20, 6],⟨areaIndex (0,7,9),false,(96553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[227, 6, 24, 12, 267, 37, 265],⟨areaIndex (0,1,8),true,(84543/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[228, 7, 25, 13, 228],⟨areaIndex (3,4,8),false,(342463/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(342463/1000000)⟩, ⟨areaIndex (0,1,8),true,(84543/500000)⟩, ⟨areaIndex (0,7,9),false,(96553/500000)⟩,
   ⟨areaIndex (3,8,9),false,(372893/1000000)⟩, ⟨areaIndex (2,3,8),false,(395791/1000000)⟩, ⟨areaIndex (1,2,7),true,(117917/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(247241/1000000)⟩, ⟨areaIndex (3,5,8),true,(39207/250000)⟩, ⟨areaIndex (3,4,8),true,(32943/200000)⟩,
   ⟨areaIndex (0,8,9),false,(2107/5000)⟩, ⟨areaIndex (0,2,8),false,(31309/62500)⟩, ⟨areaIndex (1,2,5),true,(303913/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[201, 7, 44, 14, 20, 18, 258],⟨areaIndex (0,4,8),false,(100551/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[202, 8, 45, 15, 230, 34],⟨areaIndex (2,4,8),false,(408841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[6, 29, 244, 248, 231, 2],⟨areaIndex (3,4,7),false,(54139/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 242, 30, 11, 45, 28, 27],⟨areaIndex (0,2,8),true,(8379/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 243, 31, 12, 44, 37, 33],⟨areaIndex (2,5,8),true,(122629/500000)⟩⟩, .regular ⟨.polynomial 0,[28, 247],⟨areaIndex (0,2,3),true,(91893/125000)⟩⟩,
   .regular ⟨.polynomial 1,[33, 244],⟨areaIndex (0,3,9),true,(350589/500000)⟩⟩, .regular ⟨.polynomial 29,[249, 29],⟨areaIndex (2,3,5),true,(697159/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 268, 259],⟨areaIndex (0,1,3),true,(177543/500000)⟩⟩, .regular ⟨.polynomial 31,[14, 261, 255],⟨areaIndex (1,2,3),true,(303917/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 37, 249],⟨areaIndex (3,4,7),true,(359043/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 38, 33],⟨areaIndex (3,5,7),true,(71093/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(71093/200000)⟩, ⟨areaIndex (3,4,7),true,(359043/1000000)⟩, ⟨areaIndex (1,2,3),true,(303917/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(177543/500000)⟩, ⟨areaIndex (2,3,5),true,(697159/1000000)⟩, ⟨areaIndex (0,3,9),true,(350589/500000)⟩,
   ⟨areaIndex (0,2,3),true,(91893/125000)⟩, ⟨areaIndex (2,5,8),true,(122629/500000)⟩, ⟨areaIndex (0,2,8),true,(8379/25000)⟩,
   ⟨areaIndex (3,4,7),false,(54139/100000)⟩, ⟨areaIndex (2,4,8),false,(408841/1000000)⟩, ⟨areaIndex (0,4,8),false,(100551/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 8,[272, 25, 5, 26, 248],⟨areaIndex (3,8,9),true,(247967/1000000)⟩⟩, .regular ⟨.polynomial 33,[38, 254, 271, 261, 213],⟨areaIndex (0,3,4),true,(280713/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[39, 255, 272, 262, 32],⟨areaIndex (2,4,5),true,(27771/250000)⟩⟩, .regular ⟨.polynomial 45,[281, 7, 46, 26, 246],⟨areaIndex (0,2,5),true,(14389/100000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 257, 274, 8, 216],⟨areaIndex (0,3,5),true,(63903/250000)⟩⟩, .regular ⟨.polynomial 37,[263, 256, 259, 6, 243],⟨areaIndex (2,4,7),true,(28051/125000)⟩⟩,
   .regular ⟨.polynomial 46,[264, 40, 260, 6, 244],⟨areaIndex (2,5,7),true,(224771/1000000)⟩⟩, .regular ⟨.polynomial 11,[265, 257, 261, 40, 245],⟨areaIndex (2,7,9),true,(19211/125000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 259, 262, 28, 18],⟨areaIndex (3,7,8),true,(102827/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 281, 260, 15, 263, 7, 37],⟨areaIndex (2,4,8),true,(60377/250000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 272, 270, 288, 8, 33, 253],⟨areaIndex (0,2,4),true,(114893/500000)⟩⟩, .regular ⟨.polynomial 40,[283, 3, 38, 269, 16, 265, 26],⟨areaIndex (0,2,7),true,(58667/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(58667/200000)⟩, ⟨areaIndex (0,2,4),true,(114893/500000)⟩, ⟨areaIndex (2,4,8),true,(60377/250000)⟩,
   ⟨areaIndex (3,7,8),true,(102827/1000000)⟩, ⟨areaIndex (2,7,9),true,(19211/125000)⟩, ⟨areaIndex (2,5,7),true,(224771/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28051/125000)⟩, ⟨areaIndex (0,3,5),true,(63903/250000)⟩, ⟨areaIndex (0,2,5),true,(14389/100000)⟩,
   ⟨areaIndex (2,4,5),true,(27771/250000)⟩, ⟨areaIndex (0,3,4),true,(280713/1000000)⟩, ⟨areaIndex (3,8,9),true,(247967/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 14,[18, 263, 10, 266, 1, 3, 253],⟨areaIndex (0,7,8),true,(135817/1000000)⟩⟩, .regular ⟨.polynomial 15,[266, 267, 10, 4, 17, 264, 254],⟨areaIndex (5,7,8),true,(48821/500000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 264, 40, 283, 286, 6, 36],⟨areaIndex (3,7,9),true,(218353/1000000)⟩⟩, .regular ⟨.polynomial 50,[37, 26, 5],⟨areaIndex (0,2,4),false,(762191/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4, 30, 8],⟨areaIndex (0,2,9),true,(253917/1000000)⟩⟩, .regular ⟨.polynomial 42,[289, 28, 29],⟨areaIndex (0,3,4),false,(376109/500000)⟩⟩,
   .regular ⟨.polynomial 18,[290, 5, 9],⟨areaIndex (0,3,7),true,(82911/250000)⟩⟩, .regular ⟨.polynomial 19,[264, 288, 4],⟨areaIndex (0,3,7),false,(237917/500000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 289, 270],⟨areaIndex (0,8,9),true,(321817/1000000)⟩⟩, .regular ⟨.polynomial 48,[279, 275, 12],⟨areaIndex (2,3,8),true,(288827/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[38, 46, 21],⟨areaIndex (2,3,9),true,(190653/1000000)⟩⟩, .regular ⟨.polynomial 23,[277, 15, 273],⟨areaIndex (2,8,9),true,(42461/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(42461/125000)⟩, ⟨areaIndex (2,3,9),true,(190653/1000000)⟩, ⟨areaIndex (2,3,8),true,(288827/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(321817/1000000)⟩, ⟨areaIndex (0,3,7),false,(237917/500000)⟩, ⟨areaIndex (0,3,7),true,(82911/250000)⟩,
   ⟨areaIndex (0,3,4),false,(376109/500000)⟩, ⟨areaIndex (0,2,9),true,(253917/1000000)⟩, ⟨areaIndex (0,2,4),false,(762191/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(218353/1000000)⟩, ⟨areaIndex (5,7,8),true,(48821/500000)⟩, ⟨areaIndex (0,7,8),true,(135817/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 25,[26],⟨areaIndex (1,2,5),true,(303917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[273, 3, 297, 33, 273],⟨areaIndex (0,2,8),false,(99889/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[274, 4, 298, 34, 9, 271],⟨areaIndex (0,8,9),false,(419329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[275, 5, 299, 35, 25, 287],⟨areaIndex (3,4,8),true,(165237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[276, 6, 300, 36, 23, 32],⟨areaIndex (3,5,8),true,(4917/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[277, 7, 301, 37, 34, 6],⟨areaIndex (3,8,9),true,(124961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[275, 15, 299, 11, 311, 32, 296],⟨areaIndex (1,2,7),true,(58959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[276, 1, 10, 303, 279, 8],⟨areaIndex (2,3,8),false,(24647/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[277, 2, 11, 304, 277],⟨areaIndex (3,8,9),false,(37237/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[6, 283, 302, 20, 6],⟨areaIndex (0,7,9),false,(11907/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[7, 284, 303, 21, 306, 1],⟨areaIndex (3,7,8),false,(93287/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[276, 7, 25, 13, 316, 38, 314],⟨areaIndex (0,1,8),true,(84997/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(84997/500000)⟩, ⟨areaIndex (3,7,8),false,(93287/500000)⟩, ⟨areaIndex (0,7,9),false,(11907/62500)⟩,
   ⟨areaIndex (3,8,9),false,(37237/100000)⟩, ⟨areaIndex (2,3,8),false,(24647/62500)⟩, ⟨areaIndex (1,2,7),true,(58959/500000)⟩,
   ⟨areaIndex (3,8,9),true,(124961/500000)⟩, ⟨areaIndex (3,5,8),true,(4917/31250)⟩, ⟨areaIndex (3,4,8),true,(165237/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(419329/1000000)⟩, ⟨areaIndex (0,2,8),false,(99889/200000)⟩, ⟨areaIndex (1,2,5),true,(303917/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[277, 8, 26, 14, 277],⟨areaIndex (3,4,8),false,(339237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[250, 8, 44, 15, 21, 19, 307],⟨areaIndex (0,4,8),false,(243583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[251, 9, 45, 16, 279, 35],⟨areaIndex (2,4,8),false,(406439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[7, 30, 293, 297, 280, 2],⟨areaIndex (3,4,7),false,(67429/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 291, 31, 12, 46, 29, 28],⟨areaIndex (0,2,8),true,(336377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 292, 32, 13, 45, 38, 34],⟨areaIndex (2,5,8),true,(246949/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[29, 296],⟨areaIndex (0,2,3),true,(735667/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 293],⟨areaIndex (0,3,9),true,(702677/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[298, 30],⟨areaIndex (2,3,5),true,(174373/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 317, 308],⟨areaIndex (0,1,3),true,(177997/500000)⟩⟩,
   .regular ⟨.polynomial 31,[15, 310, 304],⟨areaIndex (1,2,3),true,(151959/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 37, 19],⟨areaIndex (2,3,4),true,(173893/250000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(173893/250000)⟩, ⟨areaIndex (1,2,3),true,(151959/500000)⟩, ⟨areaIndex (0,1,3),true,(177997/500000)⟩,
   ⟨areaIndex (2,3,5),true,(174373/250000)⟩, ⟨areaIndex (0,3,9),true,(702677/1000000)⟩, ⟨areaIndex (0,2,3),true,(735667/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(246949/1000000)⟩, ⟨areaIndex (0,2,8),true,(336377/1000000)⟩, ⟨areaIndex (3,4,7),false,(67429/125000)⟩,
   ⟨areaIndex (2,4,8),false,(406439/1000000)⟩, ⟨areaIndex (0,4,8),false,(243583/500000)⟩, ⟨areaIndex (3,4,8),false,(339237/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[20, 39, 299],⟨areaIndex (3,4,7),true,(45133/125000)⟩⟩, .regular ⟨.polynomial 44,[20, 40, 35],⟨areaIndex (3,5,7),true,(357813/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[48, 28, 322, 2, 298],⟨areaIndex (3,4,8),true,(165403/1000000)⟩⟩, .regular ⟨.polynomial 8,[323, 28, 7, 29, 299],⟨areaIndex (3,8,9),true,(125207/500000)⟩⟩,
   .regular ⟨.polynomial 33,[41, 305, 322, 4, 264],⟨areaIndex (0,3,4),true,(70309/250000)⟩⟩, .regular ⟨.polynomial 33,[42, 306, 323, 5, 35],⟨areaIndex (2,4,5),true,(57203/500000)⟩⟩,
   .regular ⟨.polynomial 45,[332, 9, 49, 29, 297],⟨areaIndex (0,2,5),true,(71983/500000)⟩⟩, .regular ⟨.polynomial 36,[0, 308, 325, 10, 267],⟨areaIndex (0,3,5),true,(255737/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[314, 307, 310, 7, 21],⟨areaIndex (2,4,7),true,(226333/1000000)⟩⟩, .regular ⟨.polynomial 46,[315, 43, 311, 7, 22],⟨areaIndex (2,5,7),true,(113513/500000)⟩⟩,
   .regular ⟨.polynomial 11,[316, 308, 312, 43, 23],⟨areaIndex (2,7,9),true,(155197/1000000)⟩⟩, .regular ⟨.polynomial 13,[37, 310, 313, 8, 20],⟨areaIndex (3,7,8),true,(20787/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(20787/200000)⟩, ⟨areaIndex (2,7,9),true,(155197/1000000)⟩, ⟨areaIndex (2,5,7),true,(113513/500000)⟩,
   ⟨areaIndex (2,4,7),true,(226333/1000000)⟩, ⟨areaIndex (0,3,5),true,(255737/1000000)⟩, ⟨areaIndex (0,2,5),true,(71983/500000)⟩,
   ⟨areaIndex (2,4,5),true,(57203/500000)⟩, ⟨areaIndex (0,3,4),true,(70309/250000)⟩, ⟨areaIndex (3,8,9),true,(125207/500000)⟩,
   ⟨areaIndex (3,4,8),true,(165403/1000000)⟩, ⟨areaIndex (3,5,7),true,(357813/1000000)⟩, ⟨areaIndex (3,4,7),true,(45133/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 38,[3, 332, 311, 17, 314, 7, 40],⟨areaIndex (2,4,8),true,(48597/200000)⟩⟩, .regular ⟨.polynomial 39,[18, 323, 13, 339, 8, 36, 304],⟨areaIndex (0,2,4),true,(230151/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[334, 3, 41, 320, 18, 316, 29],⟨areaIndex (0,2,7),true,(294629/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 314, 10, 317, 1, 3, 304],⟨areaIndex (0,7,8),true,(27253/200000)⟩⟩,
   .regular ⟨.polynomial 15,[317, 318, 10, 4, 19, 315, 305],⟨areaIndex (5,7,8),true,(12277/125000)⟩⟩, .regular ⟨.polynomial 16,[22, 315, 43, 334, 337, 6, 39],⟨areaIndex (3,7,9),true,(109833/500000)⟩⟩,
   .regular ⟨.polynomial 50,[40, 28, 5],⟨areaIndex (0,2,4),false,(371813/500000)⟩⟩, .regular ⟨.polynomial 41,[4, 33, 8],⟨areaIndex (0,2,9),true,(129657/500000)⟩⟩,
   .regular ⟨.polynomial 42,[340, 30, 31],⟨areaIndex (0,3,4),false,(733403/1000000)⟩⟩, .regular ⟨.polynomial 19,[314, 338, 3],⟨areaIndex (0,3,7),false,(474521/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 339, 320],⟨areaIndex (0,8,9),true,(64453/200000)⟩⟩, .regular ⟨.polynomial 22,[49, 10, 20],⟨areaIndex (2,3,4),true,(139443/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(139443/200000)⟩, ⟨areaIndex (0,8,9),true,(64453/200000)⟩, ⟨areaIndex (0,3,7),false,(474521/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(733403/1000000)⟩, ⟨areaIndex (0,2,9),true,(129657/500000)⟩, ⟨areaIndex (0,2,4),false,(371813/500000)⟩,
   ⟨areaIndex (3,7,9),true,(109833/500000)⟩, ⟨areaIndex (5,7,8),true,(12277/125000)⟩, ⟨areaIndex (0,7,8),true,(27253/200000)⟩,
   ⟨areaIndex (0,2,7),true,(294629/1000000)⟩, ⟨areaIndex (0,2,4),true,(230151/1000000)⟩, ⟨areaIndex (2,4,8),true,(48597/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 48,[330, 326, 12],⟨areaIndex (2,3,8),true,(57987/200000)⟩⟩, .regular ⟨.polynomial 49,[41, 49, 21],⟨areaIndex (2,3,9),true,(783/4000)⟩⟩,
   .regular ⟨.polynomial 23,[328, 15, 324],⟨areaIndex (2,8,9),true,(341197/1000000)⟩⟩, .regular ⟨.polynomial 25,[28],⟨areaIndex (1,2,5),true,(151959/500000)⟩⟩,
   .regular ⟨.polynomial 26,[31],⟨areaIndex (3,4,5),false,(75627/250000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(60557/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[326, 5, 350, 37, 326],⟨areaIndex (0,2,8),false,(498337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[327, 6, 351, 38, 11, 324],⟨areaIndex (0,8,9),false,(417769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[328, 7, 352, 39, 27, 8],⟨areaIndex (3,4,8),true,(83051/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[329, 8, 353, 40, 25, 36],⟨areaIndex (3,5,8),true,(78871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[330, 9, 354, 41, 38, 8],⟨areaIndex (3,8,9),true,(50367/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[328, 0, 12, 355, 331, 9],⟨areaIndex (2,3,8),false,(12289/31250)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(12289/31250)⟩, ⟨areaIndex (3,8,9),true,(50367/200000)⟩, ⟨areaIndex (3,5,8),true,(78871/500000)⟩,
   ⟨areaIndex (3,4,8),true,(83051/500000)⟩, ⟨areaIndex (0,8,9),false,(417769/1000000)⟩, ⟨areaIndex (0,2,8),false,(498337/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(60557/200000)⟩, ⟨areaIndex (3,4,5),false,(75627/250000)⟩, ⟨areaIndex (1,2,5),true,(151959/500000)⟩,
   ⟨areaIndex (2,8,9),true,(341197/1000000)⟩, ⟨areaIndex (2,3,9),true,(783/4000)⟩, ⟨areaIndex (2,3,8),true,(57987/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[329, 1, 13, 356, 329],⟨areaIndex (3,8,9),false,(185961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[5, 335, 354, 21, 5],⟨areaIndex (0,7,9),false,(23563/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[6, 336, 355, 22, 358, 1],⟨areaIndex (3,7,8),false,(5801/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[328, 6, 26, 14, 368, 41, 366],⟨areaIndex (0,1,8),true,(170709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[329, 7, 27, 15, 329],⟨areaIndex (3,4,8),false,(84163/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[330, 8, 28, 16, 302, 342],⟨areaIndex (3,5,8),false,(160067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[331, 9, 29, 17, 12, 13],⟨areaIndex (4,5,8),false,(201753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[304, 9, 49, 18, 24, 22, 361],⟨areaIndex (0,4,8),false,(118351/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[305, 10, 50, 19, 333, 38],⟨areaIndex (2,4,8),false,(403797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[9, 33, 347, 351, 334, 4],⟨areaIndex (3,4,7),false,(268947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,2, false⟩,[0, 345, 34, 13, 51, 32, 31],⟨areaIndex (0,2,8),true,(337463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[1, 346, 35, 14, 50, 41, 37],⟨areaIndex (2,5,8),true,(62499/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(62499/250000)⟩, ⟨areaIndex (0,2,8),true,(337463/1000000)⟩, ⟨areaIndex (3,4,7),false,(268947/500000)⟩,
   ⟨areaIndex (2,4,8),false,(403797/1000000)⟩, ⟨areaIndex (0,4,8),false,(118351/250000)⟩, ⟨areaIndex (4,5,8),false,(201753/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(160067/500000)⟩, ⟨areaIndex (3,4,8),false,(84163/250000)⟩, ⟨areaIndex (0,1,8),true,(170709/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(5801/31250)⟩, ⟨areaIndex (0,7,9),false,(23563/125000)⟩, ⟨areaIndex (3,8,9),false,(185961/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 0,[32, 350],⟨areaIndex (0,2,3),true,(147223/200000)⟩⟩, .regular ⟨.polynomial 1,[37, 347],⟨areaIndex (0,3,9),true,(140757/200000)⟩⟩,
   .regular ⟨.polynomial 29,[352, 33],⟨areaIndex (2,3,5),true,(349033/500000)⟩⟩, .regular ⟨.polynomial 30,[11, 371, 362],⟨areaIndex (0,1,3),true,(356709/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[27, 39, 19],⟨areaIndex (2,3,4),true,(349511/500000)⟩⟩, .regular ⟨.polynomial 32,[20, 41, 352],⟨areaIndex (3,4,7),true,(363037/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 42, 37],⟨areaIndex (3,5,7),true,(359893/1000000)⟩⟩, .regular ⟨.polynomial 6,[50, 30, 375, 2, 351],⟨areaIndex (3,4,8),true,(41573/250000)⟩⟩,
   .regular ⟨.polynomial 8,[376, 30, 6, 31, 352],⟨areaIndex (3,8,9),true,(1261/5000)⟩⟩, .regular ⟨.polynomial 33,[43, 358, 375, 4, 27],⟨areaIndex (0,3,4),true,(142697/500000)⟩⟩,
   .regular ⟨.polynomial 33,[44, 359, 376, 5, 37],⟨areaIndex (2,4,5),true,(1841/15625)⟩⟩, .regular ⟨.polynomial 45,[385, 8, 51, 31, 350],⟨areaIndex (0,2,5),true,(72029/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(72029/500000)⟩, ⟨areaIndex (2,4,5),true,(1841/15625)⟩, ⟨areaIndex (0,3,4),true,(142697/500000)⟩,
   ⟨areaIndex (3,8,9),true,(1261/5000)⟩, ⟨areaIndex (3,4,8),true,(41573/250000)⟩, ⟨areaIndex (3,5,7),true,(359893/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(363037/1000000)⟩, ⟨areaIndex (2,3,4),true,(349511/500000)⟩, ⟨areaIndex (0,1,3),true,(356709/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349033/500000)⟩, ⟨areaIndex (0,3,9),true,(140757/200000)⟩, ⟨areaIndex (0,2,3),true,(147223/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 36,[0, 361, 378, 9, 30],⟨areaIndex (0,3,5),true,(258657/1000000)⟩⟩, .regular ⟨.polynomial 37,[367, 360, 363, 7, 22],⟨areaIndex (2,4,7),true,(22847/100000)⟩⟩,
   .regular ⟨.polynomial 46,[368, 45, 364, 7, 23],⟨areaIndex (2,5,7),true,(57377/250000)⟩⟩, .regular ⟨.polynomial 11,[369, 361, 365, 45, 24],⟨areaIndex (2,7,9),true,(78321/500000)⟩⟩,
   .regular ⟨.polynomial 13,[39, 363, 366, 8, 19],⟨areaIndex (3,7,8),true,(4203/40000)⟩⟩, .regular ⟨.polynomial 38,[3, 385, 364, 16, 367, 7, 43],⟨areaIndex (2,4,8),true,(244979/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 376, 13, 392, 8, 38, 357],⟨areaIndex (0,2,4),true,(1159/5000)⟩⟩, .regular ⟨.polynomial 40,[387, 3, 44, 373, 17, 369, 30],⟨areaIndex (0,2,7),true,(59147/200000)⟩⟩,
   .regular ⟨.polynomial 52,[378, 388, 386, 379, 394, 12, 26],⟨areaIndex (0,1,4),true,(106019/1000000)⟩⟩, .regular ⟨.polynomial 14,[20, 368, 11, 371, 2, 4, 358],⟨areaIndex (0,7,8),true,(137259/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[371, 372, 11, 5, 19, 369, 359],⟨areaIndex (5,7,8),true,(98841/1000000)⟩⟩, .regular ⟨.polynomial 16,[22, 369, 46, 388, 391, 7, 40],⟨areaIndex (3,7,9),true,(110357/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(110357/500000)⟩, ⟨areaIndex (5,7,8),true,(98841/1000000)⟩, ⟨areaIndex (0,7,8),true,(137259/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(106019/1000000)⟩, ⟨areaIndex (0,2,7),true,(59147/200000)⟩, ⟨areaIndex (0,2,4),true,(1159/5000)⟩,
   ⟨areaIndex (2,4,8),true,(244979/1000000)⟩, ⟨areaIndex (3,7,8),true,(4203/40000)⟩, ⟨areaIndex (2,7,9),true,(78321/500000)⟩,
   ⟨areaIndex (2,5,7),true,(57377/250000)⟩, ⟨areaIndex (2,4,7),true,(22847/100000)⟩, ⟨areaIndex (0,3,5),true,(258657/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[41, 28, 6],⟨areaIndex (0,2,4),false,(363381/500000)⟩⟩, .regular ⟨.polynomial 41,[5, 35, 9],⟨areaIndex (0,2,9),true,(263873/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[394, 30, 33],⟨areaIndex (0,3,4),false,(11204/15625)⟩⟩, .regular ⟨.polynomial 19,[368, 392, 3],⟨areaIndex (0,3,7),false,(473473/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 393, 374],⟨areaIndex (0,8,9),true,(323259/1000000)⟩⟩, .regular ⟨.polynomial 22,[52, 11, 21],⟨areaIndex (2,3,4),true,(350603/500000)⟩⟩,
   .regular ⟨.polynomial 22,[367, 53, 12],⟨areaIndex (3,4,8),false,(167329/500000)⟩⟩, .regular ⟨.polynomial 48,[385, 381, 14],⟨areaIndex (2,3,8),true,(11643/40000)⟩⟩,
   .regular ⟨.polynomial 49,[44, 53, 23],⟨areaIndex (2,3,9),true,(200149/1000000)⟩⟩, .regular ⟨.polynomial 23,[383, 17, 379],⟨areaIndex (2,8,9),true,(171321/500000)⟩⟩,
   .support 53 ⟨areaIndex (3,4,5), areaIndex (3,4,8), areaIndex (4,5,8), (1023/1000)⟩ [39, 3] ⟨areaIndex (3,4,5),false,(149921/500000)⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (2,4,5),false,(149397/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(149397/500000)⟩, ⟨areaIndex (3,4,5),false,(149921/500000)⟩, ⟨areaIndex (2,8,9),true,(171321/500000)⟩,
   ⟨areaIndex (2,3,9),true,(200149/1000000)⟩, ⟨areaIndex (2,3,8),true,(11643/40000)⟩, ⟨areaIndex (3,4,8),false,(167329/500000)⟩,
   ⟨areaIndex (2,3,4),true,(350603/500000)⟩, ⟨areaIndex (0,8,9),true,(323259/1000000)⟩, ⟨areaIndex (0,3,7),false,(473473/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(11204/15625)⟩, ⟨areaIndex (0,2,9),true,(263873/1000000)⟩, ⟨areaIndex (0,2,4),false,(363381/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[380, 4, 404, 37, 380],⟨areaIndex (0,2,8),false,(497197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[381, 5, 405, 38, 11, 378],⟨areaIndex (0,8,9),false,(41627/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[382, 6, 406, 39, 28, 8],⟨areaIndex (3,4,8),true,(8413/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[383, 7, 407, 40, 26, 36],⟨areaIndex (3,5,8),true,(79549/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[384, 8, 408, 41, 38, 7],⟨areaIndex (3,8,9),true,(126787/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[382, 0, 12, 409, 385, 8],⟨areaIndex (2,3,8),false,(6119/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[383, 1, 13, 410, 383],⟨areaIndex (3,8,9),false,(23183/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,9, true⟩,[5, 389, 408, 21, 5],⟨areaIndex (0,7,9),false,(186011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[6, 390, 409, 22, 412, 1],⟨areaIndex (3,7,8),false,(184411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[382, 6, 27, 13, 422, 41, 24],⟨areaIndex (0,1,8),true,(171651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[383, 7, 28, 14, 383],⟨areaIndex (3,4,8),false,(166759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[384, 8, 29, 15, 356, 396],⟨areaIndex (3,5,8),false,(316743/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(316743/1000000)⟩, ⟨areaIndex (3,4,8),false,(166759/500000)⟩, ⟨areaIndex (0,1,8),true,(171651/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(184411/1000000)⟩, ⟨areaIndex (0,7,9),false,(186011/1000000)⟩, ⟨areaIndex (3,8,9),false,(23183/62500)⟩,
   ⟨areaIndex (2,3,8),false,(6119/15625)⟩, ⟨areaIndex (3,8,9),true,(126787/500000)⟩, ⟨areaIndex (3,5,8),true,(79549/500000)⟩,
   ⟨areaIndex (3,4,8),true,(8413/50000)⟩, ⟨areaIndex (0,8,9),false,(41627/100000)⟩, ⟨areaIndex (0,2,8),false,(497197/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[385, 9, 30, 16, 12, 13],⟨areaIndex (4,5,8),false,(24909/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,4, false⟩,[358, 9, 49, 17, 24, 22, 415],⟨areaIndex (0,4,8),false,(461009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[359, 10, 50, 18, 387, 39],⟨areaIndex (2,4,8),false,(100041/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[9, 34, 401, 405, 388, 4],⟨areaIndex (3,4,7),false,(66971/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[0, 399, 35, 13, 49, 41, 37],⟨areaIndex (2,5,8),true,(126809/500000)⟩⟩, .regular ⟨.polynomial 0,[31, 403],⟨areaIndex (0,2,3),true,(737109/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 400],⟨areaIndex (0,3,9),true,(28197/40000)⟩⟩, .regular ⟨.polynomial 30,[9, 423, 414],⟨areaIndex (0,1,3),true,(357651/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 38, 17],⟨areaIndex (2,3,4),true,(352157/500000)⟩⟩, .regular ⟨.polynomial 54,[25, 4, 17],⟨areaIndex (2,3,5),true,(703791/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 41, 405],⟨areaIndex (3,4,7),true,(73267/200000)⟩⟩, .regular ⟨.polynomial 44,[19, 42, 36],⟨areaIndex (3,5,7),true,(181507/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(181507/500000)⟩, ⟨areaIndex (3,4,7),true,(73267/200000)⟩, ⟨areaIndex (2,3,5),true,(703791/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(352157/500000)⟩, ⟨areaIndex (0,1,3),true,(357651/1000000)⟩, ⟨areaIndex (0,3,9),true,(28197/40000)⟩,
   ⟨areaIndex (0,2,3),true,(737109/1000000)⟩, ⟨areaIndex (2,5,8),true,(126809/500000)⟩, ⟨areaIndex (3,4,7),false,(66971/125000)⟩,
   ⟨areaIndex (2,4,8),false,(100041/250000)⟩, ⟨areaIndex (0,4,8),false,(461009/1000000)⟩, ⟨areaIndex (4,5,8),false,(24909/125000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 55,[109, 49, 80, 3, 369],⟨areaIndex (1,2,4),true,(137741/500000)⟩⟩, .regular ⟨.polynomial 6,[51, 29, 429, 4, 405],⟨areaIndex (3,4,8),true,(42147/250000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 30, 430, 4, 406],⟨areaIndex (3,5,8),true,(79851/500000)⟩⟩, .regular ⟨.polynomial 8,[431, 30, 8, 31, 407],⟨areaIndex (3,8,9),true,(253951/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[45, 413, 430, 7, 28],⟨areaIndex (0,3,4),true,(145683/500000)⟩⟩, .regular ⟨.polynomial 33,[46, 414, 431, 8, 38],⟨areaIndex (2,4,5),true,(121411/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[440, 8, 53, 86, 405],⟨areaIndex (0,2,5),true,(36373/250000)⟩⟩, .regular ⟨.polynomial 36,[0, 416, 433, 9, 31],⟨areaIndex (0,3,5),true,(13217/50000)⟩⟩,
   .regular ⟨.polynomial 37,[422, 415, 418, 9, 23],⟨areaIndex (2,4,7),true,(115823/500000)⟩⟩, .regular ⟨.polynomial 46,[423, 46, 419, 9, 24],⟨areaIndex (2,5,7),true,(232917/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[424, 416, 420, 46, 25],⟨areaIndex (2,7,9),true,(2472/15625)⟩⟩, .regular ⟨.polynomial 47,[439, 37, 42, 39, 28],⟨areaIndex (0,2,8),true,(42447/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(42447/125000)⟩, ⟨areaIndex (2,7,9),true,(2472/15625)⟩, ⟨areaIndex (2,5,7),true,(232917/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(115823/500000)⟩, ⟨areaIndex (0,3,5),true,(13217/50000)⟩, ⟨areaIndex (0,2,5),true,(36373/250000)⟩,
   ⟨areaIndex (2,4,5),true,(121411/1000000)⟩, ⟨areaIndex (0,3,4),true,(145683/500000)⟩, ⟨areaIndex (3,8,9),true,(253951/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(79851/500000)⟩, ⟨areaIndex (3,4,8),true,(42147/250000)⟩, ⟨areaIndex (1,2,4),true,(137741/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[40, 419, 422, 10, 21],⟨areaIndex (3,7,8),true,(106827/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 441, 420, 19, 423, 8, 45],⟨areaIndex (2,4,8),true,(123757/500000)⟩⟩,
   .regular ⟨.polynomial 39,[20, 432, 17, 448, 9, 94, 413],⟨areaIndex (0,2,4),true,(58559/250000)⟩⟩, .regular ⟨.polynomial 40,[443, 4, 46, 429, 20, 425, 32],⟨areaIndex (0,2,7),true,(59491/200000)⟩⟩,
   .regular ⟨.polynomial 52,[434, 444, 442, 435, 450, 14, 28],⟨areaIndex (0,1,4),true,(26957/250000)⟩⟩, .regular ⟨.polynomial 14,[23, 424, 12, 427, 2, 4, 414],⟨areaIndex (0,7,8),true,(13877/100000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 425, 439, 428, 17, 5, 415],⟨areaIndex (1,7,8),true,(141293/1000000)⟩⟩, .regular ⟨.polynomial 15,[428, 429, 13, 6, 21, 426, 416],⟨areaIndex (5,7,8),true,(100131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[26, 426, 48, 445, 448, 9, 43],⟨areaIndex (3,7,9),true,(27739/125000)⟩⟩, .regular ⟨.polynomial 41,[5, 37, 10],⟨areaIndex (0,2,9),true,(67413/250000)⟩⟩,
   .regular ⟨.polynomial 42,[450, 32, 35],⟨areaIndex (0,3,4),false,(701527/1000000)⟩⟩, .regular ⟨.polynomial 19,[424, 448, 2],⟨areaIndex (0,3,7),false,(18891/40000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(18891/40000)⟩, ⟨areaIndex (0,3,4),false,(701527/1000000)⟩, ⟨areaIndex (0,2,9),true,(67413/250000)⟩,
   ⟨areaIndex (3,7,9),true,(27739/125000)⟩, ⟨areaIndex (5,7,8),true,(100131/1000000)⟩, ⟨areaIndex (1,7,8),true,(141293/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13877/100000)⟩, ⟨areaIndex (0,1,4),true,(26957/250000)⟩, ⟨areaIndex (0,2,7),true,(59491/200000)⟩,
   ⟨areaIndex (0,2,4),true,(58559/250000)⟩, ⟨areaIndex (2,4,8),true,(123757/500000)⟩, ⟨areaIndex (3,7,8),true,(106827/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 21,[6, 449, 430],⟨areaIndex (0,8,9),true,(32477/100000)⟩⟩, .regular ⟨.polynomial 22,[53, 11, 23],⟨areaIndex (2,3,4),true,(707177/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[423, 54, 12],⟨areaIndex (3,4,8),false,(330983/1000000)⟩⟩, .regular ⟨.polynomial 57,[55, 34, 24],⟨areaIndex (2,3,5),true,(140879/200000)⟩⟩,
   .regular ⟨.polynomial 48,[442, 438, 15],⟨areaIndex (2,3,8),true,(292827/1000000)⟩⟩, .regular ⟨.polynomial 49,[47, 55, 25],⟨areaIndex (2,3,9),true,(204977/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[440, 19, 436],⟨areaIndex (2,8,9),true,(21513/62500)⟩⟩, .support 53 ⟨areaIndex (3,4,5), areaIndex (3,4,8), areaIndex (4,5,8), (1023/1000)⟩ [42, 4] ⟨areaIndex (3,4,5),false,(147291/500000)⟩,
   .regular ⟨.polynomial 27,[6],⟨areaIndex (2,4,5),false,(292823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[437, 4, 461, 21, 437],⟨areaIndex (0,2,8),false,(99089/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[438, 5, 462, 22, 12, 435],⟨areaIndex (0,8,9),false,(82819/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[439, 6, 463, 23, 30, 9],⟨areaIndex (3,4,8),true,(85721/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(85721/500000)⟩, ⟨areaIndex (0,8,9),false,(82819/200000)⟩, ⟨areaIndex (0,2,8),false,(99089/200000)⟩,
   ⟨areaIndex (2,4,5),false,(292823/1000000)⟩, ⟨areaIndex (3,4,5),false,(147291/500000)⟩, ⟨areaIndex (2,8,9),true,(21513/62500)⟩,
   ⟨areaIndex (2,3,9),true,(204977/1000000)⟩, ⟨areaIndex (2,3,8),true,(292827/1000000)⟩, ⟨areaIndex (2,3,5),true,(140879/200000)⟩,
   ⟨areaIndex (3,4,8),false,(330983/1000000)⟩, ⟨areaIndex (2,3,4),true,(707177/1000000)⟩, ⟨areaIndex (0,8,9),true,(32477/100000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[440, 7, 464, 24, 28, 8],⟨areaIndex (3,5,8),true,(20271/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[441, 8, 465, 25, 42, 7],⟨areaIndex (3,8,9),true,(127931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[439, 0, 13, 466, 442, 8],⟨areaIndex (2,3,8),false,(194677/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[440, 1, 14, 467, 440],⟨areaIndex (3,8,9),false,(369417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[5, 446, 465, 22, 5],⟨areaIndex (0,7,8),false,(45619/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[6, 447, 466, 23, 469, 1],⟨areaIndex (3,7,8),false,(182599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[439, 6, 28, 13, 479, 46, 25],⟨areaIndex (0,1,8),true,(173323/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[440, 7, 29, 14, 440],⟨areaIndex (3,4,8),false,(329231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[413, 7, 51, 15, 441, 38],⟨areaIndex (2,4,8),false,(78831/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[6, 32, 455, 459, 482, 49, 2],⟨areaIndex (0,1,7),true,(175399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,4, true⟩,[7, 33, 456, 460, 443, 2],⟨areaIndex (3,4,7),false,(133201/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,5, true⟩,[0, 454, 34, 11, 19, 41, 37],⟨areaIndex (2,5,8),true,(259049/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(259049/1000000)⟩, ⟨areaIndex (3,4,7),false,(133201/250000)⟩, ⟨areaIndex (0,1,7),true,(175399/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(78831/200000)⟩, ⟨areaIndex (3,4,8),false,(329231/1000000)⟩, ⟨areaIndex (0,1,8),true,(173323/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(182599/1000000)⟩, ⟨areaIndex (0,7,8),false,(45619/200000)⟩, ⟨areaIndex (3,8,9),false,(369417/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(194677/500000)⟩, ⟨areaIndex (3,8,9),true,(127931/500000)⟩, ⟨areaIndex (3,5,8),true,(20271/125000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.support 58 ⟨areaIndex (1,3,4), areaIndex (3,4,5), areaIndex (1,3,5), (20164/15625)⟩ [469, 16] ⟨areaIndex (1,3,5),true,(270401/500000)⟩, .regular ⟨.polynomial 0,[31, 459],⟨areaIndex (0,2,3),true,(36931/50000)⟩⟩,
   .regular ⟨.polynomial 1,[37, 456],⟨areaIndex (0,3,9),true,(706677/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 479, 470],⟨areaIndex (0,1,3),true,(359323/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[23, 38, 16],⟨areaIndex (2,3,4),true,(711783/1000000)⟩⟩, .regular ⟨.polynomial 54,[24, 5, 16],⟨areaIndex (2,3,5),true,(178511/250000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 41, 461],⟨areaIndex (3,4,7),true,(371269/1000000)⟩⟩, .regular ⟨.polynomial 44,[18, 42, 35],⟨areaIndex (3,5,7),true,(184563/500000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 27, 484, 3, 460],⟨areaIndex (3,4,8),true,(21491/125000)⟩⟩, .regular ⟨.polynomial 7,[49, 28, 485, 3, 461],⟨areaIndex (3,5,8),true,(81593/500000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 467, 484, 479, 35],⟨areaIndex (1,4,5),true,(107193/1000000)⟩⟩, .regular ⟨.polynomial 33,[44, 468, 485, 6, 26],⟨areaIndex (0,3,4),true,(300453/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(300453/1000000)⟩, ⟨areaIndex (1,4,5),true,(107193/1000000)⟩, ⟨areaIndex (3,5,8),true,(81593/500000)⟩,
   ⟨areaIndex (3,4,8),true,(21491/125000)⟩, ⟨areaIndex (3,5,7),true,(184563/500000)⟩, ⟨areaIndex (3,4,7),true,(371269/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(178511/250000)⟩, ⟨areaIndex (2,3,4),true,(711783/1000000)⟩, ⟨areaIndex (0,1,3),true,(359323/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(706677/1000000)⟩, ⟨areaIndex (0,2,3),true,(36931/50000)⟩, ⟨areaIndex (1,3,5),true,(270401/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 33,[45, 469, 486, 7, 37],⟨areaIndex (2,4,5),true,(125411/1000000)⟩⟩, .regular ⟨.polynomial 45,[495, 7, 53, 141, 460],⟨areaIndex (0,2,5),true,(741/5000)⟩⟩,
   .regular ⟨.polynomial 36,[0, 471, 488, 8, 29],⟨areaIndex (0,3,5),true,(136923/500000)⟩⟩, .regular ⟨.polynomial 59,[17, 469, 488, 44, 22],⟨areaIndex (1,7,9),true,(129123/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[484, 474, 45, 478, 22],⟨areaIndex (1,2,7),true,(3729/31250)⟩⟩, .regular ⟨.polynomial 37,[479, 472, 475, 10, 23],⟨areaIndex (2,4,7),true,(118229/500000)⟩⟩,
   .regular ⟨.polynomial 46,[480, 46, 476, 10, 24],⟨areaIndex (2,5,7),true,(119499/500000)⟩⟩, .regular ⟨.polynomial 11,[481, 473, 477, 46, 25],⟨areaIndex (2,7,9),true,(40097/250000)⟩⟩,
   .regular ⟨.polynomial 47,[496, 37, 43, 39, 28],⟨areaIndex (0,2,8),true,(34409/100000)⟩⟩, .regular ⟨.polynomial 47,[497, 38, 44, 40, 35],⟨areaIndex (3,8,9),true,(128281/500000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 477, 480, 13, 25],⟨areaIndex (3,7,8),true,(109657/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 499, 478, 21, 481, 11, 47],⟨areaIndex (2,4,8),true,(31397/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(31397/125000)⟩, ⟨areaIndex (3,7,8),true,(109657/1000000)⟩, ⟨areaIndex (3,8,9),true,(128281/500000)⟩,
   ⟨areaIndex (0,2,8),true,(34409/100000)⟩, ⟨areaIndex (2,7,9),true,(40097/250000)⟩, ⟨areaIndex (2,5,7),true,(119499/500000)⟩,
   ⟨areaIndex (2,4,7),true,(118229/500000)⟩, ⟨areaIndex (1,2,7),true,(3729/31250)⟩, ⟨areaIndex (1,7,9),true,(129123/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(136923/500000)⟩, ⟨areaIndex (0,2,5),true,(741/5000)⟩, ⟨areaIndex (2,4,5),true,(125411/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 39,[22, 13, 19, 506, 12, 152, 471],⟨areaIndex (0,2,4),true,(29879/125000)⟩⟩, .regular ⟨.polynomial 61,[43, 507, 22, 153, 51, 24, 477],⟨areaIndex (1,5,9),true,(107703/250000)⟩⟩,
   .regular ⟨.polynomial 40,[502, 6, 49, 488, 23, 484, 34],⟨areaIndex (0,2,7),true,(150021/500000)⟩⟩, .regular ⟨.polynomial 14,[25, 482, 15, 485, 2, 4, 472],⟨areaIndex (0,7,8),true,(141271/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[485, 486, 15, 5, 22, 483, 473],⟨areaIndex (5,7,8),true,(102127/1000000)⟩⟩, .regular ⟨.polynomial 16,[27, 483, 48, 502, 505, 9, 43],⟨areaIndex (3,7,9),true,(223719/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[506, 2, 7],⟨areaIndex (0,3,7),true,(42991/125000)⟩⟩, .regular ⟨.polynomial 21,[3, 504, 485],⟨areaIndex (0,8,9),true,(327271/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 500, 494],⟨areaIndex (1,2,3),true,(19083/62500)⟩⟩, .regular ⟨.polynomial 63,[501, 17, 3],⟨areaIndex (1,3,9),true,(222921/500000)⟩⟩,
   .regular ⟨.polynomial 22,[53, 10, 25],⟨areaIndex (2,3,4),true,(715931/1000000)⟩⟩, .regular ⟨.polynomial 57,[54, 35, 25],⟨areaIndex (2,3,5),true,(357531/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(357531/500000)⟩, ⟨areaIndex (2,3,4),true,(715931/1000000)⟩, ⟨areaIndex (1,3,9),true,(222921/500000)⟩,
   ⟨areaIndex (1,2,3),true,(19083/62500)⟩, ⟨areaIndex (0,8,9),true,(327271/1000000)⟩, ⟨areaIndex (0,3,7),true,(42991/125000)⟩,
   ⟨areaIndex (3,7,9),true,(223719/1000000)⟩, ⟨areaIndex (5,7,8),true,(102127/1000000)⟩, ⟨areaIndex (0,7,8),true,(141271/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(150021/500000)⟩, ⟨areaIndex (1,5,9),true,(107703/250000)⟩, ⟨areaIndex (0,2,4),true,(29879/125000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 48,[498, 494, 13],⟨areaIndex (2,3,8),true,(295657/1000000)⟩⟩, .regular ⟨.polynomial 49,[46, 54, 15],⟨areaIndex (2,3,9),true,(26427/125000)⟩⟩,
   .regular ⟨.polynomial 23,[496, 18, 492],⟨areaIndex (2,8,9),true,(86597/250000)⟩⟩, .regular ⟨.polynomial 64,[30, 16, 494],⟨areaIndex (3,4,7),true,(74917/200000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (1,2,5),true,(19083/62500)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (3,4,5),false,(142469/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (2,4,5),false,(284069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[495, 6, 519, 22, 31, 8],⟨areaIndex (3,4,8),true,(3527/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[496, 7, 520, 23, 29, 8],⟨areaIndex (3,5,8),true,(41833/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[497, 8, 521, 24, 42, 7],⟨areaIndex (3,8,9),true,(259393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[495, 0, 14, 522, 498, 8],⟨areaIndex (2,3,8),false,(385793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[496, 1, 15, 523, 496],⟨areaIndex (3,8,9),false,(91729/250000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(91729/250000)⟩, ⟨areaIndex (2,3,8),false,(385793/1000000)⟩, ⟨areaIndex (3,8,9),true,(259393/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(41833/250000)⟩, ⟨areaIndex (3,4,8),true,(3527/20000)⟩, ⟨areaIndex (2,4,5),false,(284069/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(142469/500000)⟩, ⟨areaIndex (1,2,5),true,(19083/62500)⟩, ⟨areaIndex (3,4,7),true,(74917/200000)⟩,
   ⟨areaIndex (2,8,9),true,(86597/250000)⟩, ⟨areaIndex (2,3,9),true,(26427/125000)⟩, ⟨areaIndex (2,3,8),true,(295657/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[493, 4, 24, 11, 34, 33, 522],⟨areaIndex (0,5,8),true,(9777/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[494, 5, 25, 12, 466, 506],⟨areaIndex (3,5,8),false,(30501/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[3, 27, 508, 512, 36, 35, 1],⟨areaIndex (0,5,7),true,(22559/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[4, 28, 509, 513, 4],⟨areaIndex (2,3,7),false,(5723/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,5, true⟩,[5, 29, 510, 514, 469, 2],⟨areaIndex (3,5,7),false,(13581/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 511, 515, 497, 5],⟨areaIndex (3,7,9),false,(21529/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 25, 31, 9, 21, 13, 37],⟨areaIndex (1,2,8),true,(1199/6250)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(1199/6250)⟩, ⟨areaIndex (3,7,9),false,(21529/62500)⟩, ⟨areaIndex (3,5,7),false,(13581/25000)⟩,
   ⟨areaIndex (2,3,7),false,(5723/31250)⟩, ⟨areaIndex (0,5,7),true,(22559/125000)⟩, ⟨areaIndex (3,5,8),false,(30501/100000)⟩,
   ⟨areaIndex (0,5,8),true,(9777/62500)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(359323/1000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(36931/50000)⟩,
   ⟨areaIndex (0,2,7),true,(150021/500000)⟩, ⟨areaIndex (0,3,4),true,(300453/1000000)⟩, ⟨areaIndex (0,3,7),true,(42991/125000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(706677/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(22559/125000)⟩, ⟨areaIndex (1,2,7),true,(3729/31250)⟩, ⟨areaIndex (1,2,8),true,(1199/6250)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(222921/500000)⟩, ⟨areaIndex (1,5,9),true,(107703/250000)⟩,
   ⟨areaIndex (2,3,4),true,(715931/1000000)⟩, ⟨areaIndex (2,3,7),false,(5723/31250)⟩, ⟨areaIndex (2,3,8),true,(295657/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(385793/1000000)⟩, ⟨areaIndex (2,3,9),true,(26427/125000)⟩, ⟨areaIndex (2,4,5),false,(284069/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(31397/125000)⟩, ⟨areaIndex (2,5,7),true,(119499/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(40097/250000)⟩, ⟨areaIndex (2,8,9),true,(86597/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(142469/500000)⟩, ⟨areaIndex (3,4,7),true,(74917/200000)⟩, ⟨areaIndex (3,4,8),true,(3527/20000)⟩,
   ⟨areaIndex (3,5,8),true,(41833/250000)⟩, ⟨areaIndex (3,7,9),true,(223719/1000000)⟩, ⟨areaIndex (3,7,9),false,(21529/62500)⟩,
   ⟨areaIndex (3,8,9),true,(259393/1000000)⟩, ⟨areaIndex (3,8,9),false,(91729/250000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmmmpmStage0
