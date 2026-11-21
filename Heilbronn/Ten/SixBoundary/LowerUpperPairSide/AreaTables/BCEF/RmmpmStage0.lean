module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmpmStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(43882325211/50000000000)⟩, ⟨areaIndex (0,1,2),false,(40656465189/62500000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(347/500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480783131/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (865733549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (898855084049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (43882325211/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (40656465189/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,1,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 3 1 2 4 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 5 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 7 0 1 3 4

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 7 0 1 3 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 4 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 0 1 3 4

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (2,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,5,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((-1),[(1,4,8),(0,1,8)]), ((1023/1000),[(1,4,8)]), ((-1023/1000),[(0,4,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 5) (d := 0) (e := 1) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms26 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms27 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .plucker ⟨2,1,4,5,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 0 3 1 2 5 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (1,2,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,3,5,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((-1),[(0,2,8),(2,4,8)]), ((-1023/1000),[(0,2,8)]), ((1023/1000),[(0,2,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation43 : Relation := .fan (1,3,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,8) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 7 0 2 3 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 7 1 3 4 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 3 8 0 1 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 7 8 1 3 4 5

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,1,2,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,4,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,7,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (3,5,7,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (0,2,3) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (1,3,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (2,4,8) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 3 1 2 7 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 5 0 2 3 4

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 1 4 5 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 8 0 1 3 4

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 2 8 0 3 4 5

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 4 8 0 1 3 5

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,2,3,7)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,3,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 22],⟨areaIndex (0,7,8),false,(277797/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 33, 25],⟨areaIndex (0,1,8),false,(505647/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 18, 14],⟨areaIndex (2,3,8),false,(246867/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 9, 44, 35, 43],⟨areaIndex (0,2,8),false,(321221/500000)⟩⟩,
   .regular ⟨.polynomial 4,[44, 27, 43, 31, 6],⟨areaIndex (0,1,4),true,(139237/1000000)⟩⟩, .regular ⟨.polynomial 5,[46, 24, 43, 33, 10],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 22, 43, 35, 2],⟨areaIndex (1,2,4),true,(107907/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 31, 39, 1, 14],⟨areaIndex (2,3,8),true,(115897/500000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 21, 42, 35, 10],⟨areaIndex (0,3,4),true,(26073/200000)⟩⟩, .regular ⟨.polynomial 9,[0, 33, 41, 36, 16],⟨areaIndex (3,4,8),true,(57491/500000)⟩⟩,
   .regular ⟨.polynomial 10,[44, 34, 42, 36, 17],⟨areaIndex (3,5,8),true,(1611/15625)⟩⟩, .regular ⟨.polynomial 11,[49, 24, 45, 32, 11],⟨areaIndex (0,3,4),true,(134243/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(134243/1000000)⟩, ⟨areaIndex (3,5,8),true,(1611/15625)⟩, ⟨areaIndex (3,4,8),true,(57491/500000)⟩,
   ⟨areaIndex (0,3,4),true,(26073/200000)⟩, ⟨areaIndex (2,3,8),true,(115897/500000)⟩, ⟨areaIndex (1,2,4),true,(107907/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,1,4),true,(139237/1000000)⟩, ⟨areaIndex (0,2,8),false,(321221/500000)⟩,
   ⟨areaIndex (2,3,8),false,(246867/500000)⟩, ⟨areaIndex (0,1,8),false,(505647/1000000)⟩, ⟨areaIndex (0,7,8),false,(277797/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[47, 23, 45, 26, 11],⟨areaIndex (2,3,7),true,(15567/125000)⟩⟩, .regular ⟨.polynomial 13,[6, 45, 29, 53, 42, 1, 19],⟨areaIndex (1,4,8),true,(134123/500000)⟩⟩,
   .regular ⟨.polynomial 14,[34, 36, 3, 44, 29, 39, 11],⟨areaIndex (1,5,7),true,(40539/200000)⟩⟩, .regular ⟨.polynomial 15,[55, 31, 39, 52, 47, 8, 16],⟨areaIndex (0,1,8),true,(35669/125000)⟩⟩,
   .regular ⟨.polynomial 16,[56, 33, 4, 46, 11, 3, 19],⟨areaIndex (0,2,7),true,(21103/200000)⟩⟩, .regular ⟨.polynomial 17,[57, 31, 41, 0, 49, 47, 15],⟨areaIndex (2,3,7),true,(202967/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 48, 41, 0, 44, 35, 21],⟨areaIndex (2,5,7),true,(13227/125000)⟩⟩, .regular ⟨.polynomial 19,[59, 29, 7, 41, 14, 30, 22],⟨areaIndex (0,7,8),true,(20121/200000)⟩⟩,
   .regular ⟨.polynomial 20,[27, 4, 52],⟨areaIndex (1,3,8),false,(99859/200000)⟩⟩, .regular ⟨.polynomial 21,[24, 45, 11],⟨areaIndex (1,4,8),false,(500359/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 14, 12],⟨areaIndex (2,4,8),false,(259479/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 37, 32],⟨areaIndex (2,5,8),true,(36477/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(36477/125000)⟩, ⟨areaIndex (2,4,8),false,(259479/500000)⟩, ⟨areaIndex (1,4,8),false,(500359/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(99859/200000)⟩, ⟨areaIndex (0,7,8),true,(20121/200000)⟩, ⟨areaIndex (2,5,7),true,(13227/125000)⟩,
   ⟨areaIndex (2,3,7),true,(202967/1000000)⟩, ⟨areaIndex (0,2,7),true,(21103/200000)⟩, ⟨areaIndex (0,1,8),true,(35669/125000)⟩,
   ⟨areaIndex (1,5,7),true,(40539/200000)⟩, ⟨areaIndex (1,4,8),true,(134123/500000)⟩, ⟨areaIndex (2,3,7),true,(15567/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [53, 1] ⟨areaIndex (1,2,4),true,(68733/500000)⟩, .support 25 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [11, 23] ⟨areaIndex (0,4,8),true,(135657/1000000)⟩,
   .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [10, 4] ⟨areaIndex (0,1,4),true,(145783/1000000)⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [56, 6] ⟨areaIndex (1,2,3),true,(35707/250000)⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (1,2,5),true,(35707/250000)⟩⟩, .regular ⟨.polynomial 29,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 30,[51],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[38, 55, 63, 15, 72, 37],⟨areaIndex (0,2,8),false,(508011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[39, 56, 64, 16, 40, 36],⟨areaIndex (1,2,8),false,(606633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,4, false⟩,[40, 57, 65, 17, 6, 36],⟨areaIndex (1,4,8),false,(234461/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[41, 58, 66, 18, 72, 6],⟨areaIndex (2,3,8),true,(117877/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[42, 59, 67, 19, 72, 10, 36],⟨areaIndex (2,4,8),false,(54349/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(54349/125000)⟩, ⟨areaIndex (2,3,8),true,(117877/500000)⟩, ⟨areaIndex (1,4,8),false,(234461/500000)⟩,
   ⟨areaIndex (1,2,8),false,(606633/1000000)⟩, ⟨areaIndex (0,2,8),false,(508011/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(35707/250000)⟩, ⟨areaIndex (1,2,3),true,(35707/250000)⟩,
   ⟨areaIndex (0,1,4),true,(145783/1000000)⟩, ⟨areaIndex (0,4,8),true,(135657/1000000)⟩, ⟨areaIndex (1,2,4),true,(68733/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[43, 60, 68, 20, 72, 7, 6],⟨areaIndex (2,5,8),false,(23893/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[44, 61, 69, 21, 25, 64],⟨areaIndex (3,4,8),true,(23243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[45, 62, 70, 22, 69, 61, 51],⟨areaIndex (4,5,8),true,(94341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[40, 1, 55, 4, 80, 79, 12],⟨areaIndex (0,1,8),true,(150529/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[41, 2, 56, 5, 11, 66, 63],⟨areaIndex (1,5,8),true,(300253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[5, 51, 55, 58, 4, 2],⟨areaIndex (5,7,8),false,(253257/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[22, 64],⟨areaIndex (0,1,3),true,(140091/200000)⟩⟩, .regular ⟨.polynomial 31,[14, 59, 72, 61, 6],⟨areaIndex (1,2,4),true,(145079/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[81, 57, 75, 65, 13],⟨areaIndex (0,3,4),true,(258173/1000000)⟩⟩, .regular ⟨.polynomial 33,[81, 58, 76, 65, 14],⟨areaIndex (0,3,5),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 34,[82, 7, 77, 22, 15],⟨areaIndex (0,5,8),true,(117361/1000000)⟩⟩, .regular ⟨.polynomial 35,[32, 61, 69, 28, 5],⟨areaIndex (1,2,7),true,(11329/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11329/100000)⟩, ⟨areaIndex (0,5,8),true,(117361/1000000)⟩, ⟨areaIndex (0,3,5),true,(119593/500000)⟩,
   ⟨areaIndex (0,3,4),true,(258173/1000000)⟩, ⟨areaIndex (1,2,4),true,(145079/1000000)⟩, ⟨areaIndex (0,1,3),true,(140091/200000)⟩,
   ⟨areaIndex (5,7,8),false,(253257/1000000)⟩, ⟨areaIndex (1,5,8),true,(300253/1000000)⟩, ⟨areaIndex (0,1,8),true,(150529/500000)⟩,
   ⟨areaIndex (4,5,8),true,(94341/1000000)⟩, ⟨areaIndex (3,4,8),true,(23243/200000)⟩, ⟨areaIndex (2,5,8),false,(23893/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[80, 34, 22, 72, 46],⟨areaIndex (3,4,8),true,(124187/1000000)⟩⟩, .regular ⟨.polynomial 37,[81, 8, 2, 73, 47],⟨areaIndex (3,5,8),true,(119979/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[6, 82, 66, 7, 79, 5, 56],⟨areaIndex (1,4,8),true,(312563/1000000)⟩⟩, .regular ⟨.polynomial 38,[22, 83, 27, 8, 80, 5, 57],⟨areaIndex (1,5,8),true,(39553/125000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 69, 7, 4, 25, 34, 55],⟨areaIndex (0,2,7),true,(138627/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 67, 77, 0, 85, 5, 51],⟨areaIndex (2,3,7),true,(56539/250000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 6, 77, 0, 80, 71, 57],⟨areaIndex (2,5,7),true,(55333/500000)⟩⟩, .regular ⟨.polynomial 19,[12, 65, 10, 77, 28, 66, 58],⟨areaIndex (0,7,8),true,(28711/250000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 0, 70],⟨areaIndex (0,2,7),false,(300167/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 1, 71],⟨areaIndex (0,2,8),true,(346471/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 80, 72],⟨areaIndex (1,2,8),true,(29929/100000)⟩⟩, .regular ⟨.polynomial 21,[83, 8, 10],⟨areaIndex (1,3,4),true,(2863/4000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(2863/4000)⟩, ⟨areaIndex (1,2,8),true,(29929/100000)⟩, ⟨areaIndex (0,2,8),true,(346471/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(300167/1000000)⟩, ⟨areaIndex (0,7,8),true,(28711/250000)⟩, ⟨areaIndex (2,5,7),true,(55333/500000)⟩,
   ⟨areaIndex (2,3,7),true,(56539/250000)⟩, ⟨areaIndex (0,2,7),true,(138627/1000000)⟩, ⟨areaIndex (1,5,8),true,(39553/125000)⟩,
   ⟨areaIndex (1,4,8),true,(312563/1000000)⟩, ⟨areaIndex (3,5,8),true,(119979/1000000)⟩, ⟨areaIndex (3,4,8),true,(124187/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[63, 9, 11],⟨areaIndex (1,3,8),false,(457591/1000000)⟩⟩, .regular ⟨.polynomial 21,[64, 85, 10],⟨areaIndex (3,4,8),false,(151389/500000)⟩⟩,
   .regular ⟨.polynomial 41,[86, 10, 12],⟨areaIndex (1,3,5),true,(715403/1000000)⟩⟩, .regular ⟨.polynomial 23,[8, 77, 72],⟨areaIndex (2,5,8),true,(148333/500000)⟩⟩,
   .support 24 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [5, 28] ⟨areaIndex (1,2,4),true,(86043/500000)⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [25, 31] ⟨areaIndex (0,1,4),true,(163059/1000000)⟩,
   .support 42 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [8, 30] ⟨areaIndex (0,2,4),true,(39843/200000)⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 6] ⟨areaIndex (1,2,3),true,(20677/125000)⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (1,2,5),true,(20677/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[76, 93, 101, 29, 24, 9],⟨areaIndex (3,4,8),true,(39479/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[77, 94, 102, 30, 24, 7],⟨areaIndex (3,5,8),true,(37961/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,5,8, true⟩,[38, 85, 93, 23, 19, 7],⟨areaIndex (5,7,8),true,(93989/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(93989/1000000)⟩, ⟨areaIndex (3,5,8),true,(37961/250000)⟩, ⟨areaIndex (3,4,8),true,(39479/250000)⟩,
   ⟨areaIndex (1,2,5),true,(20677/125000)⟩, ⟨areaIndex (1,2,3),true,(20677/125000)⟩, ⟨areaIndex (0,2,4),true,(39843/200000)⟩,
   ⟨areaIndex (0,1,4),true,(163059/1000000)⟩, ⟨areaIndex (1,2,4),true,(86043/500000)⟩, ⟨areaIndex (2,5,8),true,(148333/500000)⟩,
   ⟨areaIndex (1,3,5),true,(715403/1000000)⟩, ⟨areaIndex (3,4,8),false,(151389/500000)⟩, ⟨areaIndex (1,3,8),false,(457591/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[75, 2, 21, 96, 111, 26, 103],⟨areaIndex (0,5,8),true,(14409/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[76, 3, 22, 97, 76],⟨areaIndex (1,4,8),false,(18297/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[77, 4, 23, 98, 6, 95],⟨areaIndex (2,3,8),true,(245709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[78, 5, 24, 99, 10, 76],⟨areaIndex (2,4,8),false,(51551/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,5, true⟩,[79, 6, 25, 100, 78, 89],⟨areaIndex (3,5,8),false,(30621/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[78, 7, 93, 2, 78],⟨areaIndex (2,3,8),false,(214409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[2, 88, 92, 95, 0, 8],⟨areaIndex (3,7,8),false,(199807/1000000)⟩⟩, .regular ⟨.polynomial 0,[23, 101],⟨areaIndex (0,1,3),true,(357347/500000)⟩⟩,
   .regular ⟨.polynomial 43,[104, 29, 10],⟨areaIndex (1,3,4),true,(749479/1000000)⟩⟩, .regular ⟨.polynomial 44,[105, 29, 10],⟨areaIndex (1,3,5),true,(186817/250000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 18, 11],⟨areaIndex (2,3,5),true,(694219/1000000)⟩⟩, .regular ⟨.polynomial 46,[28, 97, 11],⟨areaIndex (2,5,8),true,(59531/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(59531/200000)⟩, ⟨areaIndex (2,3,5),true,(694219/1000000)⟩, ⟨areaIndex (1,3,5),true,(186817/250000)⟩,
   ⟨areaIndex (1,3,4),true,(749479/1000000)⟩, ⟨areaIndex (0,1,3),true,(357347/500000)⟩, ⟨areaIndex (3,7,8),false,(199807/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(214409/500000)⟩, ⟨areaIndex (3,5,8),false,(30621/100000)⟩, ⟨areaIndex (2,4,8),false,(51551/125000)⟩,
   ⟨areaIndex (2,3,8),true,(245709/1000000)⟩, ⟨areaIndex (1,4,8),false,(18297/40000)⟩, ⟨areaIndex (0,5,8),true,(14409/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[39, 108, 116, 3, 91],⟨areaIndex (3,4,8),true,(16149/100000)⟩⟩, .regular ⟨.polynomial 9,[92, 23, 117, 4, 109],⟨areaIndex (0,3,4),false,(702619/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[40, 110, 118, 4, 93],⟨areaIndex (3,5,8),true,(7761/50000)⟩⟩, .regular ⟨.polynomial 47,[21, 100, 118, 6, 1],⟨areaIndex (1,4,5),true,(24157/200000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 101, 119, 109, 57],⟨areaIndex (0,3,4),true,(271467/1000000)⟩⟩, .regular ⟨.polynomial 48,[128, 6, 43, 20, 91],⟨areaIndex (0,2,5),true,(2629/25000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 103, 121, 7, 59],⟨areaIndex (0,3,5),true,(60737/250000)⟩⟩, .regular ⟨.polynomial 49,[116, 105, 113, 37, 12],⟨areaIndex (1,2,7),true,(2971/20000)⟩⟩,
   .regular ⟨.polynomial 50,[33, 7, 116, 108, 18],⟨areaIndex (2,3,8),true,(275833/1000000)⟩⟩, .regular ⟨.polynomial 51,[109, 104, 107, 8, 15],⟨areaIndex (4,7,8),true,(95531/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[29, 126, 110, 14, 35, 5, 100],⟨areaIndex (1,4,8),true,(20627/62500)⟩⟩, .regular ⟨.polynomial 38,[26, 127, 11, 15, 36, 4, 101],⟨areaIndex (1,5,8),true,(167339/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(167339/500000)⟩, ⟨areaIndex (1,4,8),true,(20627/62500)⟩, ⟨areaIndex (4,7,8),true,(95531/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(275833/1000000)⟩, ⟨areaIndex (1,2,7),true,(2971/20000)⟩, ⟨areaIndex (0,3,5),true,(60737/250000)⟩,
   ⟨areaIndex (0,2,5),true,(2629/25000)⟩, ⟨areaIndex (0,3,4),true,(271467/1000000)⟩, ⟨areaIndex (1,4,5),true,(24157/200000)⟩,
   ⟨areaIndex (3,5,8),true,(7761/50000)⟩, ⟨areaIndex (0,3,4),false,(702619/1000000)⟩, ⟨areaIndex (3,4,8),true,(16149/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 52,[134, 118, 128, 4, 38, 121, 18],⟨areaIndex (0,1,7),true,(257869/1000000)⟩⟩, .regular ⟨.polynomial 15,[17, 113, 121, 30, 129, 32, 98],⟨areaIndex (0,1,8),true,(313011/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[18, 115, 9, 6, 32, 44, 101],⟨areaIndex (0,2,7),true,(160643/1000000)⟩⟩, .regular ⟨.polynomial 17,[19, 113, 123, 0, 131, 7, 97],⟨areaIndex (2,3,7),true,(247407/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[113, 8, 12, 0, 18, 117, 103],⟨areaIndex (2,5,7),true,(126567/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 115, 16, 9, 125, 118, 27],⟨areaIndex (2,3,7),true,(130773/500000)⟩⟩,
   .regular ⟨.polynomial 54,[14, 134, 133, 126, 141, 17, 25],⟨areaIndex (0,1,4),true,(85233/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 9, 14, 125, 0, 114, 106],⟨areaIndex (0,7,8),true,(15287/125000)⟩⟩,
   .regular ⟨.polynomial 55,[117, 126, 16, 115, 22, 10, 107],⟨areaIndex (5,7,8),true,(102051/1000000)⟩⟩, .regular ⟨.polynomial 56,[8, 48, 13],⟨areaIndex (0,1,2),true,(26563/250000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 2, 120],⟨areaIndex (0,2,8),true,(375939/1000000)⟩⟩, .regular ⟨.polynomial 57,[48, 12, 31],⟨areaIndex (1,2,4),true,(108457/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(108457/500000)⟩, ⟨areaIndex (0,2,8),true,(375939/1000000)⟩, ⟨areaIndex (0,1,2),true,(26563/250000)⟩,
   ⟨areaIndex (5,7,8),true,(102051/1000000)⟩, ⟨areaIndex (0,7,8),true,(15287/125000)⟩, ⟨areaIndex (0,1,4),true,(85233/500000)⟩,
   ⟨areaIndex (2,3,7),true,(130773/500000)⟩, ⟨areaIndex (2,5,7),true,(126567/1000000)⟩, ⟨areaIndex (2,3,7),true,(247407/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(160643/1000000)⟩, ⟨areaIndex (0,1,8),true,(313011/1000000)⟩, ⟨areaIndex (0,1,7),true,(257869/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 40,[16, 130, 122],⟨areaIndex (1,2,8),true,(6691/20000)⟩⟩, .regular ⟨.polynomial 21,[133, 14, 24],⟨areaIndex (1,3,4),true,(385261/500000)⟩⟩,
   .regular ⟨.polynomial 21,[113, 134, 25],⟨areaIndex (1,4,8),false,(453851/1000000)⟩⟩, .regular ⟨.polynomial 21,[114, 16, 26],⟨areaIndex (1,3,8),false,(402819/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[115, 136, 17],⟨areaIndex (3,4,8),false,(285309/1000000)⟩⟩, .regular ⟨.polynomial 41,[137, 17, 26],⟨areaIndex (1,3,5),true,(384449/500000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 130, 29],⟨areaIndex (2,3,4),true,(716323/1000000)⟩⟩, .regular ⟨.polynomial 58,[132, 129, 21],⟨areaIndex (2,4,8),true,(281531/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15, 130, 11],⟨areaIndex (2,5,8),true,(160809/500000)⟩⟩, .regular ⟨.polynomial 59,[30, 128, 12],⟨areaIndex (3,5,7),true,(350271/1000000)⟩⟩,
   .support 25 ⟨areaIndex (1,4,8), areaIndex (0,1,8), areaIndex (0,4,8), (1023/1000)⟩ [23, 116] ⟨areaIndex (0,4,8),true,(20863/125000)⟩, .support 26 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [21, 8] ⟨areaIndex (0,1,4),true,(2721/15625)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(2721/15625)⟩, ⟨areaIndex (0,4,8),true,(20863/125000)⟩, ⟨areaIndex (3,5,7),true,(350271/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(160809/500000)⟩, ⟨areaIndex (2,4,8),true,(281531/1000000)⟩, ⟨areaIndex (2,3,4),true,(716323/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(384449/500000)⟩, ⟨areaIndex (3,4,8),false,(285309/1000000)⟩, ⟨areaIndex (1,3,8),false,(402819/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(453851/1000000)⟩, ⟨areaIndex (1,3,4),true,(385261/500000)⟩, ⟨areaIndex (1,2,8),true,(6691/20000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 42 ⟨areaIndex (0,2,8), areaIndex (2,4,8), areaIndex (0,2,4), (1023/1000)⟩ [13, 44] ⟨areaIndex (0,2,4),true,(3506/15625)⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [12, 9] ⟨areaIndex (1,2,3),true,(3169/15625)⟩,
   .regular ⟨.polynomial 28,[0],⟨areaIndex (1,2,5),true,(3169/15625)⟩⟩, .regular ⟨.polynomial 30,[8],⟨areaIndex (2,4,5),false,(283677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[131, 148, 156, 26, 18, 130],⟨areaIndex (0,2,8),false,(506607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[132, 149, 157, 27, 35, 2, 95],⟨areaIndex (2,5,8),false,(467637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[133, 150, 158, 28, 37, 16],⟨areaIndex (3,4,8),true,(83973/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[134, 151, 159, 29, 36, 13],⟨areaIndex (3,5,8),true,(39677/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[135, 152, 160, 30, 159, 40, 141],⟨areaIndex (4,5,8),true,(11993/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[4, 143, 25, 30, 4],⟨areaIndex (0,2,7),false,(291311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[5, 144, 26, 31, 11, 14],⟨areaIndex (4,7,8),true,(98601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,5,8, true⟩,[6, 145, 27, 32, 58, 14],⟨areaIndex (5,7,8),true,(10409/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(10409/100000)⟩, ⟨areaIndex (4,7,8),true,(98601/1000000)⟩, ⟨areaIndex (0,2,7),false,(291311/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(11993/125000)⟩, ⟨areaIndex (3,5,8),true,(39677/250000)⟩, ⟨areaIndex (3,4,8),true,(83973/500000)⟩,
   ⟨areaIndex (2,5,8),false,(467637/1000000)⟩, ⟨areaIndex (0,2,8),false,(506607/1000000)⟩, ⟨areaIndex (2,4,5),false,(283677/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3169/15625)⟩, ⟨areaIndex (1,2,3),true,(3169/15625)⟩, ⟨areaIndex (0,2,4),true,(3506/15625)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,1,3, true⟩,[135, 5, 37, 156, 135],⟨areaIndex (1,3,8),false,(396363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[136, 6, 38, 157, 136],⟨areaIndex (1,4,8),false,(89479/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[137, 7, 39, 158, 26, 135],⟨areaIndex (2,4,8),false,(392351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,5, true⟩,[138, 8, 40, 159, 137, 148],⟨areaIndex (3,5,8),false,(286869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[3, 147, 158, 161, 16, 47, 17],⟨areaIndex (0,4,7),true,(12071/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[138, 10, 21, 44, 15, 140],⟨areaIndex (1,3,8),false,(390667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[139, 11, 22, 45, 15, 24, 50],⟨areaIndex (1,5,8),true,(17373/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[140, 12, 23, 46, 140],⟨areaIndex (2,3,8),false,(416257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[110, 22, 39, 38, 146, 49],⟨areaIndex (0,3,7),false,(44417/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[6, 10, 155, 158, 1, 14],⟨areaIndex (3,7,8),false,(44779/250000)⟩⟩,
   .regular ⟨.polynomial 0,[38, 164],⟨areaIndex (0,1,3),true,(361073/500000)⟩⟩, .regular ⟨.polynomial 60,[36, 175, 50],⟨areaIndex (0,2,3),true,(186193/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(186193/250000)⟩, ⟨areaIndex (0,1,3),true,(361073/500000)⟩, ⟨areaIndex (3,7,8),false,(44779/250000)⟩,
   ⟨areaIndex (0,3,7),false,(44417/100000)⟩, ⟨areaIndex (2,3,8),false,(416257/1000000)⟩, ⟨areaIndex (1,5,8),true,(17373/50000)⟩,
   ⟨areaIndex (1,3,8),false,(390667/1000000)⟩, ⟨areaIndex (0,4,7),true,(12071/62500)⟩, ⟨areaIndex (3,5,8),false,(286869/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(392351/1000000)⟩, ⟨areaIndex (1,4,8),false,(89479/200000)⟩, ⟨areaIndex (1,3,8),false,(396363/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 43,[168, 49, 17],⟨areaIndex (1,3,4),true,(388489/500000)⟩⟩, .regular ⟨.polynomial 44,[169, 6, 17],⟨areaIndex (1,3,5),true,(49073/62500)⟩⟩,
   .regular ⟨.polynomial 61,[8, 168, 157],⟨areaIndex (1,3,7),false,(204667/1000000)⟩⟩, .regular ⟨.polynomial 2,[54, 31, 20],⟨areaIndex (2,3,4),true,(72531/100000)⟩⟩,
   .regular ⟨.polynomial 45,[55, 31, 20],⟨areaIndex (2,3,5),true,(756159/1000000)⟩⟩, .regular ⟨.polynomial 62,[166, 163, 18],⟨areaIndex (2,4,8),true,(284601/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[49, 164, 18],⟨areaIndex (2,5,8),true,(323657/1000000)⟩⟩, .regular ⟨.polynomial 9,[62, 175, 183, 6, 158],⟨areaIndex (3,4,8),true,(16863/100000)⟩⟩,
   .regular ⟨.polynomial 9,[159, 39, 184, 7, 176],⟨areaIndex (0,3,4),false,(1277/2000)⟩⟩, .regular ⟨.polynomial 10,[62, 177, 185, 7, 160],⟨areaIndex (3,5,8),true,(10027/62500)⟩⟩,
   .regular ⟨.polynomial 47,[34, 167, 185, 9, 1],⟨areaIndex (1,4,5),true,(69267/500000)⟩⟩, .regular ⟨.polynomial 32,[34, 168, 186, 7, 31],⟨areaIndex (0,3,4),true,(62269/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(62269/200000)⟩, ⟨areaIndex (1,4,5),true,(69267/500000)⟩, ⟨areaIndex (3,5,8),true,(10027/62500)⟩,
   ⟨areaIndex (0,3,4),false,(1277/2000)⟩, ⟨areaIndex (3,4,8),true,(16863/100000)⟩, ⟨areaIndex (2,5,8),true,(323657/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(284601/1000000)⟩, ⟨areaIndex (2,3,5),true,(756159/1000000)⟩, ⟨areaIndex (2,3,4),true,(72531/100000)⟩,
   ⟨areaIndex (1,3,7),false,(204667/1000000)⟩, ⟨areaIndex (1,3,5),true,(49073/62500)⟩, ⟨areaIndex (1,3,4),true,(388489/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 32,[35, 169, 187, 8, 3],⟨areaIndex (2,4,5),true,(69163/500000)⟩⟩, .regular ⟨.polynomial 48,[196, 8, 66, 34, 159],⟨areaIndex (0,2,5),true,(120783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 171, 189, 9, 34],⟨areaIndex (0,3,5),true,(143747/500000)⟩⟩, .regular ⟨.polynomial 63,[22, 173, 55, 176, 29],⟨areaIndex (4,7,8),true,(1007/10000)⟩⟩,
   .regular ⟨.polynomial 49,[185, 174, 182, 58, 18],⟨areaIndex (1,2,7),true,(92043/500000)⟩⟩, .regular ⟨.polynomial 50,[52, 9, 185, 11, 27],⟨areaIndex (2,3,8),true,(303577/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[186, 2, 184, 10, 28],⟨areaIndex (3,7,8),true,(1957/20000)⟩⟩, .regular ⟨.polynomial 51,[13, 0, 177, 11, 23],⟨areaIndex (4,7,8),true,(1634/15625)⟩⟩,
   .regular ⟨.polynomial 13,[30, 170, 56, 196, 55, 8, 21],⟨areaIndex (2,4,8),false,(384701/1000000)⟩⟩, .regular ⟨.polynomial 13,[57, 197, 15, 22, 56, 9, 171],⟨areaIndex (1,4,8),true,(183487/500000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 198, 15, 23, 57, 7, 172],⟨areaIndex (1,5,8),true,(24251/62500)⟩⟩, .regular ⟨.polynomial 65,[6, 199, 181, 24, 189, 23, 26],⟨areaIndex (1,2,8),true,(172843/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(172843/500000)⟩, ⟨areaIndex (1,5,8),true,(24251/62500)⟩, ⟨areaIndex (1,4,8),true,(183487/500000)⟩,
   ⟨areaIndex (2,4,8),false,(384701/1000000)⟩, ⟨areaIndex (4,7,8),true,(1634/15625)⟩, ⟨areaIndex (3,7,8),true,(1957/20000)⟩,
   ⟨areaIndex (2,3,8),true,(303577/1000000)⟩, ⟨areaIndex (1,2,7),true,(92043/500000)⟩, ⟨areaIndex (4,7,8),true,(1007/10000)⟩,
   ⟨areaIndex (0,3,5),true,(143747/500000)⟩, ⟨areaIndex (0,2,5),true,(120783/1000000)⟩, ⟨areaIndex (2,4,5),true,(69163/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 66,[24, 13, 20, 207, 12, 45, 170],⟨areaIndex (0,2,4),true,(47219/200000)⟩⟩, .regular ⟨.polynomial 52,[25, 191, 201, 8, 62, 194, 29],⟨areaIndex (0,1,7),true,(291517/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[27, 20, 194, 1, 202, 62, 171],⟨areaIndex (0,1,8),true,(168393/500000)⟩⟩, .regular ⟨.polynomial 16,[28, 188, 15, 10, 51, 69, 174],⟨areaIndex (0,2,7),true,(190107/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 186, 20, 11, 196, 189, 38],⟨areaIndex (2,3,7),true,(28889/100000)⟩⟩, .regular ⟨.polynomial 67,[18, 187, 44, 12, 6, 190, 39],⟨areaIndex (2,5,7),true,(148931/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[31, 24, 18, 6, 54, 12, 177],⟨areaIndex (0,2,8),true,(409259/1000000)⟩⟩, .regular ⟨.polynomial 69,[188, 0, 206, 13, 16, 25, 49],⟨areaIndex (0,3,4),true,(31673/100000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 208, 207, 200, 215, 24, 40],⟨areaIndex (0,1,4),true,(47507/250000)⟩⟩, .regular ⟨.polynomial 70,[34, 48, 18, 11, 216, 25, 179],⟨areaIndex (0,4,8),true,(192361/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[35, 14, 2, 200, 1, 15, 181],⟨areaIndex (0,7,8),true,(138167/1000000)⟩⟩, .regular ⟨.polynomial 55,[192, 201, 24, 16, 33, 15, 182],⟨areaIndex (5,7,8),true,(58319/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(58319/500000)⟩, ⟨areaIndex (0,7,8),true,(138167/1000000)⟩, ⟨areaIndex (0,4,8),true,(192361/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(47507/250000)⟩, ⟨areaIndex (0,3,4),true,(31673/100000)⟩, ⟨areaIndex (0,2,8),true,(409259/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(148931/1000000)⟩, ⟨areaIndex (2,3,7),true,(28889/100000)⟩, ⟨areaIndex (0,2,7),true,(190107/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(168393/500000)⟩, ⟨areaIndex (0,1,7),true,(291517/1000000)⟩, ⟨areaIndex (0,2,4),true,(47219/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 56,[10, 50, 19],⟨areaIndex (0,1,2),true,(46073/250000)⟩⟩, .regular ⟨.polynomial 71,[20, 34, 8],⟨areaIndex (1,2,3),true,(268309/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 16, 17],⟨areaIndex (1,2,4),true,(327959/1000000)⟩⟩, .regular ⟨.polynomial 21,[207, 17, 31],⟨areaIndex (1,3,4),true,(203651/250000)⟩⟩,
   .regular ⟨.polynomial 41,[208, 17, 30],⟨areaIndex (1,3,5),true,(103431/125000)⟩⟩, .regular ⟨.polynomial 72,[210, 207, 22],⟨areaIndex (1,3,8),true,(5677/20000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 36, 34],⟨areaIndex (2,3,4),true,(94601/125000)⟩⟩, .regular ⟨.polynomial 58,[204, 201, 23],⟨areaIndex (2,4,8),true,(18161/62500)⟩⟩,
   .regular ⟨.polynomial 23,[14, 202, 8],⟨areaIndex (2,5,8),true,(358569/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (1,2,5),true,(268309/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[3],⟨areaIndex (2,4,5),false,(30399/125000)⟩⟩, .regular ⟨.polynomial 30,[34],⟨areaIndex (2,3,4),false,(430837/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(430837/500000)⟩, ⟨areaIndex (2,4,5),false,(30399/125000)⟩, ⟨areaIndex (1,2,5),true,(268309/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(358569/1000000)⟩, ⟨areaIndex (2,4,8),true,(18161/62500)⟩, ⟨areaIndex (2,3,4),true,(94601/125000)⟩,
   ⟨areaIndex (1,3,8),true,(5677/20000)⟩, ⟨areaIndex (1,3,5),true,(103431/125000)⟩, ⟨areaIndex (1,3,4),true,(203651/250000)⟩,
   ⟨areaIndex (1,2,4),true,(327959/1000000)⟩, ⟨areaIndex (1,2,3),true,(268309/1000000)⟩, ⟨areaIndex (0,1,2),true,(46073/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[199, 6, 224, 21, 11, 198],⟨areaIndex (0,2,8),false,(49337/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,4, false⟩,[200, 7, 225, 22, 17, 9],⟨areaIndex (3,4,8),true,(188757/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[201, 8, 226, 23, 35, 9],⟨areaIndex (3,5,8),true,(90331/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[202, 9, 227, 24, 226, 40, 208],⟨areaIndex (4,5,8),true,(3913/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,8, true⟩,[3, 210, 17, 24, 18, 8],⟨areaIndex (4,7,8),true,(23527/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[200, 3, 31, 11, 200],⟨areaIndex (1,4,8),false,(210867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[201, 4, 32, 12, 15, 6],⟨areaIndex (2,4,8),false,(42139/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[202, 5, 33, 13, 202],⟨areaIndex (3,4,8),false,(243517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,5, true⟩,[203, 6, 34, 14, 202, 213],⟨areaIndex (3,5,8),false,(48019/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[9, 7, 13, 39, 11, 16, 46],⟨areaIndex (1,5,8),true,(399279/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[3, 5, 216, 219, 10, 2],⟨areaIndex (3,4,7),false,(45343/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[4, 6, 217, 220, 173, 216, 2],⟨areaIndex (3,5,7),false,(447147/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(447147/1000000)⟩, ⟨areaIndex (3,4,7),false,(45343/100000)⟩, ⟨areaIndex (1,5,8),true,(399279/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(48019/200000)⟩, ⟨areaIndex (3,4,8),false,(243517/1000000)⟩, ⟨areaIndex (2,4,8),false,(42139/125000)⟩,
   ⟨areaIndex (1,4,8),false,(210867/500000)⟩, ⟨areaIndex (4,7,8),true,(23527/200000)⟩, ⟨areaIndex (4,5,8),true,(3913/40000)⟩,
   ⟨areaIndex (3,5,8),true,(90331/500000)⟩, ⟨areaIndex (3,4,8),true,(188757/1000000)⟩, ⟨areaIndex (0,2,8),false,(49337/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[1, 7, 41, 10, 217, 0],⟨areaIndex (3,5,8),false,(214579/1000000)⟩⟩, .regular ⟨.polynomial 44,[19, 3, 10],⟨areaIndex (1,3,5),true,(863791/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[44, 17, 11],⟨areaIndex (2,3,5),true,(105351/125000)⟩⟩, .regular ⟨.polynomial 62,[224, 221, 10],⟨areaIndex (2,4,8),true,(60727/200000)⟩⟩,
   .regular ⟨.polynomial 73,[214, 3, 240, 1, 46],⟨areaIndex (0,3,5),false,(377151/1000000)⟩⟩, .regular ⟨.polynomial 74,[11, 18, 26, 13, 1],⟨areaIndex (1,4,5),false,(5803/25000)⟩⟩,
   .regular ⟨.polynomial 75,[249, 223, 241, 4, 0],⟨areaIndex (0,3,5),true,(191671/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(191671/500000)⟩, ⟨areaIndex (1,4,5),false,(5803/25000)⟩, ⟨areaIndex (0,3,5),false,(377151/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(60727/200000)⟩, ⟨areaIndex (2,3,5),true,(105351/125000)⟩, ⟨areaIndex (1,3,5),true,(863791/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(214579/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,3,5)) (low := (191671/500000))
    (high := (377151/1000000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmpmStage0
