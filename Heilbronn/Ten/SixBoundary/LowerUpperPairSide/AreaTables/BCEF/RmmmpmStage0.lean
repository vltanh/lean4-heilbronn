module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmStage0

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881867/1000000)⟩, ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(43882325211/50000000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(101144915951/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (990173713/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881867/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (101144915951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 1 2 3 5 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 4 5 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 5 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 5 0 3 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,3,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (0,1,3) 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,3,4) 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,5) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 0 7 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 3 0 2 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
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

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 2 4 0 3 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 4 8 1 2 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 1 3 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,2,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 38, 20],⟨areaIndex (0,3,7),false,(89107/125000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 20],⟨areaIndex (0,2,8),false,(89107/125000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 14, 40, 21, 0],⟨areaIndex (2,3,7),true,(6417/62500)⟩⟩, .regular ⟨.polynomial 3,[43, 10, 36, 0, 2],⟨areaIndex (2,3,8),true,(51967/500000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 47, 17, 46, 0, 45, 4],⟨areaIndex (0,1,8),true,(99999/1000000)⟩⟩, .regular ⟨.polynomial 5,[22, 29, 19, 31, 21, 30, 8],⟨areaIndex (4,5,7),true,(130513/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[20, 29, 18, 31, 19, 30, 9],⟨areaIndex (5,7,8),true,(26397/250000)⟩⟩, .regular ⟨.polynomial 7,[43, 21, 17, 46, 41, 24, 7],⟨areaIndex (0,4,7),true,(58859/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 41, 31],⟨areaIndex (0,1,3),true,(285999/1000000)⟩⟩, .regular ⟨.polynomial 9,[38, 33, 6],⟨areaIndex (1,2,3),true,(9021/31250)⟩⟩,
   .regular ⟨.polynomial 10,[6, 25, 19],⟨areaIndex (2,3,4),true,(144967/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 25, 5],⟨areaIndex (2,4,5),true,(316513/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(316513/1000000)⟩, ⟨areaIndex (2,3,4),true,(144967/500000)⟩, ⟨areaIndex (1,2,3),true,(9021/31250)⟩,
   ⟨areaIndex (0,1,3),true,(285999/1000000)⟩, ⟨areaIndex (0,4,7),true,(58859/500000)⟩, ⟨areaIndex (5,7,8),true,(26397/250000)⟩,
   ⟨areaIndex (4,5,7),true,(130513/1000000)⟩, ⟨areaIndex (0,1,8),true,(99999/1000000)⟩, ⟨areaIndex (2,3,8),true,(51967/500000)⟩,
   ⟨areaIndex (2,3,7),true,(6417/62500)⟩, ⟨areaIndex (0,2,8),false,(89107/125000)⟩, ⟨areaIndex (0,3,7),false,(89107/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 24, 5],⟨areaIndex (2,5,8),true,(72897/250000)⟩⟩, .regular ⟨.polynomial 13,[24],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 14,[3],⟨areaIndex (2,4,5),false,(355033/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[21, 38, 48, 10, 58, 20],⟨areaIndex (0,2,8),false,(349253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[22, 39, 49, 11, 56, 6],⟨areaIndex (2,3,8),true,(104129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[22, 14, 51, 55, 49, 5, 28],⟨areaIndex (4,5,7),true,(162377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[22, 34, 10, 56, 23, 54],⟨areaIndex (0,3,7),false,(349303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 31, 49, 57, 59, 2],⟨areaIndex (2,3,7),true,(106263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[1, 27, 50, 53, 60, 0],⟨areaIndex (2,3,8),true,(26633/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 29, 8, 0, 64, 12, 62],⟨areaIndex (0,1,8),true,(77523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[7, 4, 36, 38, 27, 58, 57],⟨areaIndex (0,3,7),false,(25519/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 5, 37, 39, 12, 44],⟨areaIndex (2,3,7),true,(128869/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(128869/1000000)⟩, ⟨areaIndex (0,3,7),false,(25519/40000)⟩, ⟨areaIndex (0,1,8),true,(77523/500000)⟩,
   ⟨areaIndex (2,3,8),true,(26633/250000)⟩, ⟨areaIndex (2,3,7),true,(106263/1000000)⟩, ⟨areaIndex (0,3,7),false,(349303/500000)⟩,
   ⟨areaIndex (4,5,7),true,(162377/1000000)⟩, ⟨areaIndex (2,3,8),true,(104129/1000000)⟩, ⟨areaIndex (0,2,8),false,(349253/500000)⟩,
   ⟨areaIndex (2,4,5),false,(355033/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,5,8),true,(72897/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 6, 38, 40, 10, 35],⟨areaIndex (3,5,7),false,(328617/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 18, 32, 33, 46, 1],⟨areaIndex (2,3,8),true,(116437/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4, 59, 49],⟨areaIndex (0,1,3),true,(170523/500000)⟩⟩, .regular ⟨.polynomial 16,[1, 42, 36],⟨areaIndex (2,3,4),true,(302437/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[44, 42, 10],⟨areaIndex (2,4,5),true,(348377/1000000)⟩⟩, .regular ⟨.polynomial 18,[1, 43, 50, 45, 14],⟨areaIndex (2,3,7),true,(130507/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[70, 37, 63, 0, 7],⟨areaIndex (2,3,8),true,(120191/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 42, 63, 52, 16],⟨areaIndex (0,3,5),true,(25769/250000)⟩⟩,
   .regular ⟨.polynomial 20,[4, 63, 43, 70, 3, 66, 18],⟨areaIndex (0,4,7),true,(147709/1000000)⟩⟩, .regular ⟨.polynomial 21,[71, 56, 45, 6, 70, 57, 36],⟨areaIndex (0,7,8),true,(1493/15625)⟩⟩,
   .regular ⟨.polynomial 22,[72, 1, 50],⟨areaIndex (0,2,4),true,(333709/1000000)⟩⟩, .regular ⟨.polynomial 23,[68, 1, 42],⟨areaIndex (0,3,7),true,(17597/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(17597/62500)⟩, ⟨areaIndex (0,2,4),true,(333709/1000000)⟩, ⟨areaIndex (0,7,8),true,(1493/15625)⟩,
   ⟨areaIndex (0,4,7),true,(147709/1000000)⟩, ⟨areaIndex (0,3,5),true,(25769/250000)⟩, ⟨areaIndex (2,3,8),true,(120191/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(130507/1000000)⟩, ⟨areaIndex (2,4,5),true,(348377/1000000)⟩, ⟨areaIndex (2,3,4),true,(302437/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(170523/500000)⟩, ⟨areaIndex (2,3,8),true,(116437/1000000)⟩, ⟨areaIndex (3,5,7),false,(328617/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 9,[65, 60, 6],⟨areaIndex (1,2,3),true,(316507/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 52, 46],⟨areaIndex (2,3,4),true,(306191/1000000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [48, 15] ⟨areaIndex (0,3,4),true,(52503/500000)⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(316507/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(693809/1000000)⟩⟩, .regular ⟨.polynomial 14,[12],⟨areaIndex (2,3,4),false,(651623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[47, 12, 6, 80, 74, 13, 53],⟨areaIndex (4,5,7),true,(2703/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[46, 13, 67, 72, 84, 82, 11],⟨areaIndex (0,5,7),true,(1887/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 58, 60, 49, 5, 12],⟨areaIndex (0,3,7),false,(314997/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 59, 61, 7, 66],⟨areaIndex (2,3,7),true,(33517/250000)⟩⟩,
   .regular ⟨.polynomial 26,[75, 70, 0],⟨areaIndex (1,2,3),true,(80017/250000)⟩⟩, .regular ⟨.polynomial 17,[63, 61, 4],⟨areaIndex (2,4,5),true,(22437/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(22437/62500)⟩, ⟨areaIndex (1,2,3),true,(80017/250000)⟩, ⟨areaIndex (2,3,7),true,(33517/250000)⟩,
   ⟨areaIndex (0,3,7),false,(314997/500000)⟩, ⟨areaIndex (0,5,7),true,(1887/20000)⟩, ⟨areaIndex (4,5,7),true,(2703/15625)⟩,
   ⟨areaIndex (2,3,4),false,(651623/1000000)⟩, ⟨areaIndex (2,4,5),false,(693809/1000000)⟩, ⟨areaIndex (1,2,5),true,(316507/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(52503/500000)⟩, ⟨areaIndex (2,3,4),true,(306191/1000000)⟩, ⟨areaIndex (1,2,3),true,(316507/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[88, 55, 81, 2, 3],⟨areaIndex (2,3,8),true,(122239/1000000)⟩⟩, .regular ⟨.polynomial 27,[90, 70, 17, 9, 50],⟨areaIndex (0,2,5),true,(9813/100000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 61, 82, 71, 9],⟨areaIndex (0,3,5),true,(106179/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 62, 89, 3, 15, 37],⟨areaIndex (0,4,7),true,(6113/40000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 67, 59, 17, 85, 68, 10],⟨areaIndex (0,7,8),true,(101083/1000000)⟩⟩, .regular ⟨.polynomial 22,[91, 1, 69],⟨areaIndex (0,2,4),true,(13553/40000)⟩⟩,
   .regular ⟨.polynomial 23,[87, 1, 61],⟨areaIndex (0,3,7),true,(287083/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 70, 64],⟨areaIndex (2,3,4),true,(308239/1000000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [66, 11] ⟨areaIndex (0,3,4),true,(107183/1000000)⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(80017/250000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(691761/1000000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(40063/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(40063/62500)⟩, ⟨areaIndex (2,4,5),false,(691761/1000000)⟩, ⟨areaIndex (1,2,5),true,(80017/250000)⟩,
   ⟨areaIndex (0,3,4),true,(107183/1000000)⟩, ⟨areaIndex (2,3,4),true,(308239/1000000)⟩, ⟨areaIndex (0,3,7),true,(287083/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(13553/40000)⟩, ⟨areaIndex (0,7,8),true,(101083/1000000)⟩, ⟨areaIndex (0,4,7),true,(6113/40000)⟩,
   ⟨areaIndex (0,3,5),true,(106179/1000000)⟩, ⟨areaIndex (0,2,5),true,(9813/100000)⟩, ⟨areaIndex (2,3,8),true,(122239/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[65, 14, 5, 98, 92, 12, 71],⟨areaIndex (4,5,7),true,(88977/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[64, 15, 85, 90, 102, 11, 10],⟨areaIndex (0,5,7),true,(95453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 76, 78, 67, 5, 11],⟨areaIndex (0,3,7),false,(78561/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 77, 79, 7, 84],⟨areaIndex (2,3,7),true,(6737/50000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 88, 0],⟨areaIndex (1,2,3),true,(16037/50000)⟩⟩, .regular ⟨.polynomial 17,[81, 79, 4],⟨areaIndex (2,4,5),true,(181977/500000)⟩⟩,
   .regular ⟨.polynomial 3,[106, 73, 99, 2, 3],⟨areaIndex (2,3,8),true,(15329/125000)⟩⟩, .regular ⟨.polynomial 27,[108, 88, 16, 9, 68],⟨areaIndex (0,2,5),true,(6219/62500)⟩⟩,
   .regular ⟨.polynomial 19,[0, 79, 100, 89, 9],⟨areaIndex (0,3,5),true,(53339/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 80, 107, 3, 14, 55],⟨areaIndex (0,4,7),true,(157173/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 85, 77, 16, 103, 86, 10],⟨areaIndex (0,7,8),true,(52151/500000)⟩⟩, .regular ⟨.polynomial 22,[109, 1, 87],⟨areaIndex (0,2,4),true,(343173/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(343173/1000000)⟩, ⟨areaIndex (0,7,8),true,(52151/500000)⟩, ⟨areaIndex (0,4,7),true,(157173/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(53339/500000)⟩, ⟨areaIndex (0,2,5),true,(6219/62500)⟩, ⟨areaIndex (2,3,8),true,(15329/125000)⟩,
   ⟨areaIndex (2,4,5),true,(181977/500000)⟩, ⟨areaIndex (1,2,3),true,(16037/50000)⟩, ⟨areaIndex (2,3,7),true,(6737/50000)⟩,
   ⟨areaIndex (0,3,7),false,(78561/125000)⟩, ⟨areaIndex (0,5,7),true,(95453/1000000)⟩, ⟨areaIndex (4,5,7),true,(88977/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 23,[105, 1, 79],⟨areaIndex (0,3,7),true,(145151/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 88, 82],⟨areaIndex (2,3,4),true,(38579/125000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [84, 11] ⟨areaIndex (0,3,4),true,(53797/500000)⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(16037/50000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(86421/125000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(318023/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[83, 14, 5, 116, 110, 12, 89],⟨areaIndex (4,5,7),true,(180509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[82, 15, 103, 108, 120, 11, 10],⟨areaIndex (0,5,7),true,(11963/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 94, 96, 85, 5, 11],⟨areaIndex (0,3,7),false,(157053/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 95, 97, 7, 102],⟨areaIndex (2,3,7),true,(134869/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[111, 106, 0],⟨areaIndex (1,2,3),true,(320869/1000000)⟩⟩, .regular ⟨.polynomial 17,[99, 97, 4],⟨areaIndex (2,4,5),true,(366509/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(366509/1000000)⟩, ⟨areaIndex (1,2,3),true,(320869/1000000)⟩, ⟨areaIndex (2,3,7),true,(134869/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(157053/250000)⟩, ⟨areaIndex (0,5,7),true,(11963/125000)⟩, ⟨areaIndex (4,5,7),true,(180509/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(318023/500000)⟩, ⟨areaIndex (2,4,5),false,(86421/125000)⟩, ⟨areaIndex (1,2,5),true,(16037/50000)⟩,
   ⟨areaIndex (0,3,4),true,(53797/500000)⟩, ⟨areaIndex (2,3,4),true,(38579/125000)⟩, ⟨areaIndex (0,3,7),true,(145151/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 3,[124, 91, 117, 2, 3],⟨areaIndex (2,3,8),true,(24541/200000)⟩⟩, .regular ⟨.polynomial 27,[126, 106, 16, 9, 86],⟨areaIndex (0,2,5),true,(99737/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 97, 118, 107, 9],⟨areaIndex (0,3,5),true,(10677/100000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 98, 125, 3, 14, 73],⟨areaIndex (0,4,7),true,(159409/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 103, 95, 16, 121, 104, 10],⟨areaIndex (0,7,8),true,(53111/500000)⟩⟩, .regular ⟨.polynomial 22,[127, 1, 105],⟨areaIndex (0,2,4),true,(345409/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[123, 1, 97],⟨areaIndex (0,3,7),true,(146111/500000)⟩⟩, .regular ⟨.polynomial 10,[6, 106, 100],⟨areaIndex (2,3,4),true,(61741/200000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [102, 11] ⟨areaIndex (0,3,4),true,(107669/1000000)⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(320869/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(138259/200000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(633491/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(633491/1000000)⟩, ⟨areaIndex (2,4,5),false,(138259/200000)⟩, ⟨areaIndex (1,2,5),true,(320869/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(107669/1000000)⟩, ⟨areaIndex (2,3,4),true,(61741/200000)⟩, ⟨areaIndex (0,3,7),true,(146111/500000)⟩,
   ⟨areaIndex (0,2,4),true,(345409/1000000)⟩, ⟨areaIndex (0,7,8),true,(53111/500000)⟩, ⟨areaIndex (0,4,7),true,(159409/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(10677/100000)⟩, ⟨areaIndex (0,2,5),true,(99737/1000000)⟩, ⟨areaIndex (2,3,8),true,(24541/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[101, 14, 5, 134, 128, 12, 107],⟨areaIndex (4,5,7),true,(181919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[100, 15, 121, 126, 138, 11, 10],⟨areaIndex (0,5,7),true,(23937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 112, 114, 103, 5, 11],⟨areaIndex (0,3,7),false,(628161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 113, 115, 7, 120],⟨areaIndex (2,3,7),true,(67447/500000)⟩⟩,
   .regular ⟨.polynomial 26,[129, 124, 0],⟨areaIndex (1,2,3),true,(160447/500000)⟩⟩, .regular ⟨.polynomial 17,[117, 115, 4],⟨areaIndex (2,4,5),true,(367919/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[142, 109, 135, 2, 3],⟨areaIndex (2,3,8),true,(61359/500000)⟩⟩, .regular ⟨.polynomial 27,[144, 124, 16, 9, 104],⟨areaIndex (0,2,5),true,(99781/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 115, 136, 125, 9],⟨areaIndex (0,3,5),true,(106787/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 116, 143, 3, 14, 91],⟨areaIndex (0,4,7),true,(80331/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 121, 113, 16, 139, 122, 10],⟨areaIndex (0,7,8),true,(5363/50000)⟩⟩, .regular ⟨.polynomial 22,[145, 1, 123],⟨areaIndex (0,2,4),true,(173331/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(173331/500000)⟩, ⟨areaIndex (0,7,8),true,(5363/50000)⟩, ⟨areaIndex (0,4,7),true,(80331/500000)⟩,
   ⟨areaIndex (0,3,5),true,(106787/1000000)⟩, ⟨areaIndex (0,2,5),true,(99781/1000000)⟩, ⟨areaIndex (2,3,8),true,(61359/500000)⟩,
   ⟨areaIndex (2,4,5),true,(367919/1000000)⟩, ⟨areaIndex (1,2,3),true,(160447/500000)⟩, ⟨areaIndex (2,3,7),true,(67447/500000)⟩,
   ⟨areaIndex (0,3,7),false,(628161/1000000)⟩, ⟨areaIndex (0,5,7),true,(23937/250000)⟩, ⟨areaIndex (4,5,7),true,(181919/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[141, 1, 115],⟨areaIndex (0,3,7),true,(14663/50000)⟩⟩, .regular ⟨.polynomial 10,[6, 124, 118],⟨areaIndex (2,3,4),true,(154359/500000)⟩⟩,
   .support 24 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [120, 11] ⟨areaIndex (0,3,4),true,(107683/1000000)⟩, .regular ⟨.polynomial 25,[10],⟨areaIndex (1,2,5),true,(160447/500000)⟩⟩,
   .regular ⟨.polynomial 14,[2],⟨areaIndex (2,4,5),false,(345641/500000)⟩⟩, .regular ⟨.polynomial 14,[11],⟨areaIndex (2,3,4),false,(632081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[119, 14, 5, 152, 146, 12, 125],⟨areaIndex (4,5,7),true,(91347/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[118, 15, 139, 144, 156, 11, 10],⟨areaIndex (0,5,7),true,(23939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[3, 1, 130, 132, 121, 5, 11],⟨areaIndex (0,3,7),false,(78519/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 2, 131, 133, 7, 138],⟨areaIndex (2,3,7),true,(67449/500000)⟩⟩,
   .regular ⟨.polynomial 26,[147, 142, 0],⟨areaIndex (1,2,3),true,(160449/500000)⟩⟩, .regular ⟨.polynomial 17,[135, 133, 4],⟨areaIndex (2,4,5),true,(184347/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(184347/500000)⟩, ⟨areaIndex (1,2,3),true,(160449/500000)⟩, ⟨areaIndex (2,3,7),true,(67449/500000)⟩,
   ⟨areaIndex (0,3,7),false,(78519/125000)⟩, ⟨areaIndex (0,5,7),true,(23939/250000)⟩, ⟨areaIndex (4,5,7),true,(91347/500000)⟩,
   ⟨areaIndex (2,3,4),false,(632081/1000000)⟩, ⟨areaIndex (2,4,5),false,(345641/500000)⟩, ⟨areaIndex (1,2,5),true,(160447/500000)⟩,
   ⟨areaIndex (0,3,4),true,(107683/1000000)⟩, ⟨areaIndex (2,3,4),true,(154359/500000)⟩, ⟨areaIndex (0,3,7),true,(14663/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 3,[160, 127, 153, 2, 3],⟨areaIndex (2,3,8),true,(122721/1000000)⟩⟩, .regular ⟨.polynomial 27,[162, 142, 16, 9, 122],⟨areaIndex (0,2,5),true,(99789/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[0, 133, 154, 143, 9],⟨areaIndex (0,3,5),true,(10679/100000)⟩⟩, .regular ⟨.polynomial 20,[13, 7, 134, 161, 3, 14, 109],⟨areaIndex (0,4,7),true,(80669/500000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 139, 131, 16, 157, 140, 10],⟨areaIndex (0,7,8),true,(107837/1000000)⟩⟩, .regular ⟨.polynomial 22,[163, 1, 141],⟨areaIndex (0,2,4),true,(173669/500000)⟩⟩,
   .regular ⟨.polynomial 23,[159, 1, 133],⟨areaIndex (0,3,7),true,(293837/1000000)⟩⟩, .regular ⟨.polynomial 10,[6, 142, 136],⟨areaIndex (2,3,4),true,(308721/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[9],⟨areaIndex (1,2,5),true,(160449/500000)⟩⟩, .regular ⟨.polynomial 14,[1],⟨areaIndex (2,4,5),false,(691279/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10],⟨areaIndex (2,3,4),false,(315653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[136, 13, 4, 169, 163, 11, 142],⟨areaIndex (4,5,7),true,(45781/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(45781/250000)⟩, ⟨areaIndex (2,3,4),false,(315653/500000)⟩, ⟨areaIndex (2,4,5),false,(691279/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(160449/500000)⟩, ⟨areaIndex (2,3,4),true,(308721/1000000)⟩, ⟨areaIndex (0,3,7),true,(293837/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(173669/500000)⟩, ⟨areaIndex (0,7,8),true,(107837/1000000)⟩, ⟨areaIndex (0,4,7),true,(80669/500000)⟩,
   ⟨areaIndex (0,3,5),true,(10679/100000)⟩, ⟨areaIndex (0,2,5),true,(99789/1000000)⟩, ⟨areaIndex (2,3,8),true,(122721/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[135, 14, 156, 161, 173, 10, 9],⟨areaIndex (0,5,7),true,(95757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 1, 147, 149, 5, 154],⟨areaIndex (2,3,7),true,(134899/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[163, 158, 0],⟨areaIndex (1,2,3),true,(320899/1000000)⟩⟩, .regular ⟨.polynomial 17,[151, 149, 3],⟨areaIndex (2,4,5),true,(92281/250000)⟩⟩,
   .regular ⟨.polynomial 27,[177, 157, 13, 7, 137],⟨areaIndex (0,2,5),true,(99791/1000000)⟩⟩, .regular ⟨.polynomial 19,[0, 148, 169, 158, 7],⟨areaIndex (0,3,5),true,(106791/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 5, 149, 176, 2, 11, 124],⟨areaIndex (0,4,7),true,(10107/62500)⟩⟩, .regular ⟨.polynomial 28,[12, 154, 146, 13, 172, 155, 8],⟨areaIndex (0,7,8),true,(54077/500000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 1, 156],⟨areaIndex (0,2,4),true,(5433/15625)⟩⟩, .regular ⟨.polynomial 29,[179, 1, 153],⟨areaIndex (0,2,8),true,(147077/500000)⟩⟩,
   .regular ⟨.polynomial 23,[175, 2, 149],⟨areaIndex (0,3,7),true,(147077/500000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (1,2,5),true,(320899/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(320899/1000000)⟩, ⟨areaIndex (0,3,7),true,(147077/500000)⟩, ⟨areaIndex (0,2,8),true,(147077/500000)⟩,
   ⟨areaIndex (0,2,4),true,(5433/15625)⟩, ⟨areaIndex (0,7,8),true,(54077/500000)⟩, ⟨areaIndex (0,4,7),true,(10107/62500)⟩,
   ⟨areaIndex (0,3,5),true,(106791/1000000)⟩, ⟨areaIndex (0,2,5),true,(99791/1000000)⟩, ⟨areaIndex (2,4,5),true,(92281/250000)⟩,
   ⟨areaIndex (1,2,3),true,(320899/1000000)⟩, ⟨areaIndex (2,3,7),true,(134899/1000000)⟩, ⟨areaIndex (0,5,7),true,(95757/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 14,[8],⟨areaIndex (2,3,4),false,(157719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[150, 11, 2, 183, 177, 9, 156],⟨areaIndex (4,5,7),true,(91681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[151, 25, 179, 4, 178, 10, 157],⟨areaIndex (4,5,8),true,(121569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[150, 13, 171, 176, 188, 10, 9],⟨areaIndex (0,5,7),true,(47879/500000)⟩⟩,
   .regular ⟨.polynomial 17,[164, 162, 2],⟨areaIndex (2,4,5),true,(184681/500000)⟩⟩, .regular ⟨.polynomial 20,[21, 1, 160, 187, 0, 6, 135],⟨areaIndex (0,4,7),true,(161919/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 165, 157, 9, 183, 166, 5],⟨areaIndex (0,7,8),true,(108329/1000000)⟩⟩, .regular ⟨.polynomial 30,[16, 4, 176, 166, 7, 160, 137],⟨areaIndex (1,4,8),true,(29641/250000)⟩⟩,
   .regular ⟨.polynomial 22,[190, 2, 168],⟨areaIndex (0,2,4),true,(347919/1000000)⟩⟩, .regular ⟨.polynomial 29,[191, 2, 165],⟨areaIndex (0,2,8),true,(294329/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[187, 3, 161],⟨areaIndex (0,3,7),true,(294329/1000000)⟩⟩, .regular ⟨.polynomial 31,[178, 3, 164],⟨areaIndex (1,3,4),true,(76141/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(76141/250000)⟩, ⟨areaIndex (0,3,7),true,(294329/1000000)⟩, ⟨areaIndex (0,2,8),true,(294329/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(347919/1000000)⟩, ⟨areaIndex (1,4,8),true,(29641/250000)⟩, ⟨areaIndex (0,7,8),true,(108329/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(161919/1000000)⟩, ⟨areaIndex (2,4,5),true,(184681/500000)⟩, ⟨areaIndex (0,5,7),true,(47879/500000)⟩,
   ⟨areaIndex (4,5,8),true,(121569/1000000)⟩, ⟨areaIndex (4,5,7),true,(91681/500000)⟩, ⟨areaIndex (2,3,4),false,(157719/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[7],⟨areaIndex (2,3,4),false,(315319/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[162, 23, 2, 195, 189, 8, 168],⟨areaIndex (4,5,7),true,(91747/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[163, 37, 191, 4, 190, 9, 169],⟨areaIndex (4,5,8),true,(121593/1000000)⟩⟩, .regular ⟨.polynomial 17,[175, 173, 1],⟨areaIndex (2,4,5),true,(184747/500000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 175, 167, 7, 193, 176, 3],⟨areaIndex (0,7,8),true,(54213/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 175, 171, 17, 185, 1, 147],⟨areaIndex (1,4,7),true,(83913/500000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 3, 187, 177, 18, 171, 148],⟨areaIndex (1,4,8),true,(29643/250000)⟩⟩, .regular ⟨.polynomial 23,[196, 2, 170],⟨areaIndex (0,3,7),true,(147213/500000)⟩⟩,
   .regular ⟨.polynomial 33,[193, 2, 180],⟨areaIndex (1,2,4),true,(176913/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(176913/500000)⟩, ⟨areaIndex (0,3,7),true,(147213/500000)⟩, ⟨areaIndex (1,4,8),true,(29643/250000)⟩,
   ⟨areaIndex (1,4,7),true,(83913/500000)⟩, ⟨areaIndex (0,7,8),true,(54213/500000)⟩, ⟨areaIndex (2,4,5),true,(184747/500000)⟩,
   ⟨areaIndex (4,5,8),true,(121593/1000000)⟩, ⟨areaIndex (4,5,7),true,(91747/500000)⟩, ⟨areaIndex (2,3,4),false,(315319/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,7),true,(147213/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(320899/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(176913/500000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(83913/500000)⟩, ⟨areaIndex (1,4,8),true,(29643/250000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(308721/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state13.contains) = true := by decide +kernel
  intro e he
  exact hb14 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmStage0
