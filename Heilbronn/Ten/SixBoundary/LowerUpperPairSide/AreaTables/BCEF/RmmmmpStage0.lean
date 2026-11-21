module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,2,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(480783131/500000000)⟩, ⟨areaIndex (2,3,4),false,(865733549/1000000000)⟩, ⟨areaIndex (1,3,5),false,(990173713/1000000000)⟩,
   ⟨areaIndex (1,3,4),false,(894341/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(898855084049/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(43882325211/50000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(105659/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(105659/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(415943/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(155475030829/1000000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(105659/1000000)⟩,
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
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (105659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (415943/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (155475030829/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 1 3 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .affine (0,1,3,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,3,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,7,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,7,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def terms13 : SignedPoly := [((1),[(0,2,3),(0,2,9)]), ((-53103/62500),[(0,2,3)]), ((-53103/62500),[(0,3,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 0) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 1) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation17 : Relation := .fan (0,1,3) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (0,2,8) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,3) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 0 3 1 2 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 1 3 0 2 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 5 0 2 3 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .fan (1,3,4) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,3,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,2,3,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (1,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 7 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (0,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 19, 15],⟨areaIndex (3,4,7),false,(339867/500000)⟩⟩, .regular ⟨.polynomial 1,[2, 19, 12],⟨areaIndex (2,4,8),false,(339867/500000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 23, 37, 32, 9],⟨areaIndex (1,2,4),true,(120063/1000000)⟩⟩, .regular ⟨.polynomial 3,[24, 16, 21, 18, 1],⟨areaIndex (2,3,7),true,(4307/40000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 16, 30, 25, 4],⟨areaIndex (1,3,4),true,(163593/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 15, 1, 16, 4],⟨areaIndex (2,3,8),true,(109683/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[21, 30, 19, 1, 20, 31, 11],⟨areaIndex (4,7,8),true,(46847/500000)⟩⟩, .regular ⟨.polynomial 7,[46, 21, 31, 42, 40, 4, 8],⟨areaIndex (0,1,8),true,(14939/125000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 41, 32],⟨areaIndex (0,1,3),true,(38189/125000)⟩⟩, .regular ⟨.polynomial 9,[38, 34, 5],⟨areaIndex (1,2,3),true,(11747/40000)⟩⟩,
   .regular ⟨.polynomial 10,[11, 6, 25],⟨areaIndex (3,4,7),false,(665059/1000000)⟩⟩, .regular ⟨.polynomial 11,[26, 24, 4],⟨areaIndex (2,4,8),true,(139847/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(139847/500000)⟩, ⟨areaIndex (3,4,7),false,(665059/1000000)⟩, ⟨areaIndex (1,2,3),true,(11747/40000)⟩,
   ⟨areaIndex (0,1,3),true,(38189/125000)⟩, ⟨areaIndex (0,1,8),true,(14939/125000)⟩, ⟨areaIndex (4,7,8),true,(46847/500000)⟩,
   ⟨areaIndex (2,3,8),true,(109683/1000000)⟩, ⟨areaIndex (1,3,4),true,(163593/500000)⟩, ⟨areaIndex (2,3,7),true,(4307/40000)⟩,
   ⟨areaIndex (1,2,4),true,(120063/1000000)⟩, ⟨areaIndex (2,4,8),false,(339867/500000)⟩, ⟨areaIndex (3,4,7),false,(339867/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[23, 22, 5],⟨areaIndex (3,4,7),true,(139847/500000)⟩⟩, .support 13 ⟨areaIndex (0,2,3), areaIndex (0,2,9), areaIndex (0,3,9), (53103/62500)⟩ [49, 19] ⟨areaIndex (0,3,9),true,(63567/500000)⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(11747/40000)⟩⟩, .regular ⟨.polynomial 15,[27],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[36],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[38],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,4, false⟩,[25, 12, 51, 52, 53, 19],⟨areaIndex (2,4,8),false,(162887/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[20, 6, 34, 15, 55, 54],⟨areaIndex (0,2,7),true,(1467/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[21, 31, 8, 14, 60, 11, 58],⟨areaIndex (0,1,8),true,(8163/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[2, 14, 34, 36, 42, 15],⟨areaIndex (2,3,7),true,(22943/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[11, 15, 32, 33, 43, 0],⟨areaIndex (2,3,8),true,(1767/15625)⟩⟩, .regular ⟨.polynomial 17,[2, 56, 47],⟨areaIndex (0,1,3),true,(17463/50000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(17463/50000)⟩, ⟨areaIndex (2,3,8),true,(1767/15625)⟩, ⟨areaIndex (2,3,7),true,(22943/200000)⟩,
   ⟨areaIndex (0,1,8),true,(8163/50000)⟩, ⟨areaIndex (0,2,7),true,(1467/15625)⟩, ⟨areaIndex (2,4,8),false,(162887/250000)⟩,
   ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(11747/40000)⟩, ⟨areaIndex (0,3,9),true,(63567/500000)⟩, ⟨areaIndex (3,4,7),true,(139847/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 18,[4, 55, 37],⟨areaIndex (0,2,8),true,(17493/62500)⟩⟩, .regular ⟨.polynomial 19,[54, 50, 3],⟨areaIndex (1,2,3),true,(60143/200000)⟩⟩,
   .regular ⟨.polynomial 0,[27, 4, 41],⟨areaIndex (3,4,7),false,(658019/1000000)⟩⟩, .regular ⟨.polynomial 20,[63, 42, 62, 5, 28],⟨areaIndex (0,2,7),true,(95153/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 44, 13, 49, 12],⟨areaIndex (1,2,4),true,(259739/1000000)⟩⟩, .regular ⟨.polynomial 3,[50, 42, 6, 44, 10],⟨areaIndex (2,3,7),true,(115201/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 42, 56, 51, 14],⟨areaIndex (1,3,4),true,(43637/125000)⟩⟩, .regular ⟨.polynomial 5,[52, 41, 1, 42, 4],⟨areaIndex (2,3,8),true,(114367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 44, 64, 53, 14],⟨areaIndex (0,3,4),true,(258173/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 45, 56, 54, 36],⟨areaIndex (2,4,5),true,(108999/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[37, 16, 5, 46, 55],⟨areaIndex (1,4,5),false,(359529/1000000)⟩⟩, .regular ⟨.polynomial 24,[72, 1, 67, 20, 0],⟨areaIndex (0,2,5),true,(651/6250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(651/6250)⟩, ⟨areaIndex (1,4,5),false,(359529/1000000)⟩, ⟨areaIndex (2,4,5),true,(108999/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(258173/1000000)⟩, ⟨areaIndex (2,3,8),true,(114367/1000000)⟩, ⟨areaIndex (1,3,4),true,(43637/125000)⟩,
   ⟨areaIndex (2,3,7),true,(115201/1000000)⟩, ⟨areaIndex (1,2,4),true,(259739/1000000)⟩, ⟨areaIndex (0,2,7),true,(95153/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(658019/1000000)⟩, ⟨areaIndex (1,2,3),true,(60143/200000)⟩, ⟨areaIndex (0,2,8),true,(17493/62500)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 25,[0, 48, 68, 56, 18],⟨areaIndex (0,3,5),true,(121289/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 70, 25, 13, 65, 4, 44],⟨areaIndex (1,4,8),true,(215687/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 62, 51, 14, 13, 63, 43],⟨areaIndex (0,7,8),true,(4853/50000)⟩⟩, .regular ⟨.polynomial 6,[54, 63, 52, 8, 27, 64, 44],⟨areaIndex (4,7,8),true,(24181/250000)⟩⟩,
   .regular ⟨.polynomial 28,[76, 63, 61, 77, 7, 25, 42],⟨areaIndex (0,2,4),true,(3372/15625)⟩⟩, .regular ⟨.polynomial 7,[17, 29, 65, 0, 74, 12, 42],⟨areaIndex (0,1,8),true,(2049/12500)⟩⟩,
   .regular ⟨.polynomial 8,[0, 75, 66],⟨areaIndex (0,1,3),true,(2187/6250)⟩⟩, .regular ⟨.polynomial 29,[15, 4, 56],⟨areaIndex (0,2,8),true,(285213/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[73, 69, 14],⟨areaIndex (1,2,3),true,(301201/1000000)⟩⟩, .regular ⟨.polynomial 10,[46, 15, 60],⟨areaIndex (3,4,7),false,(657533/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[61, 59, 6],⟨areaIndex (2,4,8),true,(70681/250000)⟩⟩, .regular ⟨.polynomial 12,[58, 57, 7],⟨areaIndex (3,4,7),true,(70681/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(70681/250000)⟩, ⟨areaIndex (2,4,8),true,(70681/250000)⟩, ⟨areaIndex (3,4,7),false,(657533/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(301201/1000000)⟩, ⟨areaIndex (0,2,8),true,(285213/1000000)⟩, ⟨areaIndex (0,1,3),true,(2187/6250)⟩,
   ⟨areaIndex (0,1,8),true,(2049/12500)⟩, ⟨areaIndex (0,2,4),true,(3372/15625)⟩, ⟨areaIndex (4,7,8),true,(24181/250000)⟩,
   ⟨areaIndex (0,7,8),true,(4853/50000)⟩, ⟨areaIndex (1,4,8),true,(215687/1000000)⟩, ⟨areaIndex (0,3,5),true,(121289/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[3],⟨areaIndex (1,2,5),true,(301201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[57, 73, 82, 7, 8, 20, 50],⟨areaIndex (2,4,8),false,(631867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[57, 18, 83, 6, 17, 71],⟨areaIndex (3,4,8),true,(104653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[52, 3, 66, 21, 87, 10],⟨areaIndex (0,2,7),true,(25817/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[53, 1, 5, 20, 92, 9, 90],⟨areaIndex (0,1,8),true,(7143/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[54, 2, 6, 21, 4, 79, 76],⟨areaIndex (1,5,8),true,(115313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 14, 67, 69, 75, 22],⟨areaIndex (2,3,7),true,(118977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 15, 65, 4, 76, 0],⟨areaIndex (2,3,8),true,(58547/500000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 89, 80],⟨areaIndex (0,1,3),true,(14583/40000)⟩⟩, .regular ⟨.polynomial 18,[5, 18, 70],⟨areaIndex (0,2,8),true,(18333/62500)⟩⟩,
   .regular ⟨.polynomial 19,[87, 83, 3],⟨areaIndex (1,2,3),true,(304977/1000000)⟩⟩, .regular ⟨.polynomial 30,[83, 21, 8],⟨areaIndex (1,3,4),true,(20667/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(20667/50000)⟩, ⟨areaIndex (1,2,3),true,(304977/1000000)⟩, ⟨areaIndex (0,2,8),true,(18333/62500)⟩,
   ⟨areaIndex (0,1,3),true,(14583/40000)⟩, ⟨areaIndex (2,3,8),true,(58547/500000)⟩, ⟨areaIndex (2,3,7),true,(118977/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(115313/500000)⟩, ⟨areaIndex (0,1,8),true,(7143/40000)⟩, ⟨areaIndex (0,2,7),true,(25817/250000)⟩,
   ⟨areaIndex (3,4,8),true,(104653/1000000)⟩, ⟨areaIndex (2,4,8),false,(631867/1000000)⟩, ⟨areaIndex (1,2,5),true,(301201/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[61, 5, 75],⟨areaIndex (3,4,7),false,(653757/1000000)⟩⟩, .regular ⟨.polynomial 20,[97, 76, 20, 6, 62],⟨areaIndex (0,2,7),true,(10421/100000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 28, 13, 83, 46],⟨areaIndex (1,2,4),true,(267117/1000000)⟩⟩, .regular ⟨.polynomial 3,[84, 76, 7, 78, 13],⟨areaIndex (2,3,7),true,(119379/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 8, 97, 85, 71],⟨areaIndex (3,4,8),true,(26359/250000)⟩⟩, .regular ⟨.polynomial 32,[28, 9, 98, 85, 72],⟨areaIndex (3,5,8),true,(20681/200000)⟩⟩,
   .regular ⟨.polynomial 5,[87, 76, 2, 1, 5],⟨areaIndex (2,3,8),true,(117977/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 79, 99, 88, 49],⟨areaIndex (0,3,4),true,(27651/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 80, 91, 89, 71],⟨areaIndex (2,4,5),true,(109767/1000000)⟩⟩, .regular ⟨.polynomial 33,[106, 89, 32, 20, 71],⟨areaIndex (0,2,5),true,(34743/250000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 82, 102, 90, 52],⟨areaIndex (0,3,5),true,(126579/500000)⟩⟩, .regular ⟨.polynomial 26,[8, 104, 24, 14, 99, 3, 78],⟨areaIndex (1,4,8),true,(228137/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(228137/1000000)⟩, ⟨areaIndex (0,3,5),true,(126579/500000)⟩, ⟨areaIndex (0,2,5),true,(34743/250000)⟩,
   ⟨areaIndex (2,4,5),true,(109767/1000000)⟩, ⟨areaIndex (0,3,4),true,(27651/100000)⟩, ⟨areaIndex (2,3,8),true,(117977/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(20681/200000)⟩, ⟨areaIndex (3,4,8),true,(26359/250000)⟩, ⟨areaIndex (2,3,7),true,(119379/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(267117/1000000)⟩, ⟨areaIndex (0,2,7),true,(10421/100000)⟩, ⟨areaIndex (3,4,7),false,(653757/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 27,[10, 96, 85, 15, 14, 97, 77],⟨areaIndex (0,7,8),true,(102127/1000000)⟩⟩, .regular ⟨.polynomial 6,[88, 97, 86, 13, 26, 98, 78],⟨areaIndex (4,7,8),true,(105739/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[110, 97, 95, 111, 6, 25, 76],⟨areaIndex (0,2,4),true,(223349/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 2, 88],⟨areaIndex (0,2,8),true,(299337/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[105, 101, 12],⟨areaIndex (1,2,3),true,(305379/1000000)⟩⟩, .regular ⟨.polynomial 34,[101, 23, 11],⟨areaIndex (1,3,5),true,(427031/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[79, 14, 93],⟨areaIndex (3,4,7),false,(130671/200000)⟩⟩, .regular ⟨.polynomial 11,[94, 92, 5],⟨areaIndex (2,4,8),true,(291739/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 90, 6],⟨areaIndex (3,4,7),true,(12167/40000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(305379/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[90, 106, 115, 29, 7, 19, 83],⟨areaIndex (2,4,8),false,(315143/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[90, 16, 116, 7, 15, 104],⟨areaIndex (3,4,8),true,(108097/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(108097/1000000)⟩, ⟨areaIndex (2,4,8),false,(315143/500000)⟩, ⟨areaIndex (1,2,5),true,(305379/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12167/40000)⟩, ⟨areaIndex (2,4,8),true,(291739/1000000)⟩, ⟨areaIndex (3,4,7),false,(130671/200000)⟩,
   ⟨areaIndex (1,3,5),true,(427031/1000000)⟩, ⟨areaIndex (1,2,3),true,(305379/1000000)⟩, ⟨areaIndex (0,2,8),true,(299337/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(223349/1000000)⟩, ⟨areaIndex (4,7,8),true,(105739/1000000)⟩, ⟨areaIndex (0,7,8),true,(102127/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[85, 3, 99, 20, 120, 9],⟨areaIndex (0,2,7),true,(2107/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[86, 1, 5, 18, 125, 28, 123],⟨areaIndex (0,1,8),true,(186241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[87, 2, 6, 19, 4, 8, 109],⟨areaIndex (1,5,8),true,(238893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 13, 100, 102, 108, 20],⟨areaIndex (2,3,7),true,(1872/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 14, 98, 4, 109, 0],⟨areaIndex (2,3,8),true,(118607/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 122, 113],⟨areaIndex (0,1,3),true,(372241/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 17, 103],⟨areaIndex (0,2,8),true,(300477/1000000)⟩⟩, .regular ⟨.polynomial 19,[120, 116, 3],⟨areaIndex (1,2,3),true,(19113/62500)⟩⟩,
   .regular ⟨.polynomial 30,[116, 20, 8],⟨areaIndex (1,3,4),true,(214617/500000)⟩⟩, .regular ⟨.polynomial 0,[94, 5, 108],⟨areaIndex (3,4,7),false,(326463/500000)⟩⟩,
   .regular ⟨.polynomial 20,[130, 109, 19, 6, 95],⟨areaIndex (0,2,7),true,(5273/50000)⟩⟩, .regular ⟨.polynomial 21,[3, 26, 13, 116, 79],⟨areaIndex (1,2,4),true,(270673/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(270673/1000000)⟩, ⟨areaIndex (0,2,7),true,(5273/50000)⟩, ⟨areaIndex (3,4,7),false,(326463/500000)⟩,
   ⟨areaIndex (1,3,4),true,(214617/500000)⟩, ⟨areaIndex (1,2,3),true,(19113/62500)⟩, ⟨areaIndex (0,2,8),true,(300477/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(372241/1000000)⟩, ⟨areaIndex (2,3,8),true,(118607/1000000)⟩, ⟨areaIndex (2,3,7),true,(1872/15625)⟩,
   ⟨areaIndex (1,5,8),true,(238893/1000000)⟩, ⟨areaIndex (0,1,8),true,(186241/1000000)⟩, ⟨areaIndex (0,2,7),true,(2107/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 3,[117, 109, 7, 111, 13],⟨areaIndex (2,3,7),true,(119901/1000000)⟩⟩, .regular ⟨.polynomial 31,[29, 8, 130, 118, 104],⟨areaIndex (3,4,8),true,(108291/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 9, 131, 118, 105],⟨areaIndex (3,5,8),true,(105209/1000000)⟩⟩, .regular ⟨.polynomial 5,[120, 109, 2, 1, 5],⟨areaIndex (2,3,8),true,(7421/62500)⟩⟩,
   .regular ⟨.polynomial 22,[25, 112, 132, 121, 82],⟨areaIndex (0,3,4),true,(139401/500000)⟩⟩, .regular ⟨.polynomial 23,[5, 113, 124, 122, 104],⟨areaIndex (2,4,5),true,(13767/125000)⟩⟩,
   .regular ⟨.polynomial 33,[139, 122, 31, 20, 104],⟨areaIndex (0,2,5),true,(71629/500000)⟩⟩, .regular ⟨.polynomial 25,[0, 115, 135, 123, 85],⟨areaIndex (0,3,5),true,(12723/50000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 137, 24, 14, 132, 3, 111],⟨areaIndex (1,4,8),true,(235361/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 129, 118, 15, 14, 130, 110],⟨areaIndex (0,7,8),true,(2607/25000)⟩⟩,
   .regular ⟨.polynomial 6,[121, 130, 119, 13, 26, 131, 111],⟨areaIndex (4,7,8),true,(109077/1000000)⟩⟩, .regular ⟨.polynomial 28,[143, 130, 128, 144, 6, 25, 109],⟨areaIndex (0,2,4),true,(112611/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(112611/500000)⟩, ⟨areaIndex (4,7,8),true,(109077/1000000)⟩, ⟨areaIndex (0,7,8),true,(2607/25000)⟩,
   ⟨areaIndex (1,4,8),true,(235361/1000000)⟩, ⟨areaIndex (0,3,5),true,(12723/50000)⟩, ⟨areaIndex (0,2,5),true,(71629/500000)⟩,
   ⟨areaIndex (2,4,5),true,(13767/125000)⟩, ⟨areaIndex (0,3,4),true,(139401/500000)⟩, ⟨areaIndex (2,3,8),true,(7421/62500)⟩,
   ⟨areaIndex (3,5,8),true,(105209/1000000)⟩, ⟨areaIndex (3,4,8),true,(108291/1000000)⟩, ⟨areaIndex (2,3,7),true,(119901/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[13, 2, 121],⟨areaIndex (0,2,8),true,(15137/50000)⟩⟩, .regular ⟨.polynomial 9,[138, 134, 12],⟨areaIndex (1,2,3),true,(305901/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[134, 23, 11],⟨areaIndex (1,3,5),true,(218551/500000)⟩⟩, .regular ⟨.polynomial 10,[112, 14, 126],⟨areaIndex (3,4,7),false,(652833/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[127, 125, 5],⟨areaIndex (2,4,8),true,(295077/1000000)⟩⟩, .regular ⟨.polynomial 12,[15, 123, 6],⟨areaIndex (3,4,7),true,(9699/31250)⟩⟩,
   .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(305901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[123, 139, 148, 29, 7, 19, 116],⟨areaIndex (2,4,8),false,(629711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[123, 16, 149, 7, 15, 137],⟨areaIndex (3,4,8),true,(108633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[118, 3, 132, 20, 153, 9],⟨areaIndex (0,2,7),true,(6609/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[119, 1, 5, 18, 158, 28, 156],⟨areaIndex (0,1,8),true,(23739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[120, 2, 6, 19, 4, 8, 142],⟨areaIndex (1,5,8),true,(121877/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(121877/500000)⟩, ⟨areaIndex (0,1,8),true,(23739/125000)⟩, ⟨areaIndex (0,2,7),true,(6609/62500)⟩,
   ⟨areaIndex (3,4,8),true,(108633/1000000)⟩, ⟨areaIndex (2,4,8),false,(629711/1000000)⟩, ⟨areaIndex (1,2,5),true,(305901/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9699/31250)⟩, ⟨areaIndex (2,4,8),true,(295077/1000000)⟩, ⟨areaIndex (3,4,7),false,(652833/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(218551/500000)⟩, ⟨areaIndex (1,2,3),true,(305901/1000000)⟩, ⟨areaIndex (0,2,8),true,(15137/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 13, 133, 135, 141, 20],⟨areaIndex (2,3,7),true,(12003/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 14, 131, 4, 142, 0],⟨areaIndex (2,3,8),true,(118837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 155, 146],⟨areaIndex (0,1,3),true,(46989/125000)⟩⟩, .regular ⟨.polynomial 18,[5, 17, 136],⟨areaIndex (0,2,8),true,(18939/62500)⟩⟩,
   .regular ⟨.polynomial 19,[153, 149, 3],⟨areaIndex (1,2,3),true,(30603/100000)⟩⟩, .regular ⟨.polynomial 30,[149, 20, 8],⟨areaIndex (1,3,4),true,(218497/500000)⟩⟩,
   .regular ⟨.polynomial 0,[127, 5, 141],⟨areaIndex (3,4,7),false,(20397/31250)⟩⟩, .regular ⟨.polynomial 20,[163, 142, 19, 6, 128],⟨areaIndex (0,2,7),true,(105777/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 26, 13, 149, 112],⟨areaIndex (1,2,4),true,(33903/125000)⟩⟩, .regular ⟨.polynomial 3,[150, 142, 7, 144, 13],⟨areaIndex (2,3,7),true,(24009/200000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 8, 163, 151, 137],⟨areaIndex (3,4,8),true,(13583/125000)⟩⟩, .regular ⟨.polynomial 32,[27, 9, 164, 151, 138],⟨areaIndex (3,5,8),true,(52723/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(52723/500000)⟩, ⟨areaIndex (3,4,8),true,(13583/125000)⟩, ⟨areaIndex (2,3,7),true,(24009/200000)⟩,
   ⟨areaIndex (1,2,4),true,(33903/125000)⟩, ⟨areaIndex (0,2,7),true,(105777/1000000)⟩, ⟨areaIndex (3,4,7),false,(20397/31250)⟩,
   ⟨areaIndex (1,3,4),true,(218497/500000)⟩, ⟨areaIndex (1,2,3),true,(30603/100000)⟩, ⟨areaIndex (0,2,8),true,(18939/62500)⟩,
   ⟨areaIndex (0,1,3),true,(46989/125000)⟩, ⟨areaIndex (2,3,8),true,(118837/1000000)⟩, ⟨areaIndex (2,3,7),true,(12003/100000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[153, 142, 2, 1, 5],⟨areaIndex (2,3,8),true,(118869/1000000)⟩⟩, .regular ⟨.polynomial 22,[25, 145, 165, 154, 115],⟨areaIndex (0,3,4),true,(279371/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 146, 157, 155, 137],⟨areaIndex (2,4,5),true,(55097/500000)⟩⟩, .regular ⟨.polynomial 33,[172, 155, 31, 20, 137],⟨areaIndex (0,2,5),true,(71897/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 148, 168, 156, 118],⟨areaIndex (0,3,5),true,(254623/1000000)⟩⟩, .regular ⟨.polynomial 26,[8, 170, 24, 14, 165, 3, 144],⟨areaIndex (1,4,8),true,(119091/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 162, 151, 15, 14, 163, 143],⟨areaIndex (0,7,8),true,(26289/250000)⟩⟩, .regular ⟨.polynomial 6,[154, 163, 152, 13, 26, 164, 144],⟨areaIndex (4,7,8),true,(27641/250000)⟩⟩,
   .regular ⟨.polynomial 28,[176, 163, 161, 177, 6, 25, 142],⟨areaIndex (0,2,4),true,(45109/200000)⟩⟩, .regular ⟨.polynomial 29,[13, 2, 154],⟨areaIndex (0,2,8),true,(303933/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[171, 167, 12],⟨areaIndex (1,2,3),true,(61209/200000)⟩⟩, .regular ⟨.polynomial 34,[167, 23, 11],⟨areaIndex (1,3,5),true,(2211/5000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(2211/5000)⟩, ⟨areaIndex (1,2,3),true,(61209/200000)⟩, ⟨areaIndex (0,2,8),true,(303933/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(45109/200000)⟩, ⟨areaIndex (4,7,8),true,(27641/250000)⟩, ⟨areaIndex (0,7,8),true,(26289/250000)⟩,
   ⟨areaIndex (1,4,8),true,(119091/500000)⟩, ⟨areaIndex (0,3,5),true,(254623/1000000)⟩, ⟨areaIndex (0,2,5),true,(71897/500000)⟩,
   ⟨areaIndex (2,4,5),true,(55097/500000)⟩, ⟨areaIndex (0,3,4),true,(279371/1000000)⟩, ⟨areaIndex (2,3,8),true,(118869/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[145, 14, 159],⟨areaIndex (3,4,7),false,(652689/1000000)⟩⟩, .regular ⟨.polynomial 11,[160, 158, 5],⟨areaIndex (2,4,8),true,(74141/250000)⟩⟩,
   .regular ⟨.polynomial 12,[15, 156, 6],⟨areaIndex (3,4,7),true,(78057/250000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(61209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[156, 172, 181, 29, 7, 19, 149],⟨areaIndex (2,4,8),false,(629619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[156, 16, 182, 7, 15, 170],⟨areaIndex (3,4,8),true,(87/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[151, 3, 165, 20, 186, 9],⟨areaIndex (0,2,7),true,(52913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[152, 1, 5, 18, 191, 28, 189],⟨areaIndex (0,1,8),true,(191651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[153, 2, 6, 19, 4, 8, 175],⟨areaIndex (1,5,8),true,(49223/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 13, 166, 168, 174, 20],⟨areaIndex (2,3,7),true,(120067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 14, 164, 4, 175, 0],⟨areaIndex (2,3,8),true,(118891/1000000)⟩⟩, .regular ⟨.polynomial 17,[3, 188, 179],⟨areaIndex (0,1,3),true,(377651/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(377651/1000000)⟩, ⟨areaIndex (2,3,8),true,(118891/1000000)⟩, ⟨areaIndex (2,3,7),true,(120067/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(49223/200000)⟩, ⟨areaIndex (0,1,8),true,(191651/1000000)⟩, ⟨areaIndex (0,2,7),true,(52913/500000)⟩,
   ⟨areaIndex (3,4,8),true,(87/800)⟩, ⟨areaIndex (2,4,8),false,(629619/1000000)⟩, ⟨areaIndex (1,2,5),true,(61209/200000)⟩,
   ⟨areaIndex (3,4,7),true,(78057/250000)⟩, ⟨areaIndex (2,4,8),true,(74141/250000)⟩, ⟨areaIndex (3,4,7),false,(652689/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[5, 17, 169],⟨areaIndex (0,2,8),true,(151991/500000)⟩⟩, .regular ⟨.polynomial 19,[186, 182, 3],⟨areaIndex (1,2,3),true,(306067/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[182, 20, 8],⟨areaIndex (1,3,4),true,(109983/250000)⟩⟩, .regular ⟨.polynomial 0,[160, 5, 174],⟨areaIndex (3,4,7),false,(652667/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[196, 175, 19, 6, 161],⟨areaIndex (0,2,7),true,(13229/125000)⟩⟩, .regular ⟨.polynomial 21,[3, 26, 13, 182, 145],⟨areaIndex (1,2,4),true,(135679/500000)⟩⟩,
   .regular ⟨.polynomial 3,[183, 175, 7, 177, 13],⟨areaIndex (2,3,7),true,(12007/100000)⟩⟩, .regular ⟨.polynomial 31,[29, 8, 196, 184, 170],⟨areaIndex (3,4,8),true,(27189/250000)⟩⟩,
   .regular ⟨.polynomial 32,[27, 9, 197, 184, 171],⟨areaIndex (3,5,8),true,(105483/1000000)⟩⟩, .regular ⟨.polynomial 5,[186, 175, 2, 1, 5],⟨areaIndex (2,3,8),true,(118897/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[25, 178, 198, 187, 148],⟨areaIndex (0,3,4),true,(279469/1000000)⟩⟩, .regular ⟨.polynomial 23,[5, 179, 190, 188, 170],⟨areaIndex (2,4,5),true,(1722/15625)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(1722/15625)⟩, ⟨areaIndex (0,3,4),true,(279469/1000000)⟩, ⟨areaIndex (2,3,8),true,(118897/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(105483/1000000)⟩, ⟨areaIndex (3,4,8),true,(27189/250000)⟩, ⟨areaIndex (2,3,7),true,(12007/100000)⟩,
   ⟨areaIndex (1,2,4),true,(135679/500000)⟩, ⟨areaIndex (0,2,7),true,(13229/125000)⟩, ⟨areaIndex (3,4,7),false,(652667/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(109983/250000)⟩, ⟨areaIndex (1,2,3),true,(306067/1000000)⟩, ⟨areaIndex (0,2,8),true,(151991/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 33,[205, 188, 31, 20, 170],⟨areaIndex (0,2,5),true,(143881/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 181, 201, 189, 151],⟨areaIndex (0,3,5),true,(5093/20000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 203, 24, 14, 198, 3, 177],⟨areaIndex (1,4,8),true,(119711/500000)⟩⟩, .regular ⟨.polynomial 27,[10, 195, 184, 15, 14, 196, 176],⟨areaIndex (0,7,8),true,(26381/250000)⟩⟩,
   .regular ⟨.polynomial 6,[187, 196, 185, 13, 26, 197, 177],⟨areaIndex (4,7,8),true,(111157/1000000)⟩⟩, .regular ⟨.polynomial 28,[209, 196, 194, 210, 6, 25, 175],⟨areaIndex (0,2,4),true,(14101/62500)⟩⟩,
   .regular ⟨.polynomial 35,[181, 207, 8],⟨areaIndex (0,2,8),false,(686959/1000000)⟩⟩, .regular ⟨.polynomial 29,[14, 3, 188],⟨areaIndex (0,2,8),true,(76089/250000)⟩⟩,
   .regular ⟨.polynomial 9,[205, 201, 13],⟨areaIndex (1,2,3),true,(30607/100000)⟩⟩, .regular ⟨.polynomial 34,[201, 24, 12],⟨areaIndex (1,3,5),true,(222299/500000)⟩⟩,
   .regular ⟨.polynomial 10,[179, 15, 193],⟨areaIndex (3,4,7),false,(81583/125000)⟩⟩, .regular ⟨.polynomial 11,[194, 192, 6],⟨areaIndex (2,4,8),true,(297157/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(297157/1000000)⟩, ⟨areaIndex (3,4,7),false,(81583/125000)⟩, ⟨areaIndex (1,3,5),true,(222299/500000)⟩,
   ⟨areaIndex (1,2,3),true,(30607/100000)⟩, ⟨areaIndex (0,2,8),true,(76089/250000)⟩, ⟨areaIndex (0,2,8),false,(686959/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(14101/62500)⟩, ⟨areaIndex (4,7,8),true,(111157/1000000)⟩, ⟨areaIndex (0,7,8),true,(26381/250000)⟩,
   ⟨areaIndex (1,4,8),true,(119711/500000)⟩, ⟨areaIndex (0,3,5),true,(5093/20000)⟩, ⟨areaIndex (0,2,5),true,(143881/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[16, 190, 7],⟨areaIndex (3,4,7),true,(312913/1000000)⟩⟩, .regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(30607/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[190, 206, 215, 30, 8, 20, 183],⟨areaIndex (2,4,8),false,(629597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[190, 17, 216, 7, 16, 204],⟨areaIndex (3,4,8),true,(108771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[9, 197, 12, 23, 170, 201, 193],⟨areaIndex (3,7,9),true,(97621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[186, 4, 200, 22, 221, 11],⟨areaIndex (0,2,7),true,(52921/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[187, 2, 6, 20, 226, 30, 224],⟨areaIndex (0,1,8),true,(192443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[188, 3, 7, 21, 5, 9, 210],⟨areaIndex (1,5,8),true,(247177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[5, 15, 201, 203, 209, 22],⟨areaIndex (2,3,7),true,(4803/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[10, 16, 199, 5, 210, 0],⟨areaIndex (2,3,8),true,(118901/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 223, 214],⟨areaIndex (0,1,3),true,(378443/1000000)⟩⟩, .regular ⟨.polynomial 18,[5, 19, 204],⟨areaIndex (0,2,8),true,(152183/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(152183/500000)⟩, ⟨areaIndex (0,1,3),true,(378443/1000000)⟩, ⟨areaIndex (2,3,8),true,(118901/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(4803/40000)⟩, ⟨areaIndex (1,5,8),true,(247177/1000000)⟩, ⟨areaIndex (0,1,8),true,(192443/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(52921/500000)⟩, ⟨areaIndex (3,7,9),true,(97621/1000000)⟩, ⟨areaIndex (3,4,8),true,(108771/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(629597/1000000)⟩, ⟨areaIndex (1,2,5),true,(30607/100000)⟩, ⟨areaIndex (3,4,7),true,(312913/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 19,[221, 217, 3],⟨areaIndex (1,2,3),true,(12243/40000)⟩⟩, .regular ⟨.polynomial 30,[217, 22, 9],⟨areaIndex (1,3,4),true,(441193/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[195, 5, 209],⟨areaIndex (3,4,7),false,(652659/1000000)⟩⟩, .regular ⟨.polynomial 20,[231, 210, 21, 6, 196],⟨areaIndex (0,2,7),true,(26461/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 28, 14, 217, 180],⟨areaIndex (1,2,4),true,(271383/1000000)⟩⟩, .regular ⟨.polynomial 3,[218, 210, 7, 212, 14],⟨areaIndex (2,3,7),true,(30019/250000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 8, 231, 219, 205],⟨areaIndex (3,4,8),true,(27193/250000)⟩⟩, .regular ⟨.polynomial 32,[29, 9, 232, 219, 206],⟨areaIndex (3,5,8),true,(105489/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[221, 210, 2, 1, 5],⟨areaIndex (2,3,8),true,(59451/500000)⟩⟩, .regular ⟨.polynomial 22,[27, 213, 233, 222, 183],⟨areaIndex (0,3,4),true,(279491/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 214, 225, 223, 205],⟨areaIndex (2,4,5),true,(11021/100000)⟩⟩, .regular ⟨.polynomial 23,[206, 185, 6, 215, 224],⟨areaIndex (1,4,5),false,(22373/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,5),false,(22373/62500)⟩, ⟨areaIndex (2,4,5),true,(11021/100000)⟩, ⟨areaIndex (0,3,4),true,(279491/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(59451/500000)⟩, ⟨areaIndex (3,5,8),true,(105489/1000000)⟩, ⟨areaIndex (3,4,8),true,(27193/250000)⟩,
   ⟨areaIndex (2,3,7),true,(30019/250000)⟩, ⟨areaIndex (1,2,4),true,(271383/1000000)⟩, ⟨areaIndex (0,2,7),true,(26461/250000)⟩,
   ⟨areaIndex (3,4,7),false,(652659/1000000)⟩, ⟨areaIndex (1,3,4),true,(441193/1000000)⟩, ⟨areaIndex (1,2,3),true,(12243/40000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 33,[241, 224, 34, 22, 206],⟨areaIndex (0,2,5),true,(17987/125000)⟩⟩, .regular ⟨.polynomial 25,[0, 217, 237, 225, 187],⟨areaIndex (0,3,5),true,(127327/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 239, 26, 15, 234, 4, 213],⟨areaIndex (1,4,8),true,(119971/500000)⟩⟩, .regular ⟨.polynomial 27,[11, 231, 220, 16, 15, 232, 212],⟨areaIndex (0,7,8),true,(26421/250000)⟩⟩,
   .regular ⟨.polynomial 6,[223, 232, 221, 14, 28, 233, 213],⟨areaIndex (4,7,8),true,(22281/200000)⟩⟩, .regular ⟨.polynomial 28,[245, 232, 230, 246, 7, 27, 211],⟨areaIndex (0,2,4),true,(22563/100000)⟩⟩,
   .regular ⟨.polynomial 29,[14, 2, 223],⟨areaIndex (0,2,8),true,(19033/62500)⟩⟩, .regular ⟨.polynomial 9,[240, 236, 13],⟨areaIndex (1,2,3),true,(76519/250000)⟩⟩,
   .regular ⟨.polynomial 34,[236, 24, 12],⟨areaIndex (1,3,5),true,(222833/500000)⟩⟩, .regular ⟨.polynomial 10,[214, 15, 228],⟨areaIndex (3,4,7),false,(326329/500000)⟩⟩,
   .regular ⟨.polynomial 11,[229, 227, 5],⟨areaIndex (2,4,8),true,(59481/200000)⟩⟩, .regular ⟨.polynomial 12,[16, 225, 6],⟨areaIndex (3,4,7),true,(313177/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(313177/1000000)⟩, ⟨areaIndex (2,4,8),true,(59481/200000)⟩, ⟨areaIndex (3,4,7),false,(326329/500000)⟩,
   ⟨areaIndex (1,3,5),true,(222833/500000)⟩, ⟨areaIndex (1,2,3),true,(76519/250000)⟩, ⟨areaIndex (0,2,8),true,(19033/62500)⟩,
   ⟨areaIndex (0,2,4),true,(22563/100000)⟩, ⟨areaIndex (4,7,8),true,(22281/200000)⟩, ⟨areaIndex (0,7,8),true,(26421/250000)⟩,
   ⟨areaIndex (1,4,8),true,(119971/500000)⟩, ⟨areaIndex (0,3,5),true,(127327/500000)⟩, ⟨areaIndex (0,2,5),true,(17987/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 14,[4],⟨areaIndex (1,2,5),true,(76519/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,4, false⟩,[225, 241, 250, 30, 7, 20, 218],⟨areaIndex (2,4,8),false,(629593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[225, 17, 251, 7, 16, 239],⟨areaIndex (3,4,8),true,(13597/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[220, 3, 234, 21, 255, 9],⟨areaIndex (0,2,7),true,(52923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[221, 1, 5, 19, 260, 29, 258],⟨areaIndex (0,1,8),true,(48199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[222, 2, 6, 20, 4, 8, 244],⟨areaIndex (1,5,8),true,(247643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[4, 13, 235, 237, 243, 21],⟨areaIndex (2,3,7),true,(120077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[9, 14, 233, 4, 244, 0],⟨areaIndex (2,3,8),true,(118903/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[3, 257, 248],⟨areaIndex (0,1,3),true,(94699/250000)⟩⟩, .regular ⟨.polynomial 18,[5, 17, 238],⟨areaIndex (0,2,8),true,(30453/100000)⟩⟩,
   .regular ⟨.polynomial 19,[255, 251, 3],⟨areaIndex (1,2,3),true,(306077/1000000)⟩⟩, .regular ⟨.polynomial 30,[251, 20, 8],⟨areaIndex (1,3,4),true,(220859/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(220859/500000)⟩, ⟨areaIndex (1,2,3),true,(306077/1000000)⟩, ⟨areaIndex (0,2,8),true,(30453/100000)⟩,
   ⟨areaIndex (0,1,3),true,(94699/250000)⟩, ⟨areaIndex (2,3,8),true,(118903/1000000)⟩, ⟨areaIndex (2,3,7),true,(120077/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(247643/1000000)⟩, ⟨areaIndex (0,1,8),true,(48199/250000)⟩, ⟨areaIndex (0,2,7),true,(52923/500000)⟩,
   ⟨areaIndex (3,4,8),true,(13597/125000)⟩, ⟨areaIndex (2,4,8),false,(629593/1000000)⟩, ⟨areaIndex (1,2,5),true,(76519/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 0,[229, 5, 243],⟨areaIndex (3,4,7),false,(652657/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 26, 12, 250, 213],⟨areaIndex (1,2,4),true,(67847/250000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 6, 263, 250, 237],⟨areaIndex (3,5,8),true,(105491/1000000)⟩⟩, .regular ⟨.polynomial 22,[21, 243, 263, 252, 213],⟨areaIndex (0,3,4),true,(55899/200000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 244, 255, 253, 235],⟨areaIndex (2,4,5),true,(110211/1000000)⟩⟩, .regular ⟨.polynomial 33,[270, 253, 27, 16, 235],⟨areaIndex (0,2,5),true,(143899/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 246, 266, 254, 216],⟨areaIndex (0,3,5),true,(50931/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 268, 20, 10, 263, 3, 242],⟨areaIndex (1,4,8),true,(48033/200000)⟩⟩,
   .regular ⟨.polynomial 27,[16, 260, 249, 11, 10, 261, 241],⟨areaIndex (0,7,8),true,(105753/1000000)⟩⟩, .regular ⟨.polynomial 6,[252, 261, 250, 9, 22, 262, 242],⟨areaIndex (4,7,8),true,(111509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[274, 261, 259, 275, 6, 21, 240],⟨areaIndex (0,2,4),true,(225633/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 2, 252],⟨areaIndex (0,2,8),true,(304599/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(304599/1000000)⟩, ⟨areaIndex (0,2,4),true,(225633/1000000)⟩, ⟨areaIndex (4,7,8),true,(111509/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(105753/1000000)⟩, ⟨areaIndex (1,4,8),true,(48033/200000)⟩, ⟨areaIndex (0,3,5),true,(50931/200000)⟩,
   ⟨areaIndex (0,2,5),true,(143899/1000000)⟩, ⟨areaIndex (2,4,5),true,(110211/1000000)⟩, ⟨areaIndex (0,3,4),true,(55899/200000)⟩,
   ⟨areaIndex (3,5,8),true,(105491/1000000)⟩, ⟨areaIndex (1,2,4),true,(67847/250000)⟩, ⟨areaIndex (3,4,7),false,(652657/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 34,[264, 18, 9],⟨areaIndex (1,3,5),true,(223067/500000)⟩⟩, .regular ⟨.polynomial 11,[256, 254, 3],⟨areaIndex (2,4,8),true,(297509/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 252, 4],⟨areaIndex (3,4,7),true,(62657/200000)⟩⟩, .regular ⟨.polynomial 14,[16],⟨areaIndex (1,2,5),true,(306077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,4, false⟩,[251, 20, 277, 4, 12, 265],⟨areaIndex (3,4,8),true,(108777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[246, 2, 260, 22, 281, 6],⟨areaIndex (0,2,7),true,(105847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[247, 1, 4, 22, 286, 21, 284],⟨areaIndex (0,1,8),true,(24119/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[248, 2, 5, 23, 3, 6, 270],⟨areaIndex (1,5,8),true,(49569/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[19, 10, 258, 3, 269, 25],⟨areaIndex (2,3,8),true,(14863/125000)⟩⟩, .regular ⟨.polynomial 17,[2, 282, 273],⟨areaIndex (0,1,3),true,(47369/125000)⟩⟩,
   .regular ⟨.polynomial 18,[4, 13, 263],⟨areaIndex (0,2,8),true,(1523/5000)⟩⟩, .regular ⟨.polynomial 30,[275, 15, 6],⟨areaIndex (1,3,4),true,(220971/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(220971/500000)⟩, ⟨areaIndex (0,2,8),true,(1523/5000)⟩, ⟨areaIndex (0,1,3),true,(47369/125000)⟩,
   ⟨areaIndex (2,3,8),true,(14863/125000)⟩, ⟨areaIndex (1,5,8),true,(49569/200000)⟩, ⟨areaIndex (0,1,8),true,(24119/125000)⟩,
   ⟨areaIndex (0,2,7),true,(105847/1000000)⟩, ⟨areaIndex (3,4,8),true,(108777/1000000)⟩, ⟨areaIndex (1,2,5),true,(306077/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(62657/200000)⟩, ⟨areaIndex (2,4,8),true,(297509/1000000)⟩, ⟨areaIndex (1,3,5),true,(223067/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 36,[276, 4, 21],⟨areaIndex (1,3,5),true,(6974/15625)⟩⟩, .regular ⟨.polynomial 21,[26, 20, 9, 274, 237],⟨areaIndex (1,2,4),true,(271389/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 266, 286, 275, 236],⟨areaIndex (0,3,4),true,(34937/125000)⟩⟩, .regular ⟨.polynomial 33,[292, 275, 20, 11, 257],⟨areaIndex (0,2,5),true,(1439/10000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 289, 14, 6, 284, 1, 263],⟨areaIndex (1,4,8),true,(240261/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 281, 270, 7, 6, 282, 262],⟨areaIndex (0,7,8),true,(13223/125000)⟩⟩,
   .regular ⟨.polynomial 6,[273, 282, 271, 6, 16, 283, 263],⟨areaIndex (4,7,8),true,(111553/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 1, 272],⟨areaIndex (0,2,8),true,(304631/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[284, 3, 15],⟨areaIndex (1,3,4),true,(221019/500000)⟩⟩, .regular ⟨.polynomial 11,[276, 274, 2],⟨areaIndex (2,4,8),true,(297553/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[17, 272, 3],⟨areaIndex (3,4,7),true,(31333/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[264, 0, 278, 40, 19, 10, 286],⟨areaIndex (1,5,7),true,(214791/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(214791/1000000)⟩, ⟨areaIndex (3,4,7),true,(31333/100000)⟩, ⟨areaIndex (2,4,8),true,(297553/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(221019/500000)⟩, ⟨areaIndex (0,2,8),true,(304631/1000000)⟩, ⟨areaIndex (4,7,8),true,(111553/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(13223/125000)⟩, ⟨areaIndex (1,4,8),true,(240261/1000000)⟩, ⟨areaIndex (0,2,5),true,(1439/10000)⟩,
   ⟨areaIndex (0,3,4),true,(34937/125000)⟩, ⟨areaIndex (1,2,4),true,(271389/1000000)⟩, ⟨areaIndex (1,3,5),true,(6974/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[265, 19, 2, 15, 304, 14, 302],⟨areaIndex (0,1,8),true,(9651/50000)⟩⟩, .regular ⟨.polynomial 17,[0, 298, 289],⟨areaIndex (0,1,3),true,(18951/50000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 299, 4, 0, 294, 11, 273],⟨areaIndex (1,4,8),true,(120151/500000)⟩⟩, .regular ⟨.polynomial 27,[21, 291, 280, 1, 7, 292, 272],⟨areaIndex (0,7,8),true,(105797/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[283, 292, 281, 7, 6, 293, 273],⟨areaIndex (4,7,8),true,(111571/1000000)⟩⟩, .regular ⟨.polynomial 38,[290, 5, 281, 298, 36, 294, 253],⟨areaIndex (1,4,7),true,(37037/200000)⟩⟩,
   .regular ⟨.polynomial 39,[303, 2, 280],⟨areaIndex (0,3,7),true,(291797/1000000)⟩⟩, .regular ⟨.polynomial 11,[286, 284, 2],⟨areaIndex (2,4,8),true,(297571/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[27, 282, 3],⟨areaIndex (3,4,7),true,(78337/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(78337/250000)⟩, ⟨areaIndex (2,4,8),true,(297571/1000000)⟩, ⟨areaIndex (0,3,7),true,(291797/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(37037/200000)⟩, ⟨areaIndex (4,7,8),true,(111571/1000000)⟩, ⟨areaIndex (0,7,8),true,(105797/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(120151/500000)⟩, ⟨areaIndex (0,1,3),true,(18951/50000)⟩, ⟨areaIndex (0,1,8),true,(9651/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(18951/50000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,5),true,(1439/10000)⟩, ⟨areaIndex (0,3,5),true,(50931/200000)⟩,
   ⟨areaIndex (0,3,7),true,(291797/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(306077/1000000)⟩, ⟨areaIndex (1,2,4),false,(48513/62500)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),false,(22373/62500)⟩, ⟨areaIndex (1,4,7),true,(37037/200000)⟩, ⟨areaIndex (1,4,8),true,(120151/500000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (2,3,7),true,(120077/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(297571/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (3,4,7),true,(78337/250000)⟩, ⟨areaIndex (3,7,9),true,(97621/1000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(111571/1000000)⟩]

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
  have hsub : exported.all (state22.contains) = true := by decide +kernel
  intro e he
  exact hb23 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmmpStage0
