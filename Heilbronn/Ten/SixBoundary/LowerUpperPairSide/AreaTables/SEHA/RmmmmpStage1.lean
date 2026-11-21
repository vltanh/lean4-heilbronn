module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(134571/200000)), ((21139/200000),(201211/500000)), ((271157/500000),(881577/1000000)), ((813863/1000000),(907/1000)), ((168137/1000000),(747721/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((505921/1000000),(21419/25000)), ((146527/500000),(297231/500000)), ((85129/500000),(633301/1000000)), ((146527/500000),(36407/50000)), ((71/100),(1)), ((119863/1000000),(213/1000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,8) true, Bracket.fact (4,8,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(474782399/500000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,7),false,(2902035351/5000000000)⟩,
   ⟨areaIndex (0,2,3),false,(175854369333/200000000000)⟩, ⟨areaIndex (0,1,3),false,(76708009919/100000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(813863/1000000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(813863/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(8813/62500)⟩, ⟨areaIndex (0,3,4),true,(30413973291/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (474782399/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,7) false false
      [((-1),[9]), ((1),[0]), ((1),[3, 8]), ((-1),[0, 8])] (2902035351/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (175854369333/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (76708009919/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (813863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (8813/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (30413973291/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (0,2,3) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 8 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 7 8 0 2 3 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (0,2,3,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,2,3,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,5,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,5,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (3,7,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def terms24 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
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

def relation27 : Relation := .fan (1,2,3) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (2,3,4) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (2,4,5) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 3 0 7 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def terms33 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation34 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .six 5 8 0 2 3 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (0,3,8,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 27],⟨areaIndex (2,7,8),false,(139711/500000)⟩⟩, .regular ⟨.polynomial 1,[7, 34, 19],⟨areaIndex (0,2,7),false,(63409/125000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 34, 27],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 21, 16],⟨areaIndex (3,5,7),false,(115513/200000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 38, 41, 40, 11],⟨areaIndex (0,2,5),true,(20247/200000)⟩⟩, .regular ⟨.polynomial 5,[37, 31, 36, 32, 10],⟨areaIndex (0,8,9),true,(63051/500000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 28, 43, 30, 13],⟨areaIndex (1,2,5),true,(132497/1000000)⟩⟩, .regular ⟨.polynomial 7,[45, 24, 43, 30, 10],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 21, 3, 26, 8],⟨areaIndex (0,2,7),true,(8553/40000)⟩⟩, .regular ⟨.polynomial 9,[33, 22, 2, 27, 9],⟨areaIndex (1,2,7),true,(11869/125000)⟩⟩,
   .regular ⟨.polynomial 10,[45, 28, 43, 30, 16],⟨areaIndex (3,4,7),true,(104613/1000000)⟩⟩, .regular ⟨.polynomial 11,[45, 29, 44, 30, 17],⟨areaIndex (3,5,7),true,(273159/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(273159/1000000)⟩, ⟨areaIndex (3,4,7),true,(104613/1000000)⟩, ⟨areaIndex (1,2,7),true,(11869/125000)⟩,
   ⟨areaIndex (0,2,7),true,(8553/40000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (1,2,5),true,(132497/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(63051/500000)⟩, ⟨areaIndex (0,2,5),true,(20247/200000)⟩, ⟨areaIndex (3,5,7),false,(115513/200000)⟩,
   ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(63409/125000)⟩, ⟨areaIndex (2,7,8),false,(139711/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[45, 29, 43, 30, 18],⟨areaIndex (3,7,9),true,(102913/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 21, 7, 0, 10],⟨areaIndex (0,7,9),true,(64477/500000)⟩⟩,
   .regular ⟨.polynomial 14,[33, 41, 27, 46, 32, 42, 10],⟨areaIndex (0,2,8),true,(47737/250000)⟩⟩, .regular ⟨.polynomial 15,[51, 23, 32, 42, 7, 25, 19],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 1, 48],⟨areaIndex (2,3,8),false,(148831/250000)⟩⟩, .regular ⟨.polynomial 17,[21, 3, 4],⟨areaIndex (0,3,7),false,(55527/100000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 39, 36],⟨areaIndex (1,2,3),true,(35119/125000)⟩⟩, .regular ⟨.polynomial 19,[37, 34, 8],⟨areaIndex (2,3,4),true,(290613/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 38, 8],⟨areaIndex (2,5,7),false,(291703/500000)⟩⟩, .regular ⟨.polynomial 21,[39, 5, 31],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 22,[34, 6, 31],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 23,[33, 10, 31],⟨areaIndex (3,8,9),true,(288913/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(288913/1000000)⟩, ⟨areaIndex (2,5,7),true,(72861/250000)⟩, ⟨areaIndex (2,3,8),true,(72861/250000)⟩,
   ⟨areaIndex (2,5,7),false,(291703/500000)⟩, ⟨areaIndex (2,3,4),true,(290613/1000000)⟩, ⟨areaIndex (1,2,3),true,(35119/125000)⟩,
   ⟨areaIndex (0,3,7),false,(55527/100000)⟩, ⟨areaIndex (2,3,8),false,(148831/250000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩,
   ⟨areaIndex (0,2,8),true,(47737/250000)⟩, ⟨areaIndex (0,7,9),true,(64477/500000)⟩, ⟨areaIndex (3,7,9),true,(102913/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [53, 3] ⟨areaIndex (0,2,5),true,(119889/1000000)⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (1,2,5),true,(35119/125000)⟩⟩,
   .regular ⟨.polynomial 26,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[33, 45, 60, 18, 64, 29, 28],⟨areaIndex (1,5,7),false,(807609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[34, 46, 61, 19, 3, 1],⟨areaIndex (2,5,7),false,(510589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[35, 47, 62, 20, 64, 9],⟨areaIndex (3,4,7),true,(54149/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[36, 8, 62, 15, 60, 46, 41],⟨areaIndex (4,5,8),true,(112673/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[13, 41, 58, 63, 62, 17],⟨areaIndex (0,8,9),true,(137833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[36, 8, 0, 64, 70, 13, 55],⟨areaIndex (1,2,8),true,(125911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[37, 9, 1, 65, 37],⟨areaIndex (3,8,9),false,(34769/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[7, 22, 11, 52, 40, 68],⟨areaIndex (0,3,7),false,(492123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[8, 23, 12, 53, 8],⟨areaIndex (3,5,7),false,(130639/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(130639/250000)⟩, ⟨areaIndex (0,3,7),false,(492123/1000000)⟩, ⟨areaIndex (3,8,9),false,(34769/62500)⟩,
   ⟨areaIndex (1,2,8),true,(125911/1000000)⟩, ⟨areaIndex (0,8,9),true,(137833/1000000)⟩, ⟨areaIndex (4,5,8),true,(112673/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(54149/500000)⟩, ⟨areaIndex (2,5,7),false,(510589/1000000)⟩, ⟨areaIndex (1,5,7),false,(807609/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(35119/125000)⟩, ⟨areaIndex (0,2,5),true,(119889/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[2, 44, 23, 46, 67, 4],⟨areaIndex (0,7,9),true,(141517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 45, 24, 47, 18, 4, 60],⟨areaIndex (1,2,7),true,(130509/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[65, 22],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩, .regular ⟨.polynomial 27,[1, 60, 57],⟨areaIndex (1,2,3),true,(316509/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[58, 55, 10],⟨areaIndex (2,3,4),true,(147149/500000)⟩⟩, .regular ⟨.polynomial 29,[55, 53, 10],⟨areaIndex (2,4,5),true,(298673/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[74, 5, 73, 69, 7],⟨areaIndex (0,8,9),true,(157893/1000000)⟩⟩, .regular ⟨.polynomial 7,[81, 60, 4, 66, 46],⟨areaIndex (0,2,9),true,(4279/40000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 21, 19, 62, 17],⟨areaIndex (0,2,7),true,(238923/1000000)⟩⟩, .regular ⟨.polynomial 9,[5, 22, 19, 63, 18],⟨areaIndex (1,2,7),true,(13051/100000)⟩⟩,
   .regular ⟨.polynomial 10,[81, 64, 79, 5, 52],⟨areaIndex (3,4,7),true,(109467/1000000)⟩⟩, .regular ⟨.polynomial 30,[32, 56, 74, 59, 46],⟨areaIndex (0,5,8),true,(47253/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(47253/500000)⟩, ⟨areaIndex (3,4,7),true,(109467/1000000)⟩, ⟨areaIndex (1,2,7),true,(13051/100000)⟩,
   ⟨areaIndex (0,2,7),true,(238923/1000000)⟩, ⟨areaIndex (0,2,9),true,(4279/40000)⟩, ⟨areaIndex (0,8,9),true,(157893/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(298673/1000000)⟩, ⟨areaIndex (2,3,4),true,(147149/500000)⟩, ⟨areaIndex (1,2,3),true,(316509/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(352647/500000)⟩, ⟨areaIndex (1,2,7),true,(130509/1000000)⟩, ⟨areaIndex (0,7,9),true,(141517/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[67, 75, 25, 80, 66, 0, 12],⟨areaIndex (0,2,8),true,(53383/250000)⟩⟩, .regular ⟨.polynomial 31,[76, 66, 57, 10, 6, 67, 32],⟨areaIndex (0,7,9),true,(149373/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 58, 67, 77, 6, 60, 54],⟨areaIndex (2,7,8),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 2, 83],⟨areaIndex (2,3,8),false,(28637/50000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 79, 61],⟨areaIndex (0,5,7),true,(140253/500000)⟩⟩, .regular ⟨.polynomial 18,[7, 74, 71],⟨areaIndex (1,2,3),true,(31651/100000)⟩⟩,
   .regular ⟨.polynomial 19,[72, 69, 7],⟨areaIndex (2,3,4),true,(295467/1000000)⟩⟩, .regular ⟨.polynomial 21,[73, 4, 65],⟨areaIndex (2,3,8),true,(292957/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[68, 5, 65],⟨areaIndex (2,5,7),true,(292957/1000000)⟩⟩, .support 24 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [4, 28] ⟨areaIndex (0,2,5),true,(70251/500000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [5, 23] ⟨areaIndex (0,3,5),true,(72783/500000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[65, 77, 92, 14, 1, 32],⟨areaIndex (2,5,7),false,(508409/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(508409/1000000)⟩, ⟨areaIndex (0,3,5),true,(72783/500000)⟩, ⟨areaIndex (0,2,5),true,(70251/500000)⟩,
   ⟨areaIndex (2,5,7),true,(292957/1000000)⟩, ⟨areaIndex (2,3,8),true,(292957/1000000)⟩, ⟨areaIndex (2,3,4),true,(295467/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(31651/100000)⟩, ⟨areaIndex (0,5,7),true,(140253/500000)⟩, ⟨areaIndex (2,3,8),false,(28637/50000)⟩,
   ⟨areaIndex (2,7,8),true,(106957/1000000)⟩, ⟨areaIndex (0,7,9),true,(149373/1000000)⟩, ⟨areaIndex (0,2,8),true,(53383/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[66, 78, 93, 15, 95, 5],⟨areaIndex (3,4,7),true,(54919/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[67, 79, 94, 16, 2, 80],⟨areaIndex (3,5,7),true,(273641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[68, 6, 94, 13, 92, 20, 73],⟨areaIndex (4,5,8),true,(114753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[28, 73, 90, 95, 94, 13],⟨areaIndex (0,8,9),true,(79689/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[29, 74, 91, 96, 102, 10, 18],⟨areaIndex (1,2,8),true,(71163/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[69, 41, 1, 97, 69],⟨areaIndex (3,8,9),false,(534759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[39, 4, 9, 84, 72, 7],⟨areaIndex (0,3,7),false,(490189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[40, 5, 10, 85, 40],⟨areaIndex (3,5,7),false,(521043/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[2, 76, 55, 78, 99, 4],⟨areaIndex (0,7,9),true,(30273/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 77, 56, 79, 15, 4, 92],⟨areaIndex (1,2,7),true,(141363/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[97, 19],⟨areaIndex (0,2,3),true,(706807/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 92, 89],⟨areaIndex (1,2,3),true,(327363/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(327363/1000000)⟩, ⟨areaIndex (0,2,3),true,(706807/1000000)⟩, ⟨areaIndex (1,2,7),true,(141363/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(30273/200000)⟩, ⟨areaIndex (3,5,7),false,(521043/1000000)⟩, ⟨areaIndex (0,3,7),false,(490189/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(534759/1000000)⟩, ⟨areaIndex (1,2,8),true,(71163/500000)⟩, ⟨areaIndex (0,8,9),true,(79689/500000)⟩,
   ⟨areaIndex (4,5,8),true,(114753/1000000)⟩, ⟨areaIndex (3,5,7),true,(273641/1000000)⟩, ⟨areaIndex (3,4,7),true,(54919/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 28,[90, 87, 11],⟨areaIndex (2,3,4),true,(147919/500000)⟩⟩, .regular ⟨.polynomial 29,[87, 85, 10],⟨areaIndex (2,4,5),true,(300753/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[106, 5, 105, 101, 7],⟨areaIndex (0,8,9),true,(2506/15625)⟩⟩, .regular ⟨.polynomial 7,[113, 92, 4, 98, 78],⟨areaIndex (0,2,9),true,(53589/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 19, 18, 94, 49],⟨areaIndex (0,2,7),true,(121351/500000)⟩⟩, .regular ⟨.polynomial 10,[112, 95, 110, 4, 83],⟨areaIndex (3,4,7),true,(27489/250000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 87, 105, 90, 77],⟨areaIndex (0,5,8),true,(102023/1000000)⟩⟩, .regular ⟨.polynomial 14,[98, 106, 22, 111, 97, 0, 11],⟨areaIndex (0,2,8),true,(53941/250000)⟩⟩,
   .regular ⟨.polynomial 31,[107, 97, 88, 9, 5, 98, 28],⟨areaIndex (0,7,9),true,(155913/1000000)⟩⟩, .regular ⟨.polynomial 15,[10, 89, 98, 108, 5, 91, 85],⟨areaIndex (2,7,8),true,(2679/25000)⟩⟩,
   .regular ⟨.polynomial 16,[88, 2, 114],⟨areaIndex (2,3,8),false,(142627/250000)⟩⟩, .regular ⟨.polynomial 32,[4, 110, 92],⟨areaIndex (0,5,7),true,(288023/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(288023/1000000)⟩, ⟨areaIndex (2,3,8),false,(142627/250000)⟩, ⟨areaIndex (2,7,8),true,(2679/25000)⟩,
   ⟨areaIndex (0,7,9),true,(155913/1000000)⟩, ⟨areaIndex (0,2,8),true,(53941/250000)⟩, ⟨areaIndex (0,5,8),true,(102023/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27489/250000)⟩, ⟨areaIndex (0,2,7),true,(121351/500000)⟩, ⟨areaIndex (0,2,9),true,(53589/500000)⟩,
   ⟨areaIndex (0,8,9),true,(2506/15625)⟩, ⟨areaIndex (2,4,5),true,(300753/1000000)⟩, ⟨areaIndex (2,3,4),true,(147919/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[102, 99, 6],⟨areaIndex (2,3,4),true,(73989/250000)⟩⟩, .regular ⟨.polynomial 21,[103, 3, 95],⟨areaIndex (2,3,8),true,(7329/25000)⟩⟩,
   .regular ⟨.polynomial 22,[98, 4, 95],⟨areaIndex (2,5,7),true,(7329/25000)⟩⟩, .support 24 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 27] ⟨areaIndex (0,2,5),true,(144881/1000000)⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 21] ⟨areaIndex (0,3,5),true,(150011/1000000)⟩, .regular ⟨.polynomial 25,[17],⟨areaIndex (1,2,5),true,(327363/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[96, 108, 123, 13, 125, 5],⟨areaIndex (3,4,7),true,(109993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[97, 109, 124, 14, 2, 110],⟨areaIndex (3,5,7),true,(274111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[98, 6, 124, 12, 122, 18, 103],⟨areaIndex (4,5,8),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[26, 103, 120, 125, 124, 12],⟨areaIndex (0,8,9),true,(161247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[27, 104, 121, 126, 132, 22, 24],⟨areaIndex (1,2,8),true,(146639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[99, 71, 1, 127, 99],⟨areaIndex (3,8,9),false,(53289/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(53289/100000)⟩, ⟨areaIndex (1,2,8),true,(146639/1000000)⟩, ⟨areaIndex (0,8,9),true,(161247/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(114973/1000000)⟩, ⟨areaIndex (3,5,7),true,(274111/1000000)⟩, ⟨areaIndex (3,4,7),true,(109993/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(327363/1000000)⟩, ⟨areaIndex (0,3,5),true,(150011/1000000)⟩, ⟨areaIndex (0,2,5),true,(144881/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(7329/25000)⟩, ⟨areaIndex (2,3,8),true,(7329/25000)⟩, ⟨areaIndex (2,3,4),true,(73989/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[69, 4, 9, 114, 102, 7],⟨areaIndex (0,3,7),false,(7649/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[70, 5, 10, 115, 70],⟨areaIndex (3,5,7),false,(13021/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 106, 85, 108, 26, 3, 121],⟨areaIndex (1,2,7),true,(144259/1000000)⟩⟩, .regular ⟨.polynomial 0,[126, 17],⟨areaIndex (0,2,3),true,(70701/100000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 121, 118],⟨areaIndex (1,2,3),true,(330259/1000000)⟩⟩, .regular ⟨.polynomial 28,[119, 116, 10],⟨areaIndex (2,3,4),true,(295993/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[116, 114, 9],⟨areaIndex (2,4,5),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 5,[135, 22, 134, 130, 6],⟨areaIndex (0,8,9),true,(80731/500000)⟩⟩,
   .regular ⟨.polynomial 7,[142, 121, 4, 127, 107],⟨areaIndex (0,2,9),true,(21441/200000)⟩⟩, .regular ⟨.polynomial 8,[5, 18, 17, 123, 78],⟨areaIndex (0,2,7),true,(121687/500000)⟩⟩,
   .regular ⟨.polynomial 10,[141, 124, 139, 4, 112],⟨areaIndex (3,4,7),true,(22001/200000)⟩⟩, .regular ⟨.polynomial 34,[144, 20, 23, 17, 79],⟨areaIndex (0,2,5),true,(37627/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(37627/250000)⟩, ⟨areaIndex (3,4,7),true,(22001/200000)⟩, ⟨areaIndex (0,2,7),true,(121687/500000)⟩,
   ⟨areaIndex (0,2,9),true,(21441/200000)⟩, ⟨areaIndex (0,8,9),true,(80731/500000)⟩, ⟨areaIndex (2,4,5),true,(300973/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(295993/1000000)⟩, ⟨areaIndex (1,2,3),true,(330259/1000000)⟩, ⟨areaIndex (0,2,3),true,(70701/100000)⟩,
   ⟨areaIndex (1,2,7),true,(144259/1000000)⟩, ⟨areaIndex (3,5,7),false,(13021/25000)⟩, ⟨areaIndex (0,3,7),false,(7649/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 30,[28, 117, 135, 120, 107],⟨areaIndex (0,5,8),true,(20553/200000)⟩⟩, .regular ⟨.polynomial 14,[128, 136, 22, 141, 127, 0, 11],⟨areaIndex (0,2,8),true,(13501/62500)⟩⟩,
   .regular ⟨.polynomial 31,[137, 127, 118, 10, 6, 128, 27],⟨areaIndex (0,7,9),true,(39183/250000)⟩⟩, .regular ⟨.polynomial 15,[11, 119, 128, 138, 6, 121, 115],⟨areaIndex (2,7,8),true,(107187/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[118, 2, 144],⟨areaIndex (2,3,8),false,(35641/62500)⟩⟩, .regular ⟨.polynomial 32,[4, 140, 122],⟨areaIndex (0,5,7),true,(57753/200000)⟩⟩,
   .regular ⟨.polynomial 19,[132, 129, 7],⟨areaIndex (2,3,4),true,(59201/200000)⟩⟩, .regular ⟨.polynomial 21,[133, 3, 125],⟨areaIndex (2,3,8),true,(293187/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[128, 4, 125],⟨areaIndex (2,5,7),true,(293187/1000000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 20] ⟨areaIndex (0,3,5),true,(75291/500000)⟩,
   .regular ⟨.polynomial 25,[17],⟨areaIndex (1,2,5),true,(330259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[125, 137, 152, 13, 154, 4],⟨areaIndex (3,4,7),true,(110009/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(110009/1000000)⟩, ⟨areaIndex (1,2,5),true,(330259/1000000)⟩, ⟨areaIndex (0,3,5),true,(75291/500000)⟩,
   ⟨areaIndex (2,5,7),true,(293187/1000000)⟩, ⟨areaIndex (2,3,8),true,(293187/1000000)⟩, ⟨areaIndex (2,3,4),true,(59201/200000)⟩,
   ⟨areaIndex (0,5,7),true,(57753/200000)⟩, ⟨areaIndex (2,3,8),false,(35641/62500)⟩, ⟨areaIndex (2,7,8),true,(107187/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(39183/250000)⟩, ⟨areaIndex (0,2,8),true,(13501/62500)⟩, ⟨areaIndex (0,5,8),true,(20553/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[126, 138, 153, 14, 2, 139],⟨areaIndex (3,5,7),true,(68543/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[127, 5, 153, 11, 151, 18, 132],⟨areaIndex (4,5,8),true,(114997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[25, 132, 149, 154, 153, 11],⟨areaIndex (0,8,9),true,(80809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[26, 133, 150, 155, 161, 22, 24],⟨areaIndex (1,2,8),true,(147811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[128, 100, 1, 156, 128],⟨areaIndex (3,8,9),false,(532519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[98, 4, 8, 143, 131, 7],⟨areaIndex (0,3,7),false,(122363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[99, 5, 9, 144, 99],⟨areaIndex (3,5,7),false,(520813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 135, 114, 137, 26, 3, 150],⟨areaIndex (1,2,7),true,(145027/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 16],⟨areaIndex (0,2,3),true,(707037/1000000)⟩⟩, .regular ⟨.polynomial 27,[1, 150, 147],⟨areaIndex (1,2,3),true,(331027/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[148, 145, 10],⟨areaIndex (2,3,4),true,(296009/1000000)⟩⟩, .regular ⟨.polynomial 29,[145, 143, 9],⟨areaIndex (2,4,5),true,(300997/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(300997/1000000)⟩, ⟨areaIndex (2,3,4),true,(296009/1000000)⟩, ⟨areaIndex (1,2,3),true,(331027/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(707037/1000000)⟩, ⟨areaIndex (1,2,7),true,(145027/1000000)⟩, ⟨areaIndex (3,5,7),false,(520813/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(122363/250000)⟩, ⟨areaIndex (3,8,9),false,(532519/1000000)⟩, ⟨areaIndex (1,2,8),true,(147811/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(80809/500000)⟩, ⟨areaIndex (4,5,8),true,(114997/1000000)⟩, ⟨areaIndex (3,5,7),true,(68543/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 5,[164, 21, 163, 159, 6],⟨areaIndex (0,8,9),true,(80823/500000)⟩⟩, .regular ⟨.polynomial 7,[171, 150, 4, 156, 136],⟨areaIndex (0,2,9),true,(107209/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 17, 26, 152, 107],⟨areaIndex (0,2,7),true,(243981/1000000)⟩⟩, .regular ⟨.polynomial 10,[170, 153, 168, 4, 141],⟨areaIndex (3,4,7),true,(11001/100000)⟩⟩,
   .regular ⟨.polynomial 34,[173, 19, 22, 17, 108],⟨areaIndex (0,2,5),true,(151847/1000000)⟩⟩, .regular ⟨.polynomial 30,[27, 146, 164, 149, 136],⟨areaIndex (0,5,8),true,(102849/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[157, 165, 21, 170, 156, 0, 11],⟨areaIndex (0,2,8),true,(216047/1000000)⟩⟩, .regular ⟨.polynomial 31,[166, 156, 147, 10, 6, 157, 26],⟨areaIndex (0,7,9),true,(31367/200000)⟩⟩,
   .regular ⟨.polynomial 15,[11, 148, 157, 167, 6, 150, 144],⟨areaIndex (2,7,8),true,(10719/100000)⟩⟩, .regular ⟨.polynomial 16,[147, 2, 173],⟨areaIndex (2,3,8),false,(22809/40000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 169, 151],⟨areaIndex (0,5,7),true,(288849/1000000)⟩⟩, .regular ⟨.polynomial 19,[161, 158, 7],⟨areaIndex (2,3,4),true,(29601/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(29601/100000)⟩, ⟨areaIndex (0,5,7),true,(288849/1000000)⟩, ⟨areaIndex (2,3,8),false,(22809/40000)⟩,
   ⟨areaIndex (2,7,8),true,(10719/100000)⟩, ⟨areaIndex (0,7,9),true,(31367/200000)⟩, ⟨areaIndex (0,2,8),true,(216047/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(102849/1000000)⟩, ⟨areaIndex (0,2,5),true,(151847/1000000)⟩, ⟨areaIndex (3,4,7),true,(11001/100000)⟩,
   ⟨areaIndex (0,2,7),true,(243981/1000000)⟩, ⟨areaIndex (0,2,9),true,(107209/1000000)⟩, ⟨areaIndex (0,8,9),true,(80823/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[162, 3, 154],⟨areaIndex (2,3,8),true,(29319/100000)⟩⟩, .regular ⟨.polynomial 22,[157, 4, 154],⟨areaIndex (2,5,7),true,(29319/100000)⟩⟩,
   .support 33 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 20] ⟨areaIndex (0,3,5),true,(150649/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[153, 165, 180, 12, 0, 166],⟨areaIndex (3,5,7),true,(274179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[154, 3, 180, 9, 178, 16, 159],⟨areaIndex (4,5,8),true,(114999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[23, 159, 176, 181, 180, 9],⟨areaIndex (0,8,9),true,(32333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[24, 160, 177, 182, 188, 20, 22],⟨areaIndex (1,2,8),true,(9257/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[155, 127, 1, 183, 155],⟨areaIndex (3,8,9),false,(66559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[125, 4, 6, 170, 158, 5],⟨areaIndex (0,3,7),false,(244721/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[126, 5, 7, 171, 126],⟨areaIndex (3,5,7),false,(52081/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 162, 141, 164, 24, 3, 177],⟨areaIndex (1,2,7),true,(18153/125000)⟩⟩, .regular ⟨.polynomial 0,[182, 14],⟨areaIndex (0,2,3),true,(4419/6250)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(4419/6250)⟩, ⟨areaIndex (1,2,7),true,(18153/125000)⟩, ⟨areaIndex (3,5,7),false,(52081/100000)⟩,
   ⟨areaIndex (0,3,7),false,(244721/500000)⟩, ⟨areaIndex (3,8,9),false,(66559/125000)⟩, ⟨areaIndex (1,2,8),true,(9257/62500)⟩,
   ⟨areaIndex (0,8,9),true,(32333/200000)⟩, ⟨areaIndex (4,5,8),true,(114999/1000000)⟩, ⟨areaIndex (3,5,7),true,(274179/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(150649/1000000)⟩, ⟨areaIndex (2,5,7),true,(29319/100000)⟩, ⟨areaIndex (2,3,8),true,(29319/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 27,[1, 177, 174],⟨areaIndex (1,2,3),true,(41403/125000)⟩⟩, .regular ⟨.polynomial 29,[171, 169, 8],⟨areaIndex (2,4,5),true,(300999/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[190, 18, 189, 185, 5],⟨areaIndex (0,8,9),true,(161669/1000000)⟩⟩, .regular ⟨.polynomial 8,[3, 13, 22, 177, 132],⟨areaIndex (0,2,7),true,(122061/500000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 169, 187, 172, 159],⟨areaIndex (0,5,8),true,(5143/50000)⟩⟩, .regular ⟨.polynomial 14,[180, 188, 15, 193, 179, 0, 7],⟨areaIndex (0,2,8),true,(216051/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[189, 179, 170, 6, 3, 180, 20],⟨areaIndex (0,7,9),true,(9803/62500)⟩⟩, .regular ⟨.polynomial 15,[7, 171, 180, 190, 29, 173, 167],⟨areaIndex (2,7,8),true,(107191/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 191, 173],⟨areaIndex (0,5,7),true,(14443/50000)⟩⟩, .regular ⟨.polynomial 21,[183, 1, 175],⟨areaIndex (2,3,8),true,(293191/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[178, 2, 175],⟨areaIndex (2,5,7),true,(293191/1000000)⟩⟩, .support 33 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 14] ⟨areaIndex (0,3,5),true,(75329/500000)⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(75329/500000)⟩, ⟨areaIndex (2,5,7),true,(293191/1000000)⟩, ⟨areaIndex (2,3,8),true,(293191/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(14443/50000)⟩, ⟨areaIndex (2,7,8),true,(107191/1000000)⟩, ⟨areaIndex (0,7,9),true,(9803/62500)⟩,
   ⟨areaIndex (0,2,8),true,(216051/1000000)⟩, ⟨areaIndex (0,5,8),true,(5143/50000)⟩, ⟨areaIndex (0,2,7),true,(122061/500000)⟩,
   ⟨areaIndex (0,8,9),true,(161669/1000000)⟩, ⟨areaIndex (2,4,5),true,(300999/1000000)⟩, ⟨areaIndex (1,2,3),true,(41403/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(699001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[175, 187, 202, 9, 1, 188],⟨areaIndex (3,5,7),true,(13709/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[17, 180, 197, 202, 201, 7],⟨areaIndex (0,8,9),true,(161671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[18, 181, 198, 203, 209, 14, 16],⟨areaIndex (1,2,8),true,(37047/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[176, 148, 1, 204, 176],⟨areaIndex (3,8,9),false,(266233/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[146, 3, 6, 191, 179, 5],⟨areaIndex (0,3,7),false,(3059/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[1, 182, 161, 184, 17, 2, 197],⟨areaIndex (1,2,7),true,(72637/500000)⟩⟩, .regular ⟨.polynomial 0,[202, 11],⟨areaIndex (0,2,3),true,(707041/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 197, 194],⟨areaIndex (1,2,3),true,(165637/500000)⟩⟩, .regular ⟨.polynomial 5,[209, 14, 208, 204, 3],⟨areaIndex (0,8,9),true,(20209/125000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 187, 205, 190, 177],⟨areaIndex (0,5,8),true,(102861/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 188, 197, 0, 212, 191, 177],⟨areaIndex (3,5,8),true,(12477/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12477/62500)⟩, ⟨areaIndex (0,5,8),true,(102861/1000000)⟩, ⟨areaIndex (0,8,9),true,(20209/125000)⟩,
   ⟨areaIndex (1,2,3),true,(165637/500000)⟩, ⟨areaIndex (0,2,3),true,(707041/1000000)⟩, ⟨areaIndex (1,2,7),true,(72637/500000)⟩,
   ⟨areaIndex (0,3,7),false,(3059/6250)⟩, ⟨areaIndex (3,8,9),false,(266233/500000)⟩, ⟨areaIndex (1,2,8),true,(37047/250000)⟩,
   ⟨areaIndex (0,8,9),true,(161671/1000000)⟩, ⟨areaIndex (3,5,7),true,(13709/50000)⟩, ⟨areaIndex (2,3,4),false,(699001/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 37,[212, 184, 2],⟨areaIndex (3,8,9),false,(106493/200000)⟩⟩, .regular ⟨.polynomial 32,[2, 208, 190],⟨areaIndex (0,5,7),true,(288861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[8, 192, 209, 214, 220, 5, 7],⟨areaIndex (1,2,8),true,(148207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[2, 191, 170, 193, 6, 0, 206],⟨areaIndex (1,2,7),true,(145287/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 205, 202],⟨areaIndex (1,2,3),true,(331287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[11, 195, 212, 217, 223, 0, 1],⟨areaIndex (1,2,8),true,(37053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[5, 194, 173, 196, 1, 0, 209],⟨areaIndex (1,2,7),true,(14529/100000)⟩⟩, .regular ⟨.polynomial 27,[0, 208, 205],⟨areaIndex (1,2,3),true,(33129/100000)⟩⟩,
   .regular ⟨.polynomial 25,[0],⟨areaIndex (1,2,5),true,(33129/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[162, 9, 201, 23, 0, 211],⟨areaIndex (1,5,8),true,(156367/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(156367/1000000)⟩, ⟨areaIndex (1,2,5),true,(33129/100000)⟩, ⟨areaIndex (1,2,3),true,(33129/100000)⟩,
   ⟨areaIndex (1,2,7),true,(14529/100000)⟩, ⟨areaIndex (1,2,8),true,(37053/250000)⟩, ⟨areaIndex (1,2,3),true,(331287/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(145287/1000000)⟩, ⟨areaIndex (1,2,8),true,(148207/1000000)⟩, ⟨areaIndex (0,5,7),true,(288861/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(106493/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(288861/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(156367/1000000)⟩, ⟨areaIndex (2,3,4),true,(29601/100000)⟩, ⟨areaIndex (2,3,4),false,(699001/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(293191/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(288913/1000000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpStage1
