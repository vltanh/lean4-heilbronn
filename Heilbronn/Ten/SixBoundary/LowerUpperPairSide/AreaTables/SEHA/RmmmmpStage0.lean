module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(692393/1000000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((42747/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((79249/250000),(907/1000)), ((119863/1000000),(865791/1000000)), ((21133/200000),(645551/1000000)), ((212863/1000000),(177089/200000)), ((71/100),(1)), ((119863/1000000),(595037/1000000))]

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
  [⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(84136739043/200000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (881585595239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (84136739043/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (118414404761/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 8 2 3 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 7 8 0 2 3 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,3,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,5,7,8)

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (3,7,8,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def terms20 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,3,4) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (2,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 3 0 7 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 8 0 2 3 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (0,5,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (1,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (1,5,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .affine (0,3,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 26],⟨areaIndex (2,7,8),false,(35217/125000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 18],⟨areaIndex (0,2,7),false,(254793/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 27, 10],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 35, 27],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 21, 16],⟨areaIndex (3,5,7),false,(148351/250000)⟩⟩, .regular ⟨.polynomial 5,[37, 30, 36, 31, 2],⟨areaIndex (0,8,9),true,(60877/500000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 22, 43, 28, 9],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[44, 19, 43, 24, 7],⟨areaIndex (0,2,7),true,(209523/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[42, 25, 41, 26, 13],⟨areaIndex (3,5,7),true,(57361/250000)⟩⟩, .regular ⟨.polynomial 9,[42, 25, 40, 26, 14],⟨areaIndex (3,7,9),true,(102643/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 24, 39, 27, 8],⟨areaIndex (3,4,7),true,(20367/200000)⟩⟩, .regular ⟨.polynomial 11,[42, 17, 5, 1, 7],⟨areaIndex (0,7,9),true,(25631/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(25631/200000)⟩, ⟨areaIndex (3,4,7),true,(20367/200000)⟩, ⟨areaIndex (3,7,9),true,(102643/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(57361/250000)⟩, ⟨areaIndex (0,2,7),true,(209523/1000000)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,8,9),true,(60877/500000)⟩, ⟨areaIndex (3,5,7),false,(148351/250000)⟩, ⟨areaIndex (3,8,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(254793/500000)⟩, ⟨areaIndex (2,7,8),false,(35217/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[30, 38, 24, 44, 29, 39, 7],⟨areaIndex (0,2,8),true,(83533/500000)⟩⟩, .regular ⟨.polynomial 13,[50, 19, 29, 39, 6, 22, 17],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩,
   .regular ⟨.polynomial 14,[18, 2, 4],⟨areaIndex (0,3,7),false,(556339/1000000)⟩⟩, .regular ⟨.polynomial 15,[32, 29, 4],⟨areaIndex (2,3,4),true,(57567/200000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 33, 7],⟨areaIndex (2,5,7),false,(8037/12500)⟩⟩, .regular ⟨.polynomial 17,[34, 3, 26],⟨areaIndex (2,3,8),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 4, 25],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩, .regular ⟨.polynomial 19,[28, 9, 25],⟨areaIndex (3,8,9),true,(288643/1000000)⟩⟩,
   .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [48, 3] ⟨areaIndex (0,2,5),true,(103647/1000000)⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [49, 6] ⟨areaIndex (0,3,5),true,(127271/1000000)⟩,
   .regular ⟨.polynomial 22,[45],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 23,[33],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(127271/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(103647/1000000)⟩, ⟨areaIndex (3,8,9),true,(288643/1000000)⟩, ⟨areaIndex (2,5,7),true,(72861/250000)⟩,
   ⟨areaIndex (2,3,8),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(8037/12500)⟩, ⟨areaIndex (2,3,4),true,(57567/200000)⟩,
   ⟨areaIndex (0,3,7),false,(556339/1000000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩, ⟨areaIndex (0,2,8),true,(83533/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[29, 41, 57, 16, 62, 26, 25],⟨areaIndex (1,5,7),false,(101011/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[30, 42, 58, 17, 4, 1],⟨areaIndex (2,5,7),false,(513343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[31, 43, 59, 18, 61, 10],⟨areaIndex (3,4,7),true,(3237/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[32, 44, 60, 19, 5, 45],⟨areaIndex (3,5,7),true,(233059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[33, 10, 60, 15, 58, 43, 38],⟨areaIndex (4,5,8),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[14, 38, 55, 61, 60, 17],⟨areaIndex (0,8,9),true,(68717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[34, 10, 0, 62, 69, 53, 52],⟨areaIndex (1,2,8),true,(5019/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[35, 11, 1, 63, 36, 47],⟨areaIndex (2,3,8),false,(306257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[36, 12, 2, 64, 36],⟨areaIndex (3,8,9),false,(556703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[9, 5, 14, 50, 38, 11],⟨areaIndex (0,3,7),false,(30929/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 6, 15, 51, 10],⟨areaIndex (3,5,7),false,(130639/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[2, 41, 25, 44, 66, 5],⟨areaIndex (0,7,9),true,(5651/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(5651/40000)⟩, ⟨areaIndex (3,5,7),false,(130639/250000)⟩, ⟨areaIndex (0,3,7),false,(30929/62500)⟩,
   ⟨areaIndex (3,8,9),false,(556703/1000000)⟩, ⟨areaIndex (2,3,8),false,(306257/500000)⟩, ⟨areaIndex (1,2,8),true,(5019/40000)⟩,
   ⟨areaIndex (0,8,9),true,(68717/500000)⟩, ⟨areaIndex (4,5,8),true,(112621/1000000)⟩, ⟨areaIndex (3,5,7),true,(233059/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3237/31250)⟩, ⟨areaIndex (2,5,7),false,(513343/1000000)⟩, ⟨areaIndex (1,5,7),false,(101011/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 42, 26, 45, 59, 5, 58],⟨areaIndex (1,2,7),true,(130059/1000000)⟩⟩, .regular ⟨.polynomial 0,[63, 23],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 58, 55],⟨areaIndex (1,2,3),true,(316059/1000000)⟩⟩, .regular ⟨.polynomial 25,[56, 53, 12],⟨areaIndex (2,3,4),true,(18099/62500)⟩⟩,
   .regular ⟨.polynomial 26,[53, 51, 11],⟨areaIndex (2,4,5),true,(298621/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 5, 72, 67, 7],⟨areaIndex (0,8,9),true,(156973/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[81, 58, 4, 64, 45],⟨areaIndex (0,2,9),true,(4279/40000)⟩⟩, .regular ⟨.polynomial 7,[5, 24, 22, 60, 19],⟨areaIndex (0,2,7),true,(237257/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 25, 21, 61, 20],⟨areaIndex (1,2,7),true,(26033/200000)⟩⟩, .regular ⟨.polynomial 28,[80, 62, 78, 5, 50],⟨areaIndex (3,4,7),true,(104137/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[64, 72, 27, 78, 63, 73, 11],⟨areaIndex (0,2,8),true,(47983/250000)⟩⟩, .regular ⟨.polynomial 29,[73, 63, 53, 9, 5, 64, 15],⟨areaIndex (0,7,9),true,(145041/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(145041/1000000)⟩, ⟨areaIndex (0,2,8),true,(47983/250000)⟩, ⟨areaIndex (3,4,7),true,(104137/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(26033/200000)⟩, ⟨areaIndex (0,2,7),true,(237257/1000000)⟩, ⟨areaIndex (0,2,9),true,(4279/40000)⟩,
   ⟨areaIndex (0,8,9),true,(156973/1000000)⟩, ⟨areaIndex (2,4,5),true,(298621/1000000)⟩, ⟨areaIndex (2,3,4),true,(18099/62500)⟩,
   ⟨areaIndex (1,2,3),true,(316059/1000000)⟩, ⟨areaIndex (0,2,3),true,(352647/500000)⟩, ⟨areaIndex (1,2,7),true,(130059/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 13,[10, 54, 64, 74, 5, 57, 52],⟨areaIndex (2,7,8),true,(106957/1000000)⟩⟩, .regular ⟨.polynomial 30,[4, 69, 66],⟨areaIndex (1,2,3),true,(63233/200000)⟩⟩,
   .regular ⟨.polynomial 15,[67, 64, 4],⟨areaIndex (2,3,4),true,(290137/1000000)⟩⟩, .regular ⟨.polynomial 17,[68, 2, 60],⟨areaIndex (2,3,8),true,(292957/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 3, 59],⟨areaIndex (2,5,7),true,(292957/1000000)⟩⟩, .support 20 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [81, 27] ⟨areaIndex (0,2,5),true,(138997/1000000)⟩,
   .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [82, 20] ⟨areaIndex (0,3,5),true,(144037/1000000)⟩, .regular ⟨.polynomial 22,[5],⟨areaIndex (1,2,5),true,(63233/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[61, 73, 89, 12, 91, 5],⟨areaIndex (3,4,7),true,(13039/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[62, 74, 90, 13, 2, 75],⟨areaIndex (3,5,7),true,(58707/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[63, 6, 90, 11, 88, 17, 68],⟨areaIndex (4,5,8),true,(114691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[25, 68, 85, 91, 90, 11],⟨areaIndex (0,8,9),true,(157681/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(157681/1000000)⟩, ⟨areaIndex (4,5,8),true,(114691/1000000)⟩, ⟨areaIndex (3,5,7),true,(58707/250000)⟩,
   ⟨areaIndex (3,4,7),true,(13039/125000)⟩, ⟨areaIndex (1,2,5),true,(63233/200000)⟩, ⟨areaIndex (0,3,5),true,(144037/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(138997/1000000)⟩, ⟨areaIndex (2,5,7),true,(292957/1000000)⟩, ⟨areaIndex (2,3,8),true,(292957/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(290137/1000000)⟩, ⟨areaIndex (1,2,3),true,(63233/200000)⟩, ⟨areaIndex (2,7,8),true,(106957/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[26, 69, 86, 92, 99, 10, 15],⟨areaIndex (1,2,8),true,(141923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[65, 41, 1, 93, 66, 77],⟨areaIndex (2,3,8),false,(294919/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[66, 42, 2, 94, 66],⟨areaIndex (3,8,9),false,(67057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[39, 5, 10, 80, 68, 8],⟨areaIndex (0,3,7),false,(19667/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[40, 6, 11, 81, 40],⟨areaIndex (3,5,7),false,(521043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[2, 71, 55, 74, 96, 5],⟨areaIndex (0,7,9),true,(150481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 72, 56, 75, 16, 5, 88],⟨areaIndex (1,2,7),true,(17631/125000)⟩⟩, .regular ⟨.polynomial 0,[93, 18],⟨areaIndex (0,2,3),true,(706807/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 88, 85],⟨areaIndex (1,2,3),true,(40881/125000)⟩⟩, .regular ⟨.polynomial 25,[86, 83, 12],⟨areaIndex (2,3,4),true,(36289/125000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 81, 11],⟨areaIndex (2,4,5),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 5,[103, 5, 102, 97, 7],⟨areaIndex (0,8,9),true,(159733/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(159733/1000000)⟩, ⟨areaIndex (2,4,5),true,(300691/1000000)⟩, ⟨areaIndex (2,3,4),true,(36289/125000)⟩,
   ⟨areaIndex (1,2,3),true,(40881/125000)⟩, ⟨areaIndex (0,2,3),true,(706807/1000000)⟩, ⟨areaIndex (1,2,7),true,(17631/125000)⟩,
   ⟨areaIndex (0,7,9),true,(150481/1000000)⟩, ⟨areaIndex (3,5,7),false,(521043/1000000)⟩, ⟨areaIndex (0,3,7),false,(19667/40000)⟩,
   ⟨areaIndex (3,8,9),false,(67057/125000)⟩, ⟨areaIndex (2,3,8),false,(294919/500000)⟩, ⟨areaIndex (1,2,8),true,(141923/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 6,[111, 88, 4, 94, 75],⟨areaIndex (0,2,9),true,(53589/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 20, 19, 90, 49],⟨areaIndex (0,2,7),true,(242547/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 84, 19, 4, 50],⟨areaIndex (0,3,4),true,(7411/62500)⟩⟩, .regular ⟨.polynomial 28,[0, 92, 108, 5, 80],⟨areaIndex (3,4,7),true,(20877/200000)⟩⟩,
   .regular ⟨.polynomial 32,[114, 23, 104, 20, 51],⟨areaIndex (0,2,5),true,(71437/500000)⟩⟩, .regular ⟨.polynomial 33,[30, 84, 103, 88, 76],⟨areaIndex (0,5,8),true,(47027/500000)⟩⟩,
   .regular ⟨.polynomial 12,[96, 104, 25, 110, 95, 0, 13],⟨areaIndex (0,2,8),true,(192947/1000000)⟩⟩, .regular ⟨.polynomial 29,[105, 95, 85, 11, 7, 96, 17],⟨areaIndex (0,7,9),true,(151291/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[12, 87, 97, 2, 113, 91, 78],⟨areaIndex (3,5,8),true,(7883/40000)⟩⟩, .regular ⟨.polynomial 13,[13, 87, 97, 107, 8, 90, 85],⟨areaIndex (2,7,8),true,(2679/25000)⟩⟩,
   .regular ⟨.polynomial 35,[4, 108, 89],⟨areaIndex (0,5,7),true,(140027/500000)⟩⟩, .regular ⟨.polynomial 15,[100, 97, 7],⟨areaIndex (2,3,4),true,(58077/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(58077/200000)⟩, ⟨areaIndex (0,5,7),true,(140027/500000)⟩, ⟨areaIndex (2,7,8),true,(2679/25000)⟩,
   ⟨areaIndex (3,5,8),true,(7883/40000)⟩, ⟨areaIndex (0,7,9),true,(151291/1000000)⟩, ⟨areaIndex (0,2,8),true,(192947/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47027/500000)⟩, ⟨areaIndex (0,2,5),true,(71437/500000)⟩, ⟨areaIndex (3,4,7),true,(20877/200000)⟩,
   ⟨areaIndex (0,3,4),true,(7411/62500)⟩, ⟨areaIndex (0,2,7),true,(242547/1000000)⟩, ⟨areaIndex (0,2,9),true,(53589/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[101, 2, 93],⟨areaIndex (2,3,8),true,(7329/25000)⟩⟩, .regular ⟨.polynomial 18,[96, 3, 92],⟨areaIndex (2,5,7),true,(7329/25000)⟩⟩,
   .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 22] ⟨areaIndex (0,3,5),true,(72727/500000)⟩, .regular ⟨.polynomial 22,[18],⟨areaIndex (1,2,5),true,(40881/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[93, 105, 121, 14, 11, 64],⟨areaIndex (2,5,7),false,(127301/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[94, 106, 122, 15, 14, 5],⟨areaIndex (3,4,7),true,(13051/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[95, 107, 123, 16, 3, 108],⟨areaIndex (3,5,7),true,(117489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[96, 6, 123, 12, 121, 20, 101],⟨areaIndex (4,5,8),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[28, 101, 118, 124, 123, 12],⟨areaIndex (0,8,9),true,(79943/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[29, 102, 119, 125, 132, 24, 26],⟨areaIndex (1,2,8),true,(73179/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[98, 74, 1, 126, 99, 110],⟨areaIndex (2,3,8),false,(73421/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[99, 75, 2, 127, 99],⟨areaIndex (3,8,9),false,(534251/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(534251/1000000)⟩, ⟨areaIndex (2,3,8),false,(73421/125000)⟩, ⟨areaIndex (1,2,8),true,(73179/500000)⟩,
   ⟨areaIndex (0,8,9),true,(79943/500000)⟩, ⟨areaIndex (4,5,8),true,(114909/1000000)⟩, ⟨areaIndex (3,5,7),true,(117489/500000)⟩,
   ⟨areaIndex (3,4,7),true,(13051/125000)⟩, ⟨areaIndex (2,5,7),false,(127301/250000)⟩, ⟨areaIndex (1,2,5),true,(40881/125000)⟩,
   ⟨areaIndex (0,3,5),true,(72727/500000)⟩, ⟨areaIndex (2,5,7),true,(7329/25000)⟩, ⟨areaIndex (2,3,8),true,(7329/25000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[72, 5, 10, 113, 101, 9],⟨areaIndex (0,3,7),false,(122833/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[73, 6, 11, 114, 73],⟨areaIndex (3,5,7),false,(13021/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[74, 17, 109, 13, 10, 119],⟨areaIndex (1,5,8),true,(28549/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,0,9, false⟩,[3, 105, 89, 108, 130, 6],⟨areaIndex (0,7,9),true,(75763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 106, 90, 109, 31, 6, 122],⟨areaIndex (1,2,7),true,(143993/1000000)⟩⟩, .regular ⟨.polynomial 0,[127, 19],⟨areaIndex (0,2,3),true,(70701/100000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 122, 119],⟨areaIndex (1,2,3),true,(329993/1000000)⟩⟩, .regular ⟨.polynomial 36,[4, 122, 110],⟨areaIndex (1,5,7),true,(75049/250000)⟩⟩,
   .regular ⟨.polynomial 25,[121, 118, 14],⟨areaIndex (2,3,4),true,(36301/125000)⟩⟩, .regular ⟨.polynomial 26,[118, 116, 13],⟨areaIndex (2,4,5),true,(300909/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[138, 6, 137, 132, 9],⟨areaIndex (0,8,9),true,(80021/500000)⟩⟩, .regular ⟨.polynomial 6,[146, 123, 5, 129, 110],⟨areaIndex (0,2,9),true,(21441/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(21441/200000)⟩, ⟨areaIndex (0,8,9),true,(80021/500000)⟩, ⟨areaIndex (2,4,5),true,(300909/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(36301/125000)⟩, ⟨areaIndex (1,5,7),true,(75049/250000)⟩, ⟨areaIndex (1,2,3),true,(329993/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(70701/100000)⟩, ⟨areaIndex (1,2,7),true,(143993/1000000)⟩, ⟨areaIndex (0,7,9),true,(75763/500000)⟩,
   ⟨areaIndex (1,5,8),true,(28549/250000)⟩, ⟨areaIndex (3,5,7),false,(13021/25000)⟩, ⟨areaIndex (0,3,7),false,(122833/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 7,[6, 22, 31, 125, 84],⟨areaIndex (0,2,7),true,(243169/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 119, 22, 4, 85],⟨areaIndex (0,3,4),true,(59533/500000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 127, 143, 5, 115],⟨areaIndex (3,4,7),true,(104467/1000000)⟩⟩, .regular ⟨.polynomial 32,[149, 25, 28, 23, 86],⟨areaIndex (0,2,5),true,(147081/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 119, 8, 123, 23],⟨areaIndex (1,5,8),true,(57279/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 120, 139, 124, 112],⟨areaIndex (0,5,8),true,(9439/100000)⟩⟩,
   .regular ⟨.polynomial 12,[132, 140, 28, 146, 131, 0, 16],⟨areaIndex (0,2,8),true,(193119/1000000)⟩⟩, .regular ⟨.polynomial 29,[141, 131, 121, 13, 8, 132, 20],⟨areaIndex (0,7,9),true,(19001/125000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 122, 132, 142, 8, 125, 120],⟨areaIndex (2,7,8),true,(107187/1000000)⟩⟩, .regular ⟨.polynomial 35,[3, 143, 124],⟨areaIndex (0,5,7),true,(28039/100000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 137, 125],⟨areaIndex (1,5,7),true,(150279/500000)⟩⟩, .regular ⟨.polynomial 15,[136, 133, 8],⟨areaIndex (2,3,4),true,(290467/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(290467/1000000)⟩, ⟨areaIndex (1,5,7),true,(150279/500000)⟩, ⟨areaIndex (0,5,7),true,(28039/100000)⟩,
   ⟨areaIndex (2,7,8),true,(107187/1000000)⟩, ⟨areaIndex (0,7,9),true,(19001/125000)⟩, ⟨areaIndex (0,2,8),true,(193119/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(9439/100000)⟩, ⟨areaIndex (1,5,8),true,(57279/500000)⟩, ⟨areaIndex (0,2,5),true,(147081/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(104467/1000000)⟩, ⟨areaIndex (0,3,4),true,(59533/500000)⟩, ⟨areaIndex (0,2,7),true,(243169/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[137, 3, 129],⟨areaIndex (2,3,8),true,(293187/1000000)⟩⟩, .regular ⟨.polynomial 18,[132, 4, 128],⟨areaIndex (2,5,7),true,(293187/1000000)⟩⟩,
   .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 25] ⟨areaIndex (0,3,5),true,(72861/500000)⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (1,2,5),true,(329993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[129, 141, 157, 15, 12, 100],⟨areaIndex (2,5,7),false,(508761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[130, 142, 158, 16, 15, 5],⟨areaIndex (3,4,7),true,(52243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[131, 143, 159, 17, 3, 144],⟨areaIndex (3,5,7),true,(117503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[132, 6, 159, 12, 157, 21, 137],⟨areaIndex (4,5,8),true,(28733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[31, 137, 154, 160, 159, 12],⟨areaIndex (0,8,9),true,(160133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[32, 138, 155, 161, 168, 26, 28],⟨areaIndex (1,2,8),true,(14751/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[134, 110, 1, 162, 135, 146],⟨areaIndex (2,3,8),false,(146773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[135, 111, 2, 163, 135],⟨areaIndex (3,8,9),false,(133501/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(133501/250000)⟩, ⟨areaIndex (2,3,8),false,(146773/250000)⟩, ⟨areaIndex (1,2,8),true,(14751/100000)⟩,
   ⟨areaIndex (0,8,9),true,(160133/1000000)⟩, ⟨areaIndex (4,5,8),true,(28733/250000)⟩, ⟨areaIndex (3,5,7),true,(117503/500000)⟩,
   ⟨areaIndex (3,4,7),true,(52243/500000)⟩, ⟨areaIndex (2,5,7),false,(508761/1000000)⟩, ⟨areaIndex (1,2,5),true,(329993/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(72861/500000)⟩, ⟨areaIndex (2,5,7),true,(293187/1000000)⟩, ⟨areaIndex (2,3,8),true,(293187/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[108, 5, 10, 149, 137, 9],⟨areaIndex (0,3,7),false,(245639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[109, 6, 11, 150, 109],⟨areaIndex (3,5,7),false,(520813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 141, 17, 145, 10, 15],⟨areaIndex (1,5,8),true,(57631/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 141, 125, 144, 32, 5, 157],⟨areaIndex (1,2,7),true,(144751/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[162, 19],⟨areaIndex (0,2,3),true,(707037/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 157, 154],⟨areaIndex (1,2,3),true,(330751/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 157, 145],⟨areaIndex (1,5,7),true,(150631/500000)⟩⟩, .regular ⟨.polynomial 25,[156, 153, 13],⟨areaIndex (2,3,4),true,(145243/500000)⟩⟩,
   .regular ⟨.polynomial 26,[153, 151, 12],⟨areaIndex (2,4,5),true,(75233/250000)⟩⟩, .regular ⟨.polynomial 5,[173, 25, 172, 167, 8],⟨areaIndex (0,8,9),true,(160151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[181, 158, 5, 164, 145],⟨areaIndex (0,2,9),true,(107209/1000000)⟩⟩, .regular ⟨.polynomial 7,[6, 21, 31, 160, 119],⟨areaIndex (0,2,7),true,(24363/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24363/100000)⟩, ⟨areaIndex (0,2,9),true,(107209/1000000)⟩, ⟨areaIndex (0,8,9),true,(160151/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(75233/250000)⟩, ⟨areaIndex (2,3,4),true,(145243/500000)⟩, ⟨areaIndex (1,5,7),true,(150631/500000)⟩,
   ⟨areaIndex (1,2,3),true,(330751/1000000)⟩, ⟨areaIndex (0,2,3),true,(707037/1000000)⟩, ⟨areaIndex (1,2,7),true,(144751/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(57631/500000)⟩, ⟨areaIndex (3,5,7),false,(520813/1000000)⟩, ⟨areaIndex (0,3,7),false,(245639/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[7, 154, 21, 4, 120],⟨areaIndex (0,3,4),true,(119167/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 162, 178, 5, 150],⟨areaIndex (3,4,7),true,(52251/500000)⟩⟩,
   .regular ⟨.polynomial 32,[184, 24, 28, 22, 121],⟨areaIndex (0,2,5),true,(74121/500000)⟩⟩, .regular ⟨.polynomial 37,[23, 154, 8, 158, 22],⟨areaIndex (1,5,8),true,(115391/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[33, 155, 174, 159, 147],⟨areaIndex (0,5,8),true,(47223/500000)⟩⟩, .regular ⟨.polynomial 12,[167, 175, 27, 181, 166, 0, 15],⟨areaIndex (0,2,8),true,(193143/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[176, 166, 156, 13, 8, 167, 19],⟨areaIndex (0,7,9),true,(152101/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 157, 167, 177, 8, 160, 155],⟨areaIndex (2,7,8),true,(10719/100000)⟩⟩,
   .regular ⟨.polynomial 35,[3, 178, 159],⟨areaIndex (0,5,7),true,(140223/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 172, 160],⟨areaIndex (1,5,7),true,(301391/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[171, 168, 8],⟨areaIndex (2,3,4),true,(145251/500000)⟩⟩, .regular ⟨.polynomial 17,[172, 3, 164],⟨areaIndex (2,3,8),true,(29319/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(29319/100000)⟩, ⟨areaIndex (2,3,4),true,(145251/500000)⟩, ⟨areaIndex (1,5,7),true,(301391/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(140223/500000)⟩, ⟨areaIndex (2,7,8),true,(10719/100000)⟩, ⟨areaIndex (0,7,9),true,(152101/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(193143/1000000)⟩, ⟨areaIndex (0,5,8),true,(47223/500000)⟩, ⟨areaIndex (1,5,8),true,(115391/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(74121/500000)⟩, ⟨areaIndex (3,4,7),true,(52251/500000)⟩, ⟨areaIndex (0,3,4),true,(119167/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[167, 4, 163],⟨areaIndex (2,5,7),true,(29319/100000)⟩⟩, .support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 24] ⟨areaIndex (0,3,5),true,(72883/500000)⟩,
   .regular ⟨.polynomial 22,[20],⟨areaIndex (1,2,5),true,(330751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[164, 176, 192, 15, 12, 135],⟨areaIndex (2,5,7),false,(254319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[165, 177, 193, 16, 15, 5],⟨areaIndex (3,4,7),true,(104507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[166, 178, 194, 17, 3, 179],⟨areaIndex (3,5,7),true,(23501/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[167, 6, 194, 12, 192, 21, 172],⟨areaIndex (4,5,8),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[30, 172, 189, 195, 194, 12],⟨areaIndex (0,8,9),true,(20021/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[31, 173, 190, 196, 203, 26, 28],⟨areaIndex (1,2,8),true,(147803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[169, 145, 1, 197, 170, 181],⟨areaIndex (2,3,8),false,(587053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[170, 146, 2, 198, 170],⟨areaIndex (3,8,9),false,(533969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[143, 5, 10, 184, 172, 9],⟨areaIndex (0,3,7),false,(491271/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(491271/1000000)⟩, ⟨areaIndex (3,8,9),false,(533969/1000000)⟩, ⟨areaIndex (2,3,8),false,(587053/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(147803/1000000)⟩, ⟨areaIndex (0,8,9),true,(20021/125000)⟩, ⟨areaIndex (4,5,8),true,(22987/200000)⟩,
   ⟨areaIndex (3,5,7),true,(23501/100000)⟩, ⟨areaIndex (3,4,7),true,(104507/1000000)⟩, ⟨areaIndex (2,5,7),false,(254319/500000)⟩,
   ⟨areaIndex (1,2,5),true,(330751/1000000)⟩, ⟨areaIndex (0,3,5),true,(72883/500000)⟩, ⟨areaIndex (2,5,7),true,(29319/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[144, 6, 11, 185, 144],⟨areaIndex (3,5,7),false,(52081/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[9, 176, 17, 180, 10, 15],⟨areaIndex (1,5,8),true,(115581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[3, 176, 160, 179, 32, 5, 192],⟨areaIndex (1,2,7),true,(144943/1000000)⟩⟩, .regular ⟨.polynomial 0,[197, 19],⟨areaIndex (0,2,3),true,(4419/6250)⟩⟩,
   .regular ⟨.polynomial 24,[1, 192, 189],⟨areaIndex (1,2,3),true,(330943/1000000)⟩⟩, .regular ⟨.polynomial 36,[3, 192, 180],⟨areaIndex (1,5,7),true,(301581/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[191, 188, 13],⟨areaIndex (2,3,4),true,(290507/1000000)⟩⟩, .regular ⟨.polynomial 26,[188, 186, 12],⟨areaIndex (2,4,5),true,(60187/200000)⟩⟩,
   .regular ⟨.polynomial 5,[208, 25, 207, 202, 8],⟨areaIndex (0,8,9),true,(160171/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 20, 30, 194, 153],⟨areaIndex (0,2,7),true,(30469/125000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 188, 20, 3, 154],⟨areaIndex (0,3,4),true,(7449/62500)⟩⟩, .regular ⟨.polynomial 28,[0, 196, 212, 4, 184],⟨areaIndex (3,4,7),true,(104511/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(104511/1000000)⟩, ⟨areaIndex (0,3,4),true,(7449/62500)⟩, ⟨areaIndex (0,2,7),true,(30469/125000)⟩,
   ⟨areaIndex (0,8,9),true,(160171/1000000)⟩, ⟨areaIndex (2,4,5),true,(60187/200000)⟩, ⟨areaIndex (2,3,4),true,(290507/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(301581/1000000)⟩, ⟨areaIndex (1,2,3),true,(330943/1000000)⟩, ⟨areaIndex (0,2,3),true,(4419/6250)⟩,
   ⟨areaIndex (1,2,7),true,(144943/1000000)⟩, ⟨areaIndex (1,5,8),true,(115581/1000000)⟩, ⟨areaIndex (3,5,7),false,(52081/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[218, 23, 27, 21, 155],⟨areaIndex (0,2,5),true,(9283/62500)⟩⟩, .regular ⟨.polynomial 37,[22, 188, 7, 192, 21],⟨areaIndex (1,5,8),true,(3613/31250)⟩⟩,
   .regular ⟨.polynomial 33,[32, 189, 208, 193, 181],⟨areaIndex (0,5,8),true,(47227/500000)⟩⟩, .regular ⟨.polynomial 12,[201, 209, 26, 215, 200, 0, 14],⟨areaIndex (0,2,8),true,(193147/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[210, 200, 190, 12, 7, 201, 18],⟨areaIndex (0,7,9),true,(30423/200000)⟩⟩, .regular ⟨.polynomial 34,[13, 192, 202, 2, 218, 196, 183],⟨areaIndex (3,5,8),true,(197191/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 192, 202, 212, 43, 195, 190],⟨areaIndex (2,7,8),true,(107191/1000000)⟩⟩, .regular ⟨.polynomial 35,[4, 213, 194],⟨areaIndex (0,5,7),true,(140227/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 207, 195],⟨areaIndex (1,5,7),true,(18851/62500)⟩⟩, .regular ⟨.polynomial 15,[206, 203, 9],⟨areaIndex (2,3,4),true,(290511/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[207, 3, 199],⟨areaIndex (2,3,8),true,(293191/1000000)⟩⟩, .regular ⟨.polynomial 18,[202, 4, 198],⟨areaIndex (2,5,7),true,(293191/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(293191/1000000)⟩, ⟨areaIndex (2,3,8),true,(293191/1000000)⟩, ⟨areaIndex (2,3,4),true,(290511/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(18851/62500)⟩, ⟨areaIndex (0,5,7),true,(140227/500000)⟩, ⟨areaIndex (2,7,8),true,(107191/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(197191/1000000)⟩, ⟨areaIndex (0,7,9),true,(30423/200000)⟩, ⟨areaIndex (0,2,8),true,(193147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(47227/500000)⟩, ⟨areaIndex (1,5,8),true,(3613/31250)⟩, ⟨areaIndex (0,2,5),true,(9283/62500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.support 21 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [4, 24] ⟨areaIndex (0,3,5),true,(36443/250000)⟩, .regular ⟨.polynomial 22,[20],⟨areaIndex (1,2,5),true,(330943/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[18],⟨areaIndex (2,3,4),false,(139813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[200, 212, 228, 17, 14, 171],⟨areaIndex (2,5,7),false,(7947/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[201, 213, 229, 18, 17, 6],⟨areaIndex (3,4,7),true,(1633/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[202, 214, 230, 19, 4, 215],⟨areaIndex (3,5,7),true,(235011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[30, 207, 224, 230, 229, 13],⟨areaIndex (0,8,9),true,(160173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[31, 208, 225, 231, 238, 26, 28],⟨areaIndex (1,2,8),true,(36969/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[204, 180, 1, 232, 205, 216],⟨areaIndex (2,3,8),false,(587047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[205, 181, 2, 233, 205],⟨areaIndex (3,8,9),false,(133491/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[178, 4, 10, 219, 30, 21],⟨areaIndex (0,2,7),true,(121891/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[179, 5, 11, 220, 208, 10],⟨areaIndex (0,3,7),false,(491269/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(491269/1000000)⟩, ⟨areaIndex (0,2,7),true,(121891/500000)⟩, ⟨areaIndex (3,8,9),false,(133491/250000)⟩,
   ⟨areaIndex (2,3,8),false,(587047/1000000)⟩, ⟨areaIndex (1,2,8),true,(36969/250000)⟩, ⟨areaIndex (0,8,9),true,(160173/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(235011/1000000)⟩, ⟨areaIndex (3,4,7),true,(1633/15625)⟩, ⟨areaIndex (2,5,7),false,(7947/15625)⟩,
   ⟨areaIndex (2,3,4),false,(139813/200000)⟩, ⟨areaIndex (1,2,5),true,(330943/1000000)⟩, ⟨areaIndex (0,3,5),true,(36443/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[180, 6, 12, 221, 180],⟨areaIndex (3,5,7),false,(520809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[181, 19, 216, 14, 181],⟨areaIndex (3,5,8),false,(520809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[10, 213, 19, 217, 12, 17],⟨areaIndex (1,5,8),true,(7229/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[5, 213, 197, 216, 34, 7, 229],⟨areaIndex (1,2,7),true,(144991/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[234, 21],⟨areaIndex (0,2,3),true,(707041/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 229, 226],⟨areaIndex (1,2,3),true,(330991/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 229, 217],⟨areaIndex (1,5,7),true,(9427/31250)⟩⟩, .regular ⟨.polynomial 25,[228, 225, 14],⟨areaIndex (2,3,4),true,(18157/62500)⟩⟩,
   .regular ⟨.polynomial 5,[244, 27, 243, 238, 8],⟨areaIndex (0,8,9),true,(80087/500000)⟩⟩, .regular ⟨.polynomial 31,[4, 223, 20, 1, 189],⟨areaIndex (0,3,4),true,(119187/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 231, 247, 2, 219],⟨areaIndex (3,4,7),true,(104513/1000000)⟩⟩, .regular ⟨.polynomial 32,[253, 23, 27, 21, 190],⟨areaIndex (0,2,5),true,(74299/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74299/500000)⟩, ⟨areaIndex (3,4,7),true,(104513/1000000)⟩, ⟨areaIndex (0,3,4),true,(119187/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(80087/500000)⟩, ⟨areaIndex (2,3,4),true,(18157/62500)⟩, ⟨areaIndex (1,5,7),true,(9427/31250)⟩,
   ⟨areaIndex (1,2,3),true,(330991/1000000)⟩, ⟨areaIndex (0,2,3),true,(707041/1000000)⟩, ⟨areaIndex (1,2,7),true,(144991/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(7229/62500)⟩, ⟨areaIndex (3,5,8),false,(520809/1000000)⟩, ⟨areaIndex (3,5,7),false,(520809/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 37,[22, 223, 5, 227, 20],⟨areaIndex (1,5,8),true,(115673/1000000)⟩⟩, .regular ⟨.polynomial 33,[33, 224, 243, 228, 216],⟨areaIndex (0,5,8),true,(11807/125000)⟩⟩,
   .regular ⟨.polynomial 29,[244, 234, 224, 9, 5, 235, 17],⟨areaIndex (0,7,9),true,(152117/1000000)⟩⟩, .regular ⟨.polynomial 40,[251, 223, 6],⟨areaIndex (3,8,9),false,(533963/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 246, 227],⟨areaIndex (0,5,7),true,(35057/125000)⟩⟩, .regular ⟨.polynomial 38,[4, 240, 228],⟨areaIndex (1,5,7),true,(301673/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[239, 236, 7],⟨areaIndex (2,3,4),true,(290513/1000000)⟩⟩, .regular ⟨.polynomial 22,[13],⟨areaIndex (1,2,5),true,(330991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[229, 241, 257, 21, 8, 200],⟨areaIndex (2,5,7),false,(508601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[21, 234, 251, 257, 264, 15, 17],⟨areaIndex (1,2,8),true,(29579/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[202, 28, 34, 243, 17, 10],⟨areaIndex (0,2,7),true,(24379/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 234, 40, 238, 3, 5],⟨areaIndex (1,5,8),true,(23137/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(23137/200000)⟩, ⟨areaIndex (0,2,7),true,(24379/100000)⟩, ⟨areaIndex (1,2,8),true,(29579/200000)⟩,
   ⟨areaIndex (2,5,7),false,(508601/1000000)⟩, ⟨areaIndex (1,2,5),true,(330991/1000000)⟩, ⟨areaIndex (2,3,4),true,(290513/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(301673/1000000)⟩, ⟨areaIndex (0,5,7),true,(35057/125000)⟩, ⟨areaIndex (3,8,9),false,(533963/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(152117/1000000)⟩, ⟨areaIndex (0,5,8),true,(11807/125000)⟩, ⟨areaIndex (1,5,8),true,(115673/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[8, 234, 218, 237, 18, 2, 250],⟨areaIndex (1,2,7),true,(145003/1000000)⟩⟩, .regular ⟨.polynomial 24,[0, 249, 246],⟨areaIndex (1,2,3),true,(331003/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2, 249, 237],⟨areaIndex (1,5,7),true,(60337/200000)⟩⟩, .regular ⟨.polynomial 32,[269, 39, 10, 7, 206],⟨areaIndex (0,2,5),true,(18577/125000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 239, 1, 243, 7],⟨areaIndex (1,5,8),true,(115687/1000000)⟩⟩, .regular ⟨.polynomial 38,[0, 252, 240],⟨areaIndex (1,5,7),true,(301687/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(331003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[240, 252, 268, 8, 3, 211],⟨areaIndex (2,5,7),false,(508599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[32, 245, 262, 268, 275, 6, 7],⟨areaIndex (1,2,8),true,(147899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[213, 39, 45, 254, 28, 5],⟨areaIndex (0,2,7),true,(15237/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 245, 51, 249, 3, 4],⟨areaIndex (1,5,8),true,(11569/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[19, 245, 229, 248, 9, 2, 261],⟨areaIndex (1,2,7),true,(29001/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(29001/200000)⟩, ⟨areaIndex (1,5,8),true,(11569/100000)⟩, ⟨areaIndex (0,2,7),true,(15237/62500)⟩,
   ⟨areaIndex (1,2,8),true,(147899/1000000)⟩, ⟨areaIndex (2,5,7),false,(508599/1000000)⟩, ⟨areaIndex (1,2,5),true,(331003/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(301687/1000000)⟩, ⟨areaIndex (1,5,8),true,(115687/1000000)⟩, ⟨areaIndex (0,2,5),true,(18577/125000)⟩,
   ⟨areaIndex (1,5,7),true,(60337/200000)⟩, ⟨areaIndex (1,2,3),true,(331003/1000000)⟩, ⟨areaIndex (1,2,7),true,(145003/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[0, 260, 257],⟨areaIndex (1,2,3),true,(66201/200000)⟩⟩, .regular ⟨.polynomial 36,[2, 260, 248],⟨areaIndex (1,5,7),true,(30169/100000)⟩⟩,
   .regular ⟨.polynomial 32,[280, 50, 21, 7, 217],⟨areaIndex (0,2,5),true,(7431/50000)⟩⟩, .regular ⟨.polynomial 37,[8, 250, 1, 254, 7],⟨areaIndex (1,5,8),true,(115691/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 263, 251],⟨areaIndex (1,5,7),true,(301691/1000000)⟩⟩, .regular ⟨.polynomial 22,[4],⟨areaIndex (1,2,5),true,(66201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[251, 263, 279, 8, 3, 222],⟨areaIndex (2,5,7),false,(254299/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[43, 256, 273, 279, 286, 6, 7],⟨areaIndex (1,2,8),true,(1479/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[1, 255, 61, 259, 2, 3],⟨areaIndex (1,5,8),true,(28923/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[29, 255, 239, 258, 8, 1, 271],⟨areaIndex (1,2,7),true,(72503/500000)⟩⟩,
   .regular ⟨.polynomial 36,[1, 269, 257],⟨areaIndex (1,5,7),true,(75423/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(75423/250000)⟩, ⟨areaIndex (1,2,7),true,(72503/500000)⟩, ⟨areaIndex (1,5,8),true,(28923/250000)⟩,
   ⟨areaIndex (1,2,8),true,(1479/10000)⟩, ⟨areaIndex (2,5,7),false,(254299/500000)⟩, ⟨areaIndex (1,2,5),true,(66201/200000)⟩,
   ⟨areaIndex (1,5,7),true,(301691/1000000)⟩, ⟨areaIndex (1,5,8),true,(115691/1000000)⟩, ⟨areaIndex (0,2,5),true,(7431/50000)⟩,
   ⟨areaIndex (1,5,7),true,(30169/100000)⟩, ⟨areaIndex (1,2,3),true,(66201/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(707041/1000000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,5,7),true,(35057/125000)⟩, ⟨areaIndex (0,5,8),true,(11807/125000)⟩,
   ⟨areaIndex (0,7,9),true,(152117/1000000)⟩, ⟨areaIndex (0,8,9),true,(80087/500000)⟩, ⟨areaIndex (1,2,7),true,(72503/500000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(75423/250000)⟩,
   ⟨areaIndex (2,3,4),true,(290513/1000000)⟩, ⟨areaIndex (2,3,4),false,(139813/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(293191/1000000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(235011/1000000)⟩, ⟨areaIndex (3,5,7),false,(520809/1000000)⟩, ⟨areaIndex (3,5,8),true,(197191/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(520809/1000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(102643/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(288643/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state20.contains) = true := by decide +kernel
  intro e he
  exact hb21 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmmpStage0
