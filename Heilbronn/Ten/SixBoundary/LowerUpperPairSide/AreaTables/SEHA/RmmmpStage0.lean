module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmpStage0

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(881585595239/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(118414404761/1000000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,4,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 3 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 9 0 2 4 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 5 8 0 2 3 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 8 0 2 3 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,2,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,5,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (3,7,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,3,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,2,4) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 0 8 2 3 5 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 2 5 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 8 2 3 4 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (0,5,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (0,4,5,7)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 4 0 3 5 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,5,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 0 8 2 3 4 5

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (2,3,5,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,5) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (0,2,5,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,3,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (0,4,7) 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 7 2 3 4 5

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 0 8 3 4 5 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 8 0 2 4 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,2,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,2,5,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,4,5,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 8],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[6, 33, 18],⟨areaIndex (0,2,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 37, 29],⟨areaIndex (3,8,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 20, 19],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[42, 31, 39, 35, 8],⟨areaIndex (0,4,8),true,(47993/500000)⟩⟩, .regular ⟨.polynomial 5,[48, 24, 46, 31, 8],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 6,[46, 22, 45, 23, 6],⟨areaIndex (0,2,7),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 7,[28, 23, 27, 24, 7],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 0, 44, 28, 14],⟨areaIndex (3,5,7),true,(23131/100000)⟩⟩, .regular ⟨.polynomial 9,[45, 28, 43, 1, 15],⟨areaIndex (3,7,9),true,(116569/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[43, 1, 40, 24, 6],⟨areaIndex (0,3,5),true,(93133/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 27, 33, 28, 7],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(101837/1000000)⟩, ⟨areaIndex (0,3,5),true,(93133/1000000)⟩, ⟨areaIndex (3,7,9),true,(116569/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(23131/100000)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩, ⟨areaIndex (0,2,7),true,(114723/500000)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,4,8),true,(47993/500000)⟩, ⟨areaIndex (4,5,7),false,(509577/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(601137/1000000)⟩, ⟨areaIndex (0,2,7),false,(509577/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 19, 40, 21, 11],⟨areaIndex (0,8,9),true,(24757/200000)⟩⟩, .regular ⟨.polynomial 13,[47, 20, 0, 3, 10],⟨areaIndex (0,7,9),true,(13137/100000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 7, 27, 57, 38, 54, 20],⟨areaIndex (1,4,7),true,(15113/125000)⟩⟩, .regular ⟨.polynomial 15,[33, 51, 31, 53, 32, 4, 21],⟨areaIndex (4,5,7),true,(266933/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 50, 48, 35, 9, 28, 21],⟨areaIndex (3,7,9),true,(126849/1000000)⟩⟩, .regular ⟨.polynomial 17,[58, 25, 9, 46, 53, 32, 15],⟨areaIndex (3,5,8),true,(98889/500000)⟩⟩,
   .regular ⟨.polynomial 18,[59, 25, 37, 46, 12, 29, 22],⟨areaIndex (2,7,8),true,(26361/250000)⟩⟩, .regular ⟨.polynomial 19,[24, 12, 36],⟨areaIndex (0,4,7),false,(559131/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 6, 3],⟨areaIndex (0,3,7),false,(264459/500000)⟩⟩, .regular ⟨.polynomial 21,[16, 49, 31],⟨areaIndex (0,4,7),true,(140993/500000)⟩⟩,
   .regular ⟨.polynomial 22,[10, 46, 14],⟨areaIndex (1,2,3),true,(305527/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 8, 40],⟨areaIndex (1,2,4),true,(315741/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(315741/1000000)⟩, ⟨areaIndex (1,2,3),true,(305527/1000000)⟩, ⟨areaIndex (0,4,7),true,(140993/500000)⟩,
   ⟨areaIndex (0,3,7),false,(264459/500000)⟩, ⟨areaIndex (0,4,7),false,(559131/1000000)⟩, ⟨areaIndex (2,7,8),true,(26361/250000)⟩,
   ⟨areaIndex (3,5,8),true,(98889/500000)⟩, ⟨areaIndex (3,7,9),true,(126849/1000000)⟩, ⟨areaIndex (4,5,7),true,(266933/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(15113/125000)⟩, ⟨areaIndex (0,7,9),true,(13137/100000)⟩, ⟨areaIndex (0,8,9),true,(24757/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[24, 41, 8],⟨areaIndex (2,5,7),false,(130411/250000)⟩⟩, .regular ⟨.polynomial 25,[40, 6, 33],⟨areaIndex (2,5,7),true,(72861/250000)⟩⟩,
   .regular ⟨.polynomial 26,[37, 9, 33],⟨areaIndex (3,8,9),true,(312849/1000000)⟩⟩, .support 27 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [57, 2] ⟨areaIndex (0,2,5),true,(136733/1000000)⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [58, 7] ⟨areaIndex (0,3,5),true,(134749/1000000)⟩, .regular ⟨.polynomial 29,[6],⟨areaIndex (1,2,5),true,(305527/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[44],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[37, 23, 67, 24, 64, 49, 45],⟨areaIndex (4,5,7),true,(283201/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,3, false⟩,[37, 49, 10, 25, 38, 70],⟨areaIndex (0,3,7),false,(264159/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[38, 50, 11, 26, 67, 52, 45],⟨areaIndex (3,7,9),true,(156401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,9, false⟩,[1, 45, 62, 69, 68, 20],⟨areaIndex (0,8,9),true,(14529/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[39, 1, 21, 71, 39],⟨areaIndex (0,7,9),false,(43967/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(43967/125000)⟩, ⟨areaIndex (0,8,9),true,(14529/100000)⟩, ⟨areaIndex (3,7,9),true,(156401/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(264159/500000)⟩, ⟨areaIndex (4,5,7),true,(283201/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(305527/1000000)⟩, ⟨areaIndex (0,3,5),true,(134749/1000000)⟩, ⟨areaIndex (0,2,5),true,(136733/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(312849/1000000)⟩, ⟨areaIndex (2,5,7),true,(72861/250000)⟩, ⟨areaIndex (2,5,7),false,(130411/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 2, 22, 72, 79, 13, 62],⟨areaIndex (1,2,7),true,(128469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[41, 10, 2, 72, 75, 68],⟨areaIndex (0,4,8),true,(25963/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[42, 11, 3, 73, 42],⟨areaIndex (3,8,9),false,(548847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[19, 49, 67, 1, 82, 15, 2],⟨areaIndex (1,2,8),true,(34159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[40, 8, 14, 57, 46, 78, 11],⟨areaIndex (0,3,7),false,(6934/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[41, 9, 15, 58, 62, 61],⟨areaIndex (2,3,7),true,(112361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[42, 10, 16, 59, 11, 56],⟨areaIndex (3,5,7),false,(19229/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[4, 50, 9, 54, 20, 3, 69],⟨areaIndex (1,2,7),true,(70723/500000)⟩⟩,
   .regular ⟨.polynomial 31,[72, 25],⟨areaIndex (0,2,3),true,(352647/500000)⟩⟩, .regular ⟨.polynomial 32,[73, 26],⟨areaIndex (0,2,4),true,(352647/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 81, 74],⟨areaIndex (3,7,8),false,(16111/62500)⟩⟩, .regular ⟨.polynomial 34,[3, 32, 64],⟨areaIndex (1,2,4),true,(7107/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(7107/20000)⟩, ⟨areaIndex (3,7,8),false,(16111/62500)⟩, ⟨areaIndex (0,2,4),true,(352647/500000)⟩,
   ⟨areaIndex (0,2,3),true,(352647/500000)⟩, ⟨areaIndex (1,2,7),true,(70723/500000)⟩, ⟨areaIndex (3,5,7),false,(19229/40000)⟩,
   ⟨areaIndex (2,3,7),true,(112361/1000000)⟩, ⟨areaIndex (0,3,7),false,(6934/15625)⟩, ⟨areaIndex (1,2,8),true,(34159/250000)⟩,
   ⟨areaIndex (3,8,9),false,(548847/1000000)⟩, ⟨areaIndex (0,4,8),true,(25963/250000)⟩, ⟨areaIndex (1,2,7),true,(128469/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[91, 67, 3, 74, 51],⟨areaIndex (0,2,9),true,(4279/40000)⟩⟩, .regular ⟨.polynomial 6,[3, 23, 21, 66, 49],⟨areaIndex (0,2,7),true,(24759/100000)⟩⟩,
   .regular ⟨.polynomial 35,[2, 24, 20, 67, 50],⟨areaIndex (1,2,7),true,(149707/1000000)⟩⟩, .regular ⟨.polynomial 36,[87, 58, 79, 17, 15],⟨areaIndex (3,7,8),true,(115121/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[87, 60, 80, 34, 5],⟨areaIndex (0,5,8),true,(52453/500000)⟩⟩, .regular ⟨.polynomial 38,[73, 81, 27, 88, 11, 0, 10],⟨areaIndex (0,2,8),true,(215161/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[79, 28, 67, 24, 78, 72, 23],⟨areaIndex (1,4,7),true,(149257/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 62, 74, 83, 6, 3, 59],⟨areaIndex (2,7,8),true,(109963/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 64, 70, 0, 74, 4, 25],⟨areaIndex (4,7,8),true,(111503/1000000)⟩⟩, .regular ⟨.polynomial 41,[92, 85, 5],⟨areaIndex (0,3,7),true,(301121/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 62, 24],⟨areaIndex (0,7,9),false,(65923/200000)⟩⟩, .regular ⟨.polynomial 42,[6, 87, 67],⟨areaIndex (0,5,7),true,(145453/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(145453/500000)⟩, ⟨areaIndex (0,7,9),false,(65923/200000)⟩, ⟨areaIndex (0,3,7),true,(301121/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(111503/1000000)⟩, ⟨areaIndex (2,7,8),true,(109963/1000000)⟩, ⟨areaIndex (1,4,7),true,(149257/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(215161/1000000)⟩, ⟨areaIndex (0,5,8),true,(52453/500000)⟩, ⟨areaIndex (3,7,8),true,(115121/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(149707/1000000)⟩, ⟨areaIndex (0,2,7),true,(24759/100000)⟩, ⟨areaIndex (0,2,9),true,(4279/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 22,[9, 84, 18],⟨areaIndex (1,2,3),true,(88767/250000)⟩⟩, .regular ⟨.polynomial 23,[10, 6, 78],⟨areaIndex (1,2,4),true,(97991/250000)⟩⟩,
   .regular ⟨.polynomial 25,[77, 6, 70],⟨areaIndex (2,5,7),true,(295963/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 22] ⟨areaIndex (0,3,5),true,(164711/1000000)⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(88767/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[71, 23, 7, 15, 71],⟨areaIndex (0,2,7),false,(58513/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[72, 24, 8, 16, 99, 84, 80],⟨areaIndex (4,5,7),true,(149141/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[26, 15, 95, 102, 1, 25],⟨areaIndex (2,7,8),false,(248361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[68, 1, 5, 85, 74, 106, 4],⟨areaIndex (0,3,7),false,(435489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[69, 2, 6, 86, 74, 102],⟨areaIndex (0,4,7),false,(120701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[70, 3, 7, 87, 8, 5],⟨areaIndex (1,2,7),true,(169047/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[71, 4, 8, 88, 40, 85],⟨areaIndex (3,5,7),false,(475599/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(475599/1000000)⟩, ⟨areaIndex (1,2,7),true,(169047/1000000)⟩, ⟨areaIndex (0,4,7),false,(120701/250000)⟩,
   ⟨areaIndex (0,3,7),false,(435489/1000000)⟩, ⟨areaIndex (2,7,8),false,(248361/1000000)⟩, ⟨areaIndex (4,5,7),true,(149141/500000)⟩,
   ⟨areaIndex (0,2,7),false,(58513/125000)⟩, ⟨areaIndex (1,2,5),true,(88767/250000)⟩, ⟨areaIndex (0,3,5),true,(164711/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(295963/1000000)⟩, ⟨areaIndex (1,2,4),true,(97991/250000)⟩, ⟨areaIndex (1,2,3),true,(88767/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 31,[100, 16],⟨areaIndex (0,2,3),true,(709813/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 81],⟨areaIndex (2,3,5),true,(714971/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 82],⟨areaIndex (2,4,5),true,(711353/1000000)⟩⟩, .regular ⟨.polynomial 34,[4, 20, 92],⟨areaIndex (1,2,4),true,(51413/125000)⟩⟩,
   .regular ⟨.polynomial 5,[119, 95, 3, 102, 79],⟨areaIndex (0,2,9),true,(107581/1000000)⟩⟩, .regular ⟨.polynomial 35,[1, 14, 12, 94, 77],⟨areaIndex (1,2,7),true,(8777/50000)⟩⟩,
   .regular ⟨.polynomial 7,[99, 15, 4, 95, 78],⟨areaIndex (2,3,7),true,(115181/1000000)⟩⟩, .regular ⟨.polynomial 44,[21, 16, 19, 0, 7],⟨areaIndex (0,2,7),true,(128919/500000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 87, 108, 46, 21],⟨areaIndex (3,7,8),true,(2017/15625)⟩⟩, .regular ⟨.polynomial 45,[27, 89, 109, 96, 13],⟨areaIndex (0,5,8),true,(1803/15625)⟩⟩,
   .regular ⟨.polynomial 15,[7, 24, 19, 120, 99, 18, 88],⟨areaIndex (4,5,7),true,(37513/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 111, 20, 118, 4, 1, 11],⟨areaIndex (0,2,8),true,(112813/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(112813/500000)⟩, ⟨areaIndex (4,5,7),true,(37513/125000)⟩, ⟨areaIndex (0,5,8),true,(1803/15625)⟩,
   ⟨areaIndex (3,7,8),true,(2017/15625)⟩, ⟨areaIndex (0,2,7),true,(128919/500000)⟩, ⟨areaIndex (2,3,7),true,(115181/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(8777/50000)⟩, ⟨areaIndex (0,2,9),true,(107581/1000000)⟩, ⟨areaIndex (1,2,4),true,(51413/125000)⟩,
   ⟨areaIndex (2,4,5),true,(711353/1000000)⟩, ⟨areaIndex (2,3,5),true,(714971/1000000)⟩, ⟨areaIndex (0,2,3),true,(709813/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 39,[109, 21, 97, 19, 108, 9, 53],⟨areaIndex (1,4,7),true,(156841/1000000)⟩⟩, .regular ⟨.polynomial 18,[12, 92, 104, 113, 8, 4, 89],⟨areaIndex (2,7,8),true,(22499/200000)⟩⟩,
   .regular ⟨.polynomial 40,[107, 94, 100, 0, 11, 5, 55],⟨areaIndex (4,7,8),true,(3123/25000)⟩⟩, .regular ⟨.polynomial 41,[122, 115, 6],⟨areaIndex (0,3,7),true,(19693/62500)⟩⟩,
   .regular ⟨.polynomial 20,[0, 92, 54],⟨areaIndex (0,7,9),false,(4932/15625)⟩⟩, .regular ⟨.polynomial 46,[19, 29, 6],⟨areaIndex (0,4,5),true,(54103/500000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 118, 98],⟨areaIndex (0,5,7),true,(18837/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 115, 12],⟨areaIndex (1,2,3),true,(383721/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 7, 109],⟨areaIndex (1,2,4),true,(425381/1000000)⟩⟩, .regular ⟨.polynomial 25,[108, 7, 101],⟨areaIndex (2,5,7),true,(59699/200000)⟩⟩,
   .support 28 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [3, 25] ⟨areaIndex (0,3,5),true,(17309/100000)⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(383721/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(383721/1000000)⟩, ⟨areaIndex (0,3,5),true,(17309/100000)⟩, ⟨areaIndex (2,5,7),true,(59699/200000)⟩,
   ⟨areaIndex (1,2,4),true,(425381/1000000)⟩, ⟨areaIndex (1,2,3),true,(383721/1000000)⟩, ⟨areaIndex (0,5,7),true,(18837/62500)⟩,
   ⟨areaIndex (0,4,5),true,(54103/500000)⟩, ⟨areaIndex (0,7,9),false,(4932/15625)⟩, ⟨areaIndex (0,3,7),true,(19693/62500)⟩,
   ⟨areaIndex (4,7,8),true,(3123/25000)⟩, ⟨areaIndex (2,7,8),true,(22499/200000)⟩, ⟨areaIndex (1,4,7),true,(156841/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[102, 17, 8, 16, 102],⟨areaIndex (0,2,7),false,(451317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[103, 18, 9, 17, 7, 22, 111],⟨areaIndex (4,5,7),true,(39499/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[29, 17, 126, 133, 1, 19],⟨areaIndex (2,7,8),false,(5849/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[99, 1, 5, 116, 105, 137, 4],⟨areaIndex (0,3,7),false,(431733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[100, 2, 6, 117, 105, 10],⟨areaIndex (0,4,7),false,(119667/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[101, 3, 7, 118, 8, 5],⟨areaIndex (1,2,7),true,(18451/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[102, 4, 8, 119, 71, 116],⟨areaIndex (3,5,7),false,(236363/500000)⟩⟩, .regular ⟨.polynomial 31,[131, 17],⟨areaIndex (0,2,3),true,(142469/200000)⟩⟩,
   .regular ⟨.polynomial 43,[23, 112],⟨areaIndex (2,3,5),true,(364469/500000)⟩⟩, .regular ⟨.polynomial 0,[18, 113],⟨areaIndex (2,4,5),true,(72477/100000)⟩⟩,
   .regular ⟨.polynomial 34,[4, 21, 123],⟨areaIndex (1,2,4),true,(434351/1000000)⟩⟩, .regular ⟨.polynomial 5,[150, 126, 3, 133, 110],⟨areaIndex (0,2,9),true,(1349/12500)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(1349/12500)⟩, ⟨areaIndex (1,2,4),true,(434351/1000000)⟩, ⟨areaIndex (2,4,5),true,(72477/100000)⟩,
   ⟨areaIndex (2,3,5),true,(364469/500000)⟩, ⟨areaIndex (0,2,3),true,(142469/200000)⟩, ⟨areaIndex (3,5,7),false,(236363/500000)⟩,
   ⟨areaIndex (1,2,7),true,(18451/100000)⟩, ⟨areaIndex (0,4,7),false,(119667/250000)⟩, ⟨areaIndex (0,3,7),false,(431733/1000000)⟩,
   ⟨areaIndex (2,7,8),false,(5849/25000)⟩, ⟨areaIndex (4,5,7),true,(39499/125000)⟩, ⟨areaIndex (0,2,7),false,(451317/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 35,[1, 14, 12, 125, 108],⟨areaIndex (1,2,7),true,(187547/1000000)⟩⟩, .regular ⟨.polynomial 7,[130, 15, 4, 126, 109],⟨areaIndex (2,3,7),true,(58497/500000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 16, 19, 0, 7],⟨areaIndex (0,2,7),true,(273547/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 118, 139, 77, 22],⟨areaIndex (3,7,8),true,(27783/200000)⟩⟩,
   .regular ⟨.polynomial 45,[28, 120, 140, 127, 13],⟨areaIndex (0,5,8),true,(25331/200000)⟩⟩, .regular ⟨.polynomial 15,[7, 25, 19, 151, 130, 18, 119],⟨areaIndex (4,5,7),true,(317393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 142, 20, 149, 4, 1, 11],⟨areaIndex (0,2,8),true,(233473/1000000)⟩⟩, .regular ⟨.polynomial 47,[20, 132, 24, 136, 27, 9, 120],⟨areaIndex (3,5,7),true,(79447/250000)⟩⟩,
   .regular ⟨.polynomial 39,[141, 22, 129, 20, 140, 10, 85],⟨areaIndex (1,4,7),true,(161561/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 124, 136, 145, 9, 5, 121],⟨areaIndex (2,7,8),true,(114197/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[139, 126, 132, 0, 12, 6, 87],⟨areaIndex (4,7,8),true,(16857/125000)⟩⟩, .regular ⟨.polynomial 48,[19, 28, 3],⟨areaIndex (0,3,5),true,(187447/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(187447/1000000)⟩, ⟨areaIndex (4,7,8),true,(16857/125000)⟩, ⟨areaIndex (2,7,8),true,(114197/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(161561/1000000)⟩, ⟨areaIndex (3,5,7),true,(79447/250000)⟩, ⟨areaIndex (0,2,8),true,(233473/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(317393/1000000)⟩, ⟨areaIndex (0,5,8),true,(25331/200000)⟩, ⟨areaIndex (3,7,8),true,(27783/200000)⟩,
   ⟨areaIndex (0,2,7),true,(273547/1000000)⟩, ⟨areaIndex (2,3,7),true,(58497/500000)⟩, ⟨areaIndex (1,2,7),true,(187547/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[155, 148, 8],⟨areaIndex (0,3,7),true,(64983/200000)⟩⟩, .regular ⟨.polynomial 20,[0, 125, 87],⟨areaIndex (0,7,9),false,(305821/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 31, 8],⟨areaIndex (0,4,5),true,(140117/1000000)⟩⟩, .regular ⟨.polynomial 42,[10, 151, 131],⟨areaIndex (0,5,7),true,(62531/200000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 148, 14],⟨areaIndex (1,2,3),true,(397541/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 8, 142],⟨areaIndex (1,2,4),true,(110527/250000)⟩⟩,
   .regular ⟨.polynomial 25,[141, 8, 134],⟨areaIndex (2,5,7),true,(300197/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(397541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[134, 18, 7, 17, 134],⟨areaIndex (0,2,7),false,(439677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[135, 19, 8, 18, 6, 23, 143],⟨areaIndex (4,5,7),true,(5189/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[30, 18, 158, 165, 1, 20],⟨areaIndex (2,7,8),false,(225053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[131, 1, 4, 148, 137, 169, 11],⟨areaIndex (0,3,7),false,(6692/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(6692/15625)⟩, ⟨areaIndex (2,7,8),false,(225053/1000000)⟩, ⟨areaIndex (4,5,7),true,(5189/15625)⟩,
   ⟨areaIndex (0,2,7),false,(439677/1000000)⟩, ⟨areaIndex (1,2,5),true,(397541/1000000)⟩, ⟨areaIndex (2,5,7),true,(300197/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(110527/250000)⟩, ⟨areaIndex (1,2,3),true,(397541/1000000)⟩, ⟨areaIndex (0,5,7),true,(62531/200000)⟩,
   ⟨areaIndex (0,4,5),true,(140117/1000000)⟩, ⟨areaIndex (0,7,9),false,(305821/1000000)⟩, ⟨areaIndex (0,3,7),true,(64983/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[132, 2, 5, 149, 137, 9],⟨areaIndex (0,4,7),false,(473599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[133, 3, 6, 150, 7, 5],⟨areaIndex (1,2,7),true,(38497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[134, 4, 7, 151, 103, 148],⟨areaIndex (3,5,7),false,(117699/250000)⟩⟩, .regular ⟨.polynomial 43,[23, 143],⟨areaIndex (2,3,5),true,(147753/200000)⟩⟩,
   .regular ⟨.polynomial 0,[17, 144],⟨areaIndex (2,4,5),true,(367353/500000)⟩⟩, .regular ⟨.polynomial 34,[3, 20, 154],⟨areaIndex (1,2,4),true,(223523/500000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 11, 10, 155, 138],⟨areaIndex (1,2,7),true,(194167/1000000)⟩⟩, .regular ⟨.polynomial 7,[160, 12, 3, 156, 139],⟨areaIndex (2,3,7),true,(5913/50000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 13, 16, 0, 5],⟨areaIndex (0,2,7),true,(142857/500000)⟩⟩, .regular ⟨.polynomial 36,[20, 148, 169, 107, 19],⟨areaIndex (3,7,8),true,(146367/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 150, 15, 0, 7],⟨areaIndex (2,7,8),true,(116689/1000000)⟩⟩, .regular ⟨.polynomial 45,[28, 151, 171, 158, 12],⟨areaIndex (0,5,8),true,(13491/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(13491/100000)⟩, ⟨areaIndex (2,7,8),true,(116689/1000000)⟩, ⟨areaIndex (3,7,8),true,(146367/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(142857/500000)⟩, ⟨areaIndex (2,3,7),true,(5913/50000)⟩, ⟨areaIndex (1,2,7),true,(194167/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(223523/500000)⟩, ⟨areaIndex (2,4,5),true,(367353/500000)⟩, ⟨areaIndex (2,3,5),true,(147753/200000)⟩,
   ⟨areaIndex (3,5,7),false,(117699/250000)⟩, ⟨areaIndex (1,2,7),true,(38497/200000)⟩, ⟨areaIndex (0,4,7),false,(473599/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[165, 0, 158, 29, 7, 179, 113],⟨areaIndex (0,4,8),true,(116887/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 173, 18, 180, 5, 1, 10],⟨areaIndex (0,2,8),true,(119561/500000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 163, 22, 167, 25, 9, 151],⟨areaIndex (3,5,7),true,(332557/1000000)⟩⟩, .regular ⟨.polynomial 40,[168, 155, 161, 4, 10, 5, 116],⟨areaIndex (4,7,8),true,(14267/100000)⟩⟩,
   .regular ⟨.polynomial 48,[16, 24, 1],⟨areaIndex (0,3,5),true,(54231/250000)⟩⟩, .regular ⟨.polynomial 41,[184, 177, 7],⟨areaIndex (0,3,7),true,(332367/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 154, 116],⟨areaIndex (0,7,9),false,(298369/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 27, 21],⟨areaIndex (0,4,5),true,(10697/62500)⟩⟩,
   .regular ⟨.polynomial 21,[7, 180, 4],⟨areaIndex (0,4,7),true,(352557/1000000)⟩⟩, .regular ⟨.polynomial 42,[9, 181, 161],⟨areaIndex (0,5,7),true,(32091/100000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 178, 14],⟨areaIndex (1,2,3),true,(405427/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 28, 8],⟨areaIndex (2,3,5),true,(375507/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(375507/500000)⟩, ⟨areaIndex (1,2,3),true,(405427/1000000)⟩, ⟨areaIndex (0,5,7),true,(32091/100000)⟩,
   ⟨areaIndex (0,4,7),true,(352557/1000000)⟩, ⟨areaIndex (0,4,5),true,(10697/62500)⟩, ⟨areaIndex (0,7,9),false,(298369/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(332367/1000000)⟩, ⟨areaIndex (0,3,5),true,(54231/250000)⟩, ⟨areaIndex (4,7,8),true,(14267/100000)⟩,
   ⟨areaIndex (3,5,7),true,(332557/1000000)⟩, ⟨areaIndex (0,2,8),true,(119561/500000)⟩, ⟨areaIndex (0,4,8),true,(116887/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[171, 13, 164],⟨areaIndex (2,5,7),true,(302689/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(405427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[164, 18, 8, 17, 164],⟨areaIndex (0,2,7),false,(430959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[165, 19, 9, 18, 7, 22, 173],⟨areaIndex (4,5,7),true,(345413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,1,5, false⟩,[165, 177, 7, 19, 202, 162, 161],⟨areaIndex (1,5,7),false,(368249/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,7, true⟩,[29, 19, 189, 196, 2, 21],⟨areaIndex (2,7,8),false,(5453/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[162, 2, 5, 179, 168, 200, 13],⟨areaIndex (0,3,7),false,(26397/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[163, 3, 6, 180, 168, 11],⟨areaIndex (0,4,7),false,(467833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[164, 4, 7, 181, 185, 8],⟨areaIndex (2,3,7),true,(119887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[165, 5, 8, 182, 134, 179],⟨areaIndex (3,5,7),false,(467969/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[18, 174],⟨areaIndex (2,4,5),true,(18563/25000)⟩⟩, .regular ⟨.polynomial 52,[26, 17, 2],⟨areaIndex (0,2,3),true,(46123/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(46123/62500)⟩, ⟨areaIndex (2,4,5),true,(18563/25000)⟩, ⟨areaIndex (3,5,7),false,(467969/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(119887/1000000)⟩, ⟨areaIndex (0,4,7),false,(467833/1000000)⟩, ⟨areaIndex (0,3,7),false,(26397/62500)⟩,
   ⟨areaIndex (2,7,8),false,(5453/25000)⟩, ⟨areaIndex (1,5,7),false,(368249/500000)⟩, ⟨areaIndex (4,5,7),true,(345413/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(430959/1000000)⟩, ⟨areaIndex (1,2,5),true,(405427/1000000)⟩, ⟨areaIndex (2,5,7),true,(302689/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 52,[174, 18, 3],⟨areaIndex (0,2,7),false,(107333/250000)⟩⟩, .regular ⟨.polynomial 53,[4, 12, 22],⟨areaIndex (2,3,5),true,(755133/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[212, 13, 16, 12, 9],⟨areaIndex (0,2,5),true,(1719/8000)⟩⟩, .regular ⟨.polynomial 55,[30, 184, 21, 188, 7],⟨areaIndex (2,3,7),true,(122867/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 15, 18, 0, 6],⟨areaIndex (0,2,7),true,(59847/200000)⟩⟩, .regular ⟨.polynomial 36,[23, 180, 201, 139, 22],⟨areaIndex (3,7,8),true,(76173/500000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 182, 17, 0, 8],⟨areaIndex (2,7,8),true,(122957/1000000)⟩⟩, .regular ⟨.polynomial 45,[29, 183, 203, 190, 13],⟨areaIndex (0,5,8),true,(141607/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 204, 19, 211, 4, 0, 10],⟨areaIndex (0,2,8),true,(247401/1000000)⟩⟩, .regular ⟨.polynomial 47,[28, 194, 23, 198, 27, 10, 182],⟨areaIndex (3,5,7),true,(86483/250000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 186, 6, 2, 28, 193, 9],⟨areaIndex (3,5,8),true,(34047/125000)⟩⟩, .regular ⟨.polynomial 48,[16, 25, 1],⟨areaIndex (0,3,5),true,(24449/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(24449/100000)⟩, ⟨areaIndex (3,5,8),true,(34047/125000)⟩, ⟨areaIndex (3,5,7),true,(86483/250000)⟩,
   ⟨areaIndex (0,2,8),true,(247401/1000000)⟩, ⟨areaIndex (0,5,8),true,(141607/1000000)⟩, ⟨areaIndex (2,7,8),true,(122957/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(76173/500000)⟩, ⟨areaIndex (0,2,7),true,(59847/200000)⟩, ⟨areaIndex (2,3,7),true,(122867/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1719/8000)⟩, ⟨areaIndex (2,3,5),true,(755133/1000000)⟩, ⟨areaIndex (0,2,7),false,(107333/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[215, 208, 6],⟨areaIndex (0,3,7),true,(169173/500000)⟩⟩, .regular ⟨.polynomial 20,[0, 185, 147],⟨areaIndex (0,7,9),false,(29239/100000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 28, 22],⟨areaIndex (0,4,5),true,(19849/100000)⟩⟩, .regular ⟨.polynomial 42,[7, 211, 191],⟨areaIndex (0,5,7),true,(327607/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 27, 6],⟨areaIndex (2,3,5),true,(24109/31250)⟩⟩, .regular ⟨.polynomial 25,[200, 10, 193],⟨areaIndex (2,5,7),true,(308957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[192, 14, 5, 13, 15, 155],⟨areaIndex (2,5,7),false,(25159/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[193, 15, 6, 14, 4, 20, 201],⟨areaIndex (4,5,7),true,(356983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[188, 0, 2, 205, 194, 226, 8],⟨areaIndex (0,3,7),false,(206167/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[189, 1, 3, 206, 194, 6],⟨areaIndex (0,4,7),false,(458681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[190, 2, 4, 207, 211, 5],⟨areaIndex (2,3,7),true,(15361/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[191, 3, 5, 208, 160, 205],⟨areaIndex (3,5,7),false,(460859/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(460859/1000000)⟩, ⟨areaIndex (2,3,7),true,(15361/125000)⟩, ⟨areaIndex (0,4,7),false,(458681/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(206167/500000)⟩, ⟨areaIndex (4,5,7),true,(356983/1000000)⟩, ⟨areaIndex (2,5,7),false,(25159/62500)⟩,
   ⟨areaIndex (2,5,7),true,(308957/1000000)⟩, ⟨areaIndex (2,3,5),true,(24109/31250)⟩, ⟨areaIndex (0,5,7),true,(327607/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(19849/100000)⟩, ⟨areaIndex (0,7,9),false,(29239/100000)⟩, ⟨areaIndex (0,3,7),true,(169173/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[5, 200, 17, 207, 1, 0],⟨areaIndex (3,7,8),false,(54881/250000)⟩⟩, .regular ⟨.polynomial 52,[20, 12, 2],⟨areaIndex (0,2,3),true,(760469/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[200, 13, 3],⟨areaIndex (0,2,7),false,(6568/15625)⟩⟩, .regular ⟨.polynomial 33,[6, 223, 21],⟨areaIndex (0,3,8),false,(41747/250000)⟩⟩,
   .regular ⟨.polynomial 3,[213, 10, 8],⟨areaIndex (2,4,5),true,(37947/50000)⟩⟩, .regular ⟨.polynomial 55,[24, 210, 16, 214, 7],⟨areaIndex (2,3,7),true,(16159/125000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 12, 14, 0, 6],⟨areaIndex (0,2,7),true,(318719/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 206, 227, 165, 6],⟨areaIndex (0,7,9),true,(52399/250000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 207, 228, 166, 18],⟨areaIndex (3,7,8),true,(157363/1000000)⟩⟩, .regular ⟨.polynomial 49,[3, 209, 15, 0, 9],⟨areaIndex (2,7,8),true,(131581/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[237, 210, 230, 23, 9],⟨areaIndex (0,5,8),true,(154789/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 22, 17, 241, 220, 23, 209],⟨areaIndex (4,5,7),true,(179283/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(179283/500000)⟩, ⟨areaIndex (0,5,8),true,(154789/1000000)⟩, ⟨areaIndex (2,7,8),true,(131581/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(157363/1000000)⟩, ⟨areaIndex (0,7,9),true,(52399/250000)⟩, ⟨areaIndex (0,2,7),true,(318719/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(16159/125000)⟩, ⟨areaIndex (2,4,5),true,(37947/50000)⟩, ⟨areaIndex (0,3,8),false,(41747/250000)⟩,
   ⟨areaIndex (0,2,7),false,(6568/15625)⟩, ⟨areaIndex (0,2,3),true,(760469/1000000)⟩, ⟨areaIndex (3,7,8),false,(54881/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 50,[225, 1, 218, 27, 7, 239, 173],⟨areaIndex (0,4,8),true,(30849/250000)⟩⟩, .regular ⟨.polynomial 47,[25, 222, 21, 226, 24, 8, 210],⟨areaIndex (3,5,7),true,(180539/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 214, 8, 3, 25, 221, 11],⟨areaIndex (3,5,8),true,(290707/1000000)⟩⟩, .regular ⟨.polynomial 40,[228, 215, 221, 5, 10, 6, 176],⟨areaIndex (4,7,8),true,(157309/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 24, 21],⟨areaIndex (0,2,5),true,(121891/500000)⟩⟩, .regular ⟨.polynomial 57,[13, 6, 2],⟨areaIndex (0,3,5),true,(69627/250000)⟩⟩,
   .regular ⟨.polynomial 41,[245, 238, 9],⟨areaIndex (0,3,7),true,(343363/1000000)⟩⟩, .regular ⟨.polynomial 20,[0, 11, 177],⟨areaIndex (0,3,9),true,(8867/12500)⟩⟩,
   .regular ⟨.polynomial 46,[22, 28, 8],⟨areaIndex (0,4,5),true,(56873/250000)⟩⟩, .regular ⟨.polynomial 21,[8, 241, 5],⟨areaIndex (0,4,7),true,(74741/200000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 242, 222],⟨areaIndex (0,5,7),true,(340789/1000000)⟩⟩, .regular ⟨.polynomial 24,[232, 29, 11],⟨areaIndex (2,4,5),true,(760523/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(760523/1000000)⟩, ⟨areaIndex (0,5,7),true,(340789/1000000)⟩, ⟨areaIndex (0,4,7),true,(74741/200000)⟩,
   ⟨areaIndex (0,4,5),true,(56873/250000)⟩, ⟨areaIndex (0,3,9),true,(8867/12500)⟩, ⟨areaIndex (0,3,7),true,(343363/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(69627/250000)⟩, ⟨areaIndex (0,2,5),true,(121891/500000)⟩, ⟨areaIndex (4,7,8),true,(157309/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(290707/1000000)⟩, ⟨areaIndex (3,5,7),true,(180539/500000)⟩, ⟨areaIndex (0,4,8),true,(30849/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 25,[231, 14, 224],⟨areaIndex (2,5,7),true,(317581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[223, 19, 6, 18, 223],⟨areaIndex (0,2,7),false,(408951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[224, 20, 7, 19, 9, 187],⟨areaIndex (2,5,7),false,(384993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[225, 21, 8, 20, 6, 3, 233],⟨areaIndex (4,5,7),true,(37271/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[225, 237, 6, 21, 8, 239, 232],⟨areaIndex (3,7,9),true,(158021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[225, 0, 21, 10, 225],⟨areaIndex (0,7,9),false,(285753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[222, 2, 5, 239, 228, 260, 12],⟨areaIndex (0,3,7),false,(398963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[223, 3, 6, 240, 228, 10],⟨areaIndex (0,4,7),false,(223499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[224, 4, 7, 241, 193, 238],⟨areaIndex (3,5,7),false,(451077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[225, 5, 8, 242, 225],⟨areaIndex (4,5,7),false,(117749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[7, 234, 24, 241, 7],⟨areaIndex (2,5,8),false,(40103/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[8, 235, 25, 242, 29, 2],⟨areaIndex (3,7,8),false,(201923/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(201923/1000000)⟩, ⟨areaIndex (2,5,8),false,(40103/250000)⟩, ⟨areaIndex (4,5,7),false,(117749/250000)⟩,
   ⟨areaIndex (3,5,7),false,(451077/1000000)⟩, ⟨areaIndex (0,4,7),false,(223499/500000)⟩, ⟨areaIndex (0,3,7),false,(398963/1000000)⟩,
   ⟨areaIndex (0,7,9),false,(285753/1000000)⟩, ⟨areaIndex (3,7,9),true,(158021/1000000)⟩, ⟨areaIndex (4,5,7),true,(37271/100000)⟩,
   ⟨areaIndex (2,5,7),false,(384993/1000000)⟩, ⟨areaIndex (0,2,7),false,(408951/1000000)⟩, ⟨areaIndex (2,5,7),true,(317581/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 52,[29, 17, 30],⟨areaIndex (0,2,3),true,(395677/500000)⟩⟩, .regular ⟨.polynomial 1,[30, 15, 246],⟨areaIndex (0,2,4),true,(49089/62500)⟩⟩,
   .regular ⟨.polynomial 33,[7, 258, 29],⟨areaIndex (0,3,8),false,(743/5000)⟩⟩, .regular ⟨.polynomial 58,[7, 259, 23],⟨areaIndex (0,4,8),false,(196689/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[34, 15, 26],⟨areaIndex (2,3,5),true,(807931/1000000)⟩⟩, .regular ⟨.polynomial 3,[250, 16, 13],⟨areaIndex (2,4,5),true,(783291/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 247, 23, 248, 9],⟨areaIndex (0,3,4),true,(128213/1000000)⟩⟩, .regular ⟨.polynomial 55,[36, 248, 24, 252, 11],⟨areaIndex (2,3,7),true,(137749/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 19, 21, 0, 11],⟨areaIndex (0,2,7),true,(172907/500000)⟩⟩, .regular ⟨.polynomial 44,[26, 20, 22, 1, 19],⟨areaIndex (3,5,7),true,(95359/250000)⟩⟩,
   .regular ⟨.polynomial 36,[27, 245, 266, 17, 16],⟨areaIndex (3,7,8),true,(81589/500000)⟩⟩, .regular ⟨.polynomial 60,[256, 1, 22, 252, 13],⟨areaIndex (2,3,7),true,(138023/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(138023/1000000)⟩, ⟨areaIndex (3,7,8),true,(81589/500000)⟩, ⟨areaIndex (3,5,7),true,(95359/250000)⟩,
   ⟨areaIndex (0,2,7),true,(172907/500000)⟩, ⟨areaIndex (2,3,7),true,(137749/1000000)⟩, ⟨areaIndex (0,3,4),true,(128213/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(783291/1000000)⟩, ⟨areaIndex (2,3,5),true,(807931/1000000)⟩, ⟨areaIndex (0,4,8),false,(196689/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(743/5000)⟩, ⟨areaIndex (0,2,4),true,(49089/62500)⟩, ⟨areaIndex (0,2,3),true,(395677/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 49,[0, 248, 23, 1, 15],⟨areaIndex (2,7,8),true,(71671/500000)⟩⟩, .regular ⟨.polynomial 37,[276, 249, 269, 34, 13],⟨areaIndex (0,5,8),true,(44181/250000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 31, 25, 7, 259, 32, 248],⟨areaIndex (4,5,7),true,(190323/500000)⟩⟩, .regular ⟨.polynomial 61,[264, 28, 257, 6, 9, 32, 212],⟨areaIndex (0,4,7),true,(94121/250000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 272, 27, 279, 4, 2, 19],⟨areaIndex (0,2,8),true,(2289/8000)⟩⟩, .regular ⟨.polynomial 62,[259, 273, 2, 280, 258, 3, 20],⟨areaIndex (0,4,8),true,(16761/125000)⟩⟩,
   .regular ⟨.polynomial 17,[17, 254, 6, 4, 35, 261, 28],⟨areaIndex (3,5,8),true,(79423/250000)⟩⟩, .regular ⟨.polynomial 63,[17, 255, 264, 5, 3, 262, 29],⟨areaIndex (4,5,8),true,(304419/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[269, 256, 262, 7, 14, 9, 217],⟨areaIndex (4,7,8),true,(167761/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 38, 9],⟨areaIndex (0,2,3),true,(517/625)⟩⟩,
   .regular ⟨.polynomial 65,[5, 8, 23],⟨areaIndex (0,2,5),true,(302437/1000000)⟩⟩, .regular ⟨.polynomial 57,[20, 9, 4],⟨areaIndex (0,3,5),true,(43227/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(43227/125000)⟩, ⟨areaIndex (0,2,5),true,(302437/1000000)⟩, ⟨areaIndex (0,2,3),true,(517/625)⟩,
   ⟨areaIndex (4,7,8),true,(167761/1000000)⟩, ⟨areaIndex (4,5,8),true,(304419/1000000)⟩, ⟨areaIndex (3,5,8),true,(79423/250000)⟩,
   ⟨areaIndex (0,4,8),true,(16761/125000)⟩, ⟨areaIndex (0,2,8),true,(2289/8000)⟩, ⟨areaIndex (0,4,7),true,(94121/250000)⟩,
   ⟨areaIndex (4,5,7),true,(190323/500000)⟩, ⟨areaIndex (0,5,8),true,(44181/250000)⟩, ⟨areaIndex (2,7,8),true,(71671/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 41,[287, 280, 13],⟨areaIndex (0,3,7),true,(174589/500000)⟩⟩, .regular ⟨.polynomial 66,[21, 11, 5],⟨areaIndex (0,4,5),true,(142227/500000)⟩⟩,
   .regular ⟨.polynomial 21,[8, 282, 5],⟨areaIndex (0,4,7),true,(394849/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 283, 263],⟨areaIndex (0,5,7),true,(90681/250000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 39, 18],⟨areaIndex (2,3,5),true,(10463/12500)⟩⟩, .regular ⟨.polynomial 24,[274, 40, 14],⟨areaIndex (2,4,5),true,(791227/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[273, 17, 266],⟨areaIndex (2,5,7),true,(164671/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[265, 19, 6, 22, 8, 228],⟨areaIndex (2,5,7),false,(89601/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[266, 20, 7, 23, 8, 3],⟨areaIndex (3,5,7),true,(96419/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[267, 21, 8, 24, 7, 3, 275],⟨areaIndex (4,5,7),true,(399527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,0,2, true⟩,[267, 279, 7, 25, 267],⟨areaIndex (0,2,7),false,(6152/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[232, 2, 4, 23, 13, 12],⟨areaIndex (0,2,7),true,(346389/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(346389/1000000)⟩, ⟨areaIndex (0,2,7),false,(6152/15625)⟩, ⟨areaIndex (4,5,7),true,(399527/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(96419/250000)⟩, ⟨areaIndex (2,5,7),false,(89601/250000)⟩, ⟨areaIndex (2,5,7),true,(164671/500000)⟩,
   ⟨areaIndex (2,4,5),true,(791227/1000000)⟩, ⟨areaIndex (2,3,5),true,(10463/12500)⟩, ⟨areaIndex (0,5,7),true,(90681/250000)⟩,
   ⟨areaIndex (0,4,7),true,(394849/1000000)⟩, ⟨areaIndex (0,4,5),true,(142227/500000)⟩, ⟨areaIndex (0,3,7),true,(174589/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[264, 2, 5, 281, 269, 10],⟨areaIndex (0,4,7),false,(107307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[265, 3, 6, 282, 234, 279],⟨areaIndex (3,5,7),false,(54717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,7, false⟩,[6, 274, 25, 281, 26, 0],⟨areaIndex (3,7,8),false,(174751/1000000)⟩⟩, .regular ⟨.polynomial 52,[3, 14, 27],⟨areaIndex (0,2,3),true,(83359/100000)⟩⟩,
   .regular ⟨.polynomial 67,[0, 9, 17, 28, 237],⟨areaIndex (0,2,7),true,(348709/1000000)⟩⟩, .regular ⟨.polynomial 55,[0, 282, 16, 286, 4],⟨areaIndex (2,3,7),true,(151209/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 11, 14, 0, 4],⟨areaIndex (0,2,7),true,(38801/100000)⟩⟩, .regular ⟨.polynomial 44,[8, 5, 18, 12, 1],⟨areaIndex (0,5,7),false,(94819/250000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 5, 300, 2, 19],⟨areaIndex (2,7,8),false,(78387/500000)⟩⟩, .regular ⟨.polynomial 69,[2, 281, 301, 14, 0],⟨areaIndex (0,5,7),true,(21277/50000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(21277/50000)⟩, ⟨areaIndex (2,7,8),false,(78387/500000)⟩, ⟨areaIndex (0,5,7),false,(94819/250000)⟩,
   ⟨areaIndex (0,2,7),true,(38801/100000)⟩, ⟨areaIndex (2,3,7),true,(151209/1000000)⟩, ⟨areaIndex (0,2,7),true,(348709/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(83359/100000)⟩, ⟨areaIndex (3,7,8),false,(174751/1000000)⟩, ⟨areaIndex (3,5,7),false,(54717/125000)⟩,
   ⟨areaIndex (0,4,7),false,(107307/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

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
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,5,7)) (low := (21277/50000))
    (high := (94819/250000)) hb23
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmmmpStage0
