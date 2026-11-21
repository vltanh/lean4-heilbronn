module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((2533/20000),(20869/31250)), ((53243/500000),(201211/500000)), ((113537/250000),(42007/50000)), ((698963/1000000),(907/1000)), ((53243/500000),(96109/125000)), ((698963/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((4653/10000),(419937/500000)), ((88141/500000),(5897/10000)), ((28297/200000),(314099/500000)), ((12737/62500),(181283/250000)), ((813611/1000000),(1)), ((32621/100000),(366579/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(109851779923/125000000000)⟩, ⟨areaIndex (2,3,9),false,(7925634577/25000000000)⟩, ⟨areaIndex (2,3,5),false,(239441059/250000000)⟩,
   ⟨areaIndex (1,3,5),false,(495048401/500000000)⟩, ⟨areaIndex (1,2,5),false,(366827/500000)⟩, ⟨areaIndex (0,3,5),false,(17467/20000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(4155569539/5000000000)⟩, ⟨areaIndex (0,2,3),false,(5429767293/6250000000)⟩,
   ⟨areaIndex (0,1,3),false,(47754007689/62500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(698963/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(698963/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(2316937009/15625000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (109851779923/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (7925634577/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239441059/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495048401/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (366827/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (17467/20000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (4155569539/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5429767293/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (47754007689/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (698963/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (698963/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2316937009/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 8 2 3 5 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 7 8 2 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (0,2,3,7)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,7,8)

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (2,3,4,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,3,5,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (2,3,7,8)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(0,5,7),(0,3,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,3,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (1,2,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (2,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,3,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,5,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨5,0,1,2,7⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 8 0 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[8, 28],⟨areaIndex (2,7,8),false,(268913/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 23, 20],⟨areaIndex (3,5,7),false,(117153/200000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 36, 39, 38, 11],⟨areaIndex (0,2,5),true,(95791/1000000)⟩⟩, .regular ⟨.polynomial 3,[39, 34, 0, 38, 10],⟨areaIndex (0,3,5),true,(94747/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[40, 23, 1, 26, 6],⟨areaIndex (0,2,7),true,(42293/200000)⟩⟩, .regular ⟨.polynomial 5,[40, 27, 38, 29, 13],⟨areaIndex (3,4,7),true,(105473/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[2, 28, 39, 29, 14],⟨areaIndex (3,5,7),true,(234611/1000000)⟩⟩, .regular ⟨.polynomial 7,[30, 35, 26, 39, 29, 36, 5],⟨areaIndex (0,2,8),true,(170033/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[31, 18, 21, 24, 29, 19, 8],⟨areaIndex (3,7,8),true,(1873/20000)⟩⟩, .regular ⟨.polynomial 9,[17, 4, 31],⟨areaIndex (0,3,7),false,(282149/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 38, 1],⟨areaIndex (0,3,7),true,(5593/20000)⟩⟩, .regular ⟨.polynomial 11,[33, 31, 5],⟨areaIndex (2,3,4),true,(291473/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(291473/1000000)⟩, ⟨areaIndex (0,3,7),true,(5593/20000)⟩, ⟨areaIndex (0,3,7),false,(282149/500000)⟩,
   ⟨areaIndex (3,7,8),true,(1873/20000)⟩, ⟨areaIndex (0,2,8),true,(170033/1000000)⟩, ⟨areaIndex (3,5,7),true,(234611/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(105473/1000000)⟩, ⟨areaIndex (0,2,7),true,(42293/200000)⟩, ⟨areaIndex (0,3,5),true,(94747/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(95791/1000000)⟩, ⟨areaIndex (3,5,7),false,(117153/200000)⟩, ⟨areaIndex (2,7,8),false,(268913/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[14, 34, 5],⟨areaIndex (2,5,7),false,(315077/500000)⟩⟩, .regular ⟨.polynomial 13,[35, 29, 4],⟨areaIndex (2,3,8),true,(5593/20000)⟩⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [44, 1] ⟨areaIndex (0,2,5),true,(107139/1000000)⟩, .support 15 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [45, 5] ⟨areaIndex (0,3,5),true,(1251/10000)⟩,
   .regular ⟨.polynomial 16,[43],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 17,[32],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[26, 40, 7, 13, 26],⟨areaIndex (0,2,7),false,(496113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,1,5, false⟩,[27, 41, 8, 14, 56, 23, 22],⟨areaIndex (1,5,7),false,(395803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[28, 42, 9, 15, 5, 2],⟨areaIndex (2,5,7),false,(6331/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,4, false⟩,[29, 43, 10, 16, 56, 9],⟨areaIndex (3,4,7),true,(109697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[30, 44, 11, 17, 6, 45],⟨areaIndex (3,5,7),true,(14899/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[31, 9, 55, 15, 29, 24],⟨areaIndex (2,8,9),false,(68241/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(68241/125000)⟩, ⟨areaIndex (3,5,7),true,(14899/62500)⟩, ⟨areaIndex (3,4,7),true,(109697/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(6331/12500)⟩, ⟨areaIndex (1,5,7),false,(395803/500000)⟩, ⟨areaIndex (0,2,7),false,(496113/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(1251/10000)⟩,
   ⟨areaIndex (0,2,5),true,(107139/1000000)⟩, ⟨areaIndex (2,3,8),true,(5593/20000)⟩, ⟨areaIndex (2,5,7),false,(315077/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[6, 1, 43, 46, 60, 9],⟨areaIndex (0,2,7),true,(44893/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[7, 2, 44, 47, 33, 9],⟨areaIndex (0,3,7),false,(499619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[8, 3, 45, 48, 53, 9],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[9, 4, 46, 49, 48, 44],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[10, 5, 47, 50, 10],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 40, 45, 47, 17, 44, 7],⟨areaIndex (3,4,8),true,(132509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[6, 40, 2, 46, 18, 0, 44],⟨areaIndex (3,4,7),true,(13403/100000)⟩⟩, .regular ⟨.polynomial 18,[4, 56, 53],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[54, 52, 1],⟨areaIndex (2,3,4),true,(32003/100000)⟩⟩, .regular ⟨.polynomial 20,[1, 52, 16, 55, 15],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[57, 62, 53, 66, 56, 63, 5],⟨areaIndex (0,2,8),true,(186167/1000000)⟩⟩, .regular ⟨.polynomial 21,[1, 60, 57],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(307021/1000000)⟩, ⟨areaIndex (0,2,8),true,(186167/1000000)⟩, ⟨areaIndex (1,2,7),true,(121021/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(32003/100000)⟩, ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (3,4,7),true,(13403/100000)⟩,
   ⟨areaIndex (3,4,8),true,(132509/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114429/1000000)⟩, ⟨areaIndex (0,3,7),false,(499619/1000000)⟩, ⟨areaIndex (0,2,7),true,(44893/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 14 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [66, 15] ⟨areaIndex (0,2,5),true,(140869/1000000)⟩, .support 15 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [67, 11] ⟨areaIndex (0,3,5),true,(7137/50000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[47, 61, 28, 14, 2, 21],⟨areaIndex (2,5,7),false,(502869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[48, 62, 29, 15, 2, 63],⟨areaIndex (3,5,7),true,(15017/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[49, 27, 73, 6, 47, 42],⟨areaIndex (2,8,9),false,(538927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[24, 1, 61, 64, 78, 5],⟨areaIndex (0,2,7),true,(227923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[25, 2, 62, 65, 51, 5],⟨areaIndex (0,3,7),false,(49781/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[26, 3, 63, 66, 8, 5],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 56, 61, 63, 12, 60, 14],⟨areaIndex (3,4,8),true,(71287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 56, 18, 62, 13, 0, 60],⟨areaIndex (3,4,7),true,(70677/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 72, 69],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(155961/500000)⟩, ⟨areaIndex (3,4,7),true,(70677/500000)⟩, ⟨areaIndex (3,4,8),true,(71287/500000)⟩,
   ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (0,3,7),false,(49781/100000)⟩, ⟨areaIndex (0,2,7),true,(227923/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(538927/1000000)⟩, ⟨areaIndex (3,5,7),true,(15017/62500)⟩, ⟨areaIndex (2,5,7),false,(502869/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (0,3,5),true,(7137/50000)⟩, ⟨areaIndex (0,2,5),true,(140869/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 19,[70, 68, 1],⟨areaIndex (2,3,4),true,(163677/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 68, 10, 71, 31],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 61, 78, 68, 49],⟨areaIndex (0,5,8),true,(48273/500000)⟩⟩, .regular ⟨.polynomial 7,[74, 79, 70, 83, 73, 0, 22],⟨areaIndex (0,2,8),true,(186783/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 80, 63],⟨areaIndex (0,5,7),true,(141273/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 78, 75],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩,
   .support 14 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [1, 14] ⟨areaIndex (0,2,5),true,(17957/125000)⟩, .support 15 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [2, 11] ⟨areaIndex (0,3,5),true,(72527/500000)⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[65, 79, 46, 14, 2, 39],⟨areaIndex (2,5,7),false,(502571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[66, 80, 47, 15, 2, 81],⟨areaIndex (3,5,7),true,(6013/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[67, 45, 91, 7, 65, 60],⟨areaIndex (2,8,9),false,(26933/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(26933/50000)⟩, ⟨areaIndex (3,5,7),true,(6013/25000)⟩, ⟨areaIndex (2,5,7),false,(502571/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (0,3,5),true,(72527/500000)⟩, ⟨areaIndex (0,2,5),true,(17957/125000)⟩,
   ⟨areaIndex (1,2,3),true,(31343/100000)⟩, ⟨areaIndex (0,5,7),true,(141273/500000)⟩, ⟨areaIndex (0,2,8),true,(186783/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(48273/500000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩, ⟨areaIndex (2,3,4),true,(163677/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[42, 1, 79, 82, 96, 5],⟨areaIndex (0,2,7),true,(228209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[43, 2, 80, 83, 69, 5],⟨areaIndex (0,3,7),false,(497573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[44, 3, 81, 84, 8, 5],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 74, 79, 81, 14, 78, 16],⟨areaIndex (3,4,8),true,(72657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 74, 36, 80, 15, 0, 78],⟨areaIndex (3,4,7),true,(2863/20000)⟩⟩, .regular ⟨.polynomial 18,[2, 90, 87],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[88, 86, 1],⟨areaIndex (2,3,4),true,(6583/20000)⟩⟩, .regular ⟨.polynomial 20,[1, 86, 10, 89, 49],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩,
   .regular ⟨.polynomial 24,[105, 87, 15, 11, 48],⟨areaIndex (0,2,5),true,(144649/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 80, 97, 87, 68],⟨areaIndex (0,5,8),true,(96759/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[93, 98, 89, 102, 92, 0, 41],⟨areaIndex (0,2,8),true,(9341/50000)⟩⟩, .regular ⟨.polynomial 23,[1, 99, 82],⟨areaIndex (0,5,7),true,(282759/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(282759/1000000)⟩, ⟨areaIndex (0,2,8),true,(9341/50000)⟩, ⟨areaIndex (0,5,8),true,(96759/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(144649/1000000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩, ⟨areaIndex (2,3,4),true,(6583/20000)⟩,
   ⟨areaIndex (1,2,3),true,(314551/1000000)⟩, ⟨areaIndex (3,4,7),true,(2863/20000)⟩, ⟨areaIndex (3,4,8),true,(72657/500000)⟩,
   ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (0,3,7),false,(497573/1000000)⟩, ⟨areaIndex (0,2,7),true,(228209/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[4, 97, 94],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .support 15 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [1, 11] ⟨areaIndex (0,3,5),true,(36307/250000)⟩,
   .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[83, 97, 64, 14, 6, 57],⟨areaIndex (2,5,7),false,(7851/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[84, 98, 65, 15, 2, 99],⟨areaIndex (3,5,7),true,(120269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[85, 63, 109, 6, 83, 78],⟨areaIndex (2,8,9),false,(538643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[60, 1, 97, 100, 114, 9],⟨areaIndex (0,2,7),true,(228311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,3, false⟩,[61, 2, 98, 101, 87, 5],⟨areaIndex (0,3,7),false,(99511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[62, 3, 99, 102, 7, 5],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[5, 92, 97, 99, 14, 96, 16],⟨areaIndex (3,4,8),true,(14599/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[4, 92, 54, 98, 15, 0, 96],⟨areaIndex (3,4,7),true,(143587/1000000)⟩⟩, .regular ⟨.polynomial 18,[2, 108, 105],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19697/62500)⟩, ⟨areaIndex (3,4,7),true,(143587/1000000)⟩, ⟨areaIndex (3,4,8),true,(14599/100000)⟩,
   ⟨areaIndex (1,2,7),true,(2018/15625)⟩, ⟨areaIndex (0,3,7),false,(99511/200000)⟩, ⟨areaIndex (0,2,7),true,(228311/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(538643/1000000)⟩, ⟨areaIndex (3,5,7),true,(120269/500000)⟩, ⟨areaIndex (2,5,7),false,(7851/15625)⟩,
   ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (0,3,5),true,(36307/250000)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 19,[106, 104, 1],⟨areaIndex (2,3,4),true,(329587/1000000)⟩⟩, .regular ⟨.polynomial 20,[1, 104, 10, 107, 67],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[123, 105, 14, 11, 66],⟨areaIndex (0,2,5),true,(145257/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 98, 115, 105, 86],⟨areaIndex (0,5,8),true,(24193/250000)⟩⟩,
   .regular ⟨.polynomial 7,[111, 116, 107, 120, 110, 0, 59],⟨areaIndex (0,2,8),true,(186823/1000000)⟩⟩, .regular ⟨.polynomial 25,[125, 100, 111, 1, 78, 107, 70],⟨areaIndex (3,5,8),true,(100329/500000)⟩⟩,
   .regular ⟨.polynomial 23,[2, 118, 101],⟨areaIndex (0,5,7),true,(70693/250000)⟩⟩, .regular ⟨.polynomial 21,[5, 116, 113],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩,
   .support 15 ⟨areaIndex (0,5,7), areaIndex (0,3,7), areaIndex (0,3,5), (1023/1000)⟩ [1, 12] ⟨areaIndex (0,3,5),true,(3631/25000)⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[102, 116, 83, 15, 7, 76],⟨areaIndex (2,5,7),false,(502399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[103, 117, 84, 16, 2, 118],⟨areaIndex (3,5,7),true,(12027/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(12027/50000)⟩, ⟨areaIndex (2,5,7),false,(502399/1000000)⟩, ⟨areaIndex (1,2,5),true,(315231/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(3631/25000)⟩, ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,5,7),true,(70693/250000)⟩,
   ⟨areaIndex (3,5,8),true,(100329/500000)⟩, ⟨areaIndex (0,2,8),true,(186823/1000000)⟩, ⟨areaIndex (0,5,8),true,(24193/250000)⟩,
   ⟨areaIndex (0,2,5),true,(145257/1000000)⟩, ⟨areaIndex (1,2,7),true,(129231/1000000)⟩, ⟨areaIndex (2,3,4),true,(329587/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[104, 82, 128, 7, 102, 97],⟨areaIndex (2,8,9),false,(269321/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[79, 1, 116, 119, 133, 10],⟨areaIndex (0,2,7),true,(228373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[80, 2, 117, 120, 6, 4],⟨areaIndex (1,2,7),true,(129289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[4, 110, 115, 117, 14, 114, 16],⟨areaIndex (3,4,8),true,(146159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[3, 110, 72, 116, 15, 0, 114],⟨areaIndex (3,4,7),true,(71847/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 126, 123],⟨areaIndex (1,2,3),true,(315289/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 122, 1],⟨areaIndex (2,3,4),true,(164847/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 122, 9, 125, 85],⟨areaIndex (1,2,7),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[141, 123, 13, 10, 84],⟨areaIndex (0,2,5),true,(72691/500000)⟩⟩, .regular ⟨.polynomial 22,[16, 116, 133, 123, 104],⟨areaIndex (0,5,8),true,(96773/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 134, 117],⟨areaIndex (0,5,7),true,(282773/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 132, 129],⟨areaIndex (1,2,3),true,(315307/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(315307/1000000)⟩, ⟨areaIndex (0,5,7),true,(282773/1000000)⟩, ⟨areaIndex (0,5,8),true,(96773/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(72691/500000)⟩, ⟨areaIndex (1,2,7),true,(129307/1000000)⟩, ⟨areaIndex (2,3,4),true,(164847/500000)⟩,
   ⟨areaIndex (1,2,3),true,(315289/1000000)⟩, ⟨areaIndex (3,4,7),true,(71847/500000)⟩, ⟨areaIndex (3,4,8),true,(146159/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129289/1000000)⟩, ⟨areaIndex (0,2,7),true,(228373/1000000)⟩, ⟨areaIndex (2,8,9),false,(269321/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(315307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[117, 131, 98, 11, 4, 91],⟨areaIndex (2,5,7),false,(251193/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[92, 14, 129, 132, 146, 5],⟨areaIndex (0,2,7),true,(114193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[93, 15, 130, 133, 3, 2],⟨areaIndex (1,2,7),true,(129321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 123, 128, 130, 9, 127, 11],⟨areaIndex (3,4,8),true,(731/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[16, 123, 85, 129, 10, 0, 127],⟨areaIndex (3,4,7),true,(3593/25000)⟩⟩,
   .regular ⟨.polynomial 18,[2, 139, 136],⟨areaIndex (1,2,3),true,(315321/1000000)⟩⟩, .regular ⟨.polynomial 19,[137, 135, 1],⟨areaIndex (2,3,4),true,(8243/25000)⟩⟩,
   .regular ⟨.polynomial 20,[1, 135, 7, 138, 98],⟨areaIndex (1,2,7),true,(5173/40000)⟩⟩, .regular ⟨.polynomial 24,[154, 136, 10, 8, 97],⟨areaIndex (0,2,5),true,(145409/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 143, 140],⟨areaIndex (1,2,3),true,(12613/40000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(12613/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12613/40000)⟩, ⟨areaIndex (1,2,3),true,(12613/40000)⟩, ⟨areaIndex (0,2,5),true,(145409/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(5173/40000)⟩, ⟨areaIndex (2,3,4),true,(8243/25000)⟩, ⟨areaIndex (1,2,3),true,(315321/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(3593/25000)⟩, ⟨areaIndex (3,4,8),true,(731/5000)⟩, ⟨areaIndex (1,2,7),true,(129321/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114193/500000)⟩, ⟨areaIndex (2,5,7),false,(251193/500000)⟩, ⟨areaIndex (1,2,5),true,(315307/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[128, 142, 109, 9, 2, 102],⟨areaIndex (2,5,7),false,(502383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[103, 25, 140, 143, 157, 3],⟨areaIndex (0,2,7),true,(228389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[104, 26, 141, 144, 3, 2],⟨areaIndex (1,2,7),true,(8083/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[2, 134, 139, 141, 7, 138, 9],⟨areaIndex (3,4,8),true,(14621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[27, 134, 96, 140, 8, 0, 138],⟨areaIndex (3,4,7),true,(71863/500000)⟩⟩, .regular ⟨.polynomial 18,[2, 150, 147],⟨areaIndex (1,2,3),true,(4927/15625)⟩⟩,
   .regular ⟨.polynomial 19,[148, 146, 1],⟨areaIndex (2,3,4),true,(164863/500000)⟩⟩, .regular ⟨.polynomial 20,[1, 146, 7, 149, 109],⟨areaIndex (1,2,7),true,(129329/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[165, 147, 21, 8, 108],⟨areaIndex (0,2,5),true,(18177/125000)⟩⟩, .regular ⟨.polynomial 21,[1, 154, 151],⟨areaIndex (1,2,3),true,(315329/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[0],⟨areaIndex (1,2,5),true,(315329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[139, 153, 120, 9, 2, 113],⟨areaIndex (2,5,7),false,(251191/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(251191/500000)⟩, ⟨areaIndex (1,2,5),true,(315329/1000000)⟩, ⟨areaIndex (1,2,3),true,(315329/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(18177/125000)⟩, ⟨areaIndex (1,2,7),true,(129329/1000000)⟩, ⟨areaIndex (2,3,4),true,(164863/500000)⟩,
   ⟨areaIndex (1,2,3),true,(4927/15625)⟩, ⟨areaIndex (3,4,7),true,(71863/500000)⟩, ⟨areaIndex (3,4,8),true,(14621/100000)⟩,
   ⟨areaIndex (1,2,7),true,(8083/62500)⟩, ⟨areaIndex (0,2,7),true,(228389/1000000)⟩, ⟨areaIndex (2,5,7),false,(502383/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[114, 36, 151, 154, 2, 1],⟨areaIndex (1,2,7),true,(12933/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[1, 144, 149, 151, 6, 148, 8],⟨areaIndex (3,4,8),true,(36553/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[37, 144, 106, 150, 7, 0, 148],⟨areaIndex (3,4,7),true,(8983/62500)⟩⟩, .regular ⟨.polynomial 18,[2, 160, 157],⟨areaIndex (1,2,3),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 19,[158, 156, 1],⟨areaIndex (2,3,4),true,(5152/15625)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (1,2,5),true,(31533/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[120, 48, 156, 124, 0, 164],⟨areaIndex (1,5,8),true,(14143/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(14143/100000)⟩, ⟨areaIndex (1,2,5),true,(31533/100000)⟩, ⟨areaIndex (2,3,4),true,(5152/15625)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (3,4,7),true,(8983/62500)⟩, ⟨areaIndex (3,4,8),true,(36553/250000)⟩,
   ⟨areaIndex (1,2,7),true,(12933/100000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(17467/20000)⟩, ⟨areaIndex (0,3,7),true,(5593/20000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(282773/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(31533/100000)⟩, ⟨areaIndex (1,2,7),true,(12933/100000)⟩, ⟨areaIndex (1,5,8),true,(14143/100000)⟩,
   ⟨areaIndex (2,3,4),true,(5152/15625)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state11.contains) = true := by decide +kernel
  intro e he
  exact hb12 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmStage1
