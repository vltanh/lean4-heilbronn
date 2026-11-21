module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((22843/50000),(823467/1000000)), ((85613/500000),(52629/100000)), ((73283/125000),(880137/1000000)), ((596921/1000000),(907/1000)), ((73283/125000),(880137/1000000)), ((633393/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((301573/1000000),(713903/1000000)), ((4201/31250),(68947/125000)), ((27651/100000),(182071/250000)), ((396807/1000000),(791303/1000000)), ((185869/250000),(1)), ((65559/500000),(291099/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(880137/1000000)⟩, ⟨areaIndex (2,3,5),false,(118184681/125000000)⟩, ⟨areaIndex (1,3,5),false,(492037991/500000000)⟩,
   ⟨areaIndex (1,2,4),false,(708911/1000000)⟩, ⟨areaIndex (1,2,3),false,(642982277/1000000000)⟩, ⟨areaIndex (0,3,4),false,(57628409737/125000000000)⟩,
   ⟨areaIndex (0,2,9),false,(85252458873/125000000000)⟩, ⟨areaIndex (0,2,4),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(896987484021/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(817671327549/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(86742958257/100000000000)⟩, ⟨areaIndex (0,1,2),false,(583764814437/1000000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(119863/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(103012515979/1000000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (118184681/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (492037991/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (708911/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (642982277/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (57628409737/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (85252458873/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (896987484021/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (817671327549/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (86742958257/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (583764814437/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (119863/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (103012515979/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation2 : Relation := .fan (0,2,3) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 7 0 2 3 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 5 0 1 3 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 0 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 7 0 1 3 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 3 8 0 2 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 7 8 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,1,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,1,3,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,8,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (1,3,7,8)

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .affine (2,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,3,9) 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨8,0,1,2,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 3 2 4 7 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 7 0 1 3 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,5,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation35 : Relation := .fan (0,2,8) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 3 1 2 5 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 24],⟨areaIndex (0,7,8),false,(13379/50000)⟩⟩, .regular ⟨.polynomial 1,[11, 35, 26],⟨areaIndex (0,1,8),false,(49543/100000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 39, 36],⟨areaIndex (2,3,8),false,(131247/250000)⟩⟩, .regular ⟨.polynomial 3,[43, 37, 40, 39, 11],⟨areaIndex (0,4,8),true,(20799/200000)⟩⟩,
   .regular ⟨.polynomial 4,[48, 25, 45, 31, 10],⟨areaIndex (1,2,3),true,(21463/200000)⟩⟩, .regular ⟨.polynomial 5,[46, 30, 39, 0, 15],⟨areaIndex (2,3,8),true,(234723/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[40, 29, 37, 31, 4],⟨areaIndex (3,8,9),true,(20949/200000)⟩⟩, .regular ⟨.polynomial 7,[44, 20, 3, 24, 6],⟨areaIndex (2,4,8),true,(133113/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 32, 42, 37, 45, 34, 5],⟨areaIndex (0,1,7),true,(94419/500000)⟩⟩, .regular ⟨.polynomial 9,[52, 27, 34, 48, 43, 39, 10],⟨areaIndex (0,1,8),true,(120691/500000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 28, 25, 49, 44, 30, 11],⟨areaIndex (0,4,8),true,(107809/1000000)⟩⟩, .regular ⟨.polynomial 11,[54, 28, 36, 49, 45, 40, 9],⟨areaIndex (2,3,7),true,(25013/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25013/125000)⟩, ⟨areaIndex (0,4,8),true,(107809/1000000)⟩, ⟨areaIndex (0,1,8),true,(120691/500000)⟩,
   ⟨areaIndex (0,1,7),true,(94419/500000)⟩, ⟨areaIndex (2,4,8),true,(133113/1000000)⟩, ⟨areaIndex (3,8,9),true,(20949/200000)⟩,
   ⟨areaIndex (2,3,8),true,(234723/1000000)⟩, ⟨areaIndex (1,2,3),true,(21463/200000)⟩, ⟨areaIndex (0,4,8),true,(20799/200000)⟩,
   ⟨areaIndex (2,3,8),false,(131247/250000)⟩, ⟨areaIndex (0,1,8),false,(49543/100000)⟩, ⟨areaIndex (0,7,8),false,(13379/50000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 46, 45, 6, 51, 27, 19],⟨areaIndex (3,5,8),true,(2699/25000)⟩⟩, .regular ⟨.polynomial 13,[54, 26, 35, 45, 49, 30, 20],⟨areaIndex (3,7,8),true,(96881/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[24, 5, 40],⟨areaIndex (0,3,7),false,(73199/125000)⟩⟩, .regular ⟨.polynomial 15,[25, 5, 49],⟨areaIndex (1,3,8),false,(66631/125000)⟩⟩,
   .regular ⟨.polynomial 16,[50, 47, 9],⟨areaIndex (0,3,9),true,(58149/200000)⟩⟩, .regular ⟨.polynomial 17,[43, 41, 3],⟨areaIndex (1,3,8),true,(282881/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 10, 36],⟨areaIndex (4,5,8),false,(58503/125000)⟩⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [47, 3] ⟨areaIndex (1,2,3),true,(133623/1000000)⟩,
   .regular ⟨.polynomial 20,[0],⟨areaIndex (1,2,5),true,(133623/1000000)⟩⟩, .regular ⟨.polynomial 21,[37],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[32, 4, 56, 12, 32],⟨areaIndex (0,1,8),false,(491549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[33, 5, 57, 13, 67, 31],⟨areaIndex (0,2,8),false,(62291/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(62291/125000)⟩, ⟨areaIndex (0,1,8),false,(491549/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(133623/1000000)⟩, ⟨areaIndex (1,2,3),true,(133623/1000000)⟩, ⟨areaIndex (4,5,8),false,(58503/125000)⟩,
   ⟨areaIndex (1,3,8),true,(282881/1000000)⟩, ⟨areaIndex (0,3,9),true,(58149/200000)⟩, ⟨areaIndex (1,3,8),false,(66631/125000)⟩,
   ⟨areaIndex (0,3,7),false,(73199/125000)⟩, ⟨areaIndex (3,7,8),true,(96881/1000000)⟩, ⟨areaIndex (3,5,8),true,(2699/25000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,4, false⟩,[34, 6, 58, 14, 33, 29],⟨areaIndex (0,4,8),false,(451773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[35, 7, 59, 15, 36, 29],⟨areaIndex (1,2,8),false,(110947/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[36, 8, 60, 16, 67, 6],⟨areaIndex (2,3,8),true,(240649/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[37, 9, 61, 17, 66, 6, 5],⟨areaIndex (2,5,8),false,(234659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[36, 1, 62, 65, 38, 8],⟨areaIndex (1,3,8),false,(246917/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[37, 2, 63, 66, 62, 49, 45],⟨areaIndex (4,5,8),true,(155311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[37, 22, 19, 67, 13, 51, 44],⟨areaIndex (3,8,9),true,(122907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, false⟩,[7, 48, 63, 69, 38, 6],⟨areaIndex (0,4,7),false,(31797/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[8, 49, 64, 70, 15, 53, 1],⟨areaIndex (3,7,9),true,(27097/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,4, false⟩,[1, 46, 65, 22, 1],⟨areaIndex (0,4,8),false,(22497/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[2, 47, 66, 23, 17, 48, 1],⟨areaIndex (3,8,9),true,(807/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 22, 53, 8, 79, 78, 77],⟨areaIndex (0,1,8),true,(17367/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(17367/62500)⟩, ⟨areaIndex (3,8,9),true,(807/6250)⟩, ⟨areaIndex (0,4,8),false,(22497/50000)⟩,
   ⟨areaIndex (3,7,9),true,(27097/200000)⟩, ⟨areaIndex (0,4,7),false,(31797/50000)⟩, ⟨areaIndex (3,8,9),true,(122907/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(155311/1000000)⟩, ⟨areaIndex (1,3,8),false,(246917/500000)⟩, ⟨areaIndex (2,5,8),false,(234659/500000)⟩,
   ⟨areaIndex (2,3,8),true,(240649/1000000)⟩, ⟨areaIndex (1,2,8),false,(110947/200000)⟩, ⟨areaIndex (0,4,8),false,(451773/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[14, 23, 54, 9, 14],⟨areaIndex (2,3,8),false,(13001/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[9, 49, 54, 56, 44, 70, 3],⟨areaIndex (0,4,7),false,(602053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 50, 55, 57, 58, 30],⟨areaIndex (2,4,7),true,(1639/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[11, 51, 56, 58, 39, 20],⟨areaIndex (4,5,7),false,(124813/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 52, 53, 10, 73, 2],⟨areaIndex (0,4,8),false,(81751/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[1, 53, 54, 11, 61, 2],⟨areaIndex (2,4,8),true,(144211/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 28],⟨areaIndex (0,2,3),true,(696731/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 74, 8],⟨areaIndex (0,3,9),true,(3939/12500)⟩⟩,
   .regular ⟨.polynomial 24,[64, 61, 2, 63, 16],⟨areaIndex (2,4,7),true,(166099/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 27, 79, 25, 55],⟨areaIndex (2,3,8),true,(241539/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[37, 63, 84, 70, 45],⟨areaIndex (1,2,7),true,(19591/200000)⟩⟩, .regular ⟨.polynomial 26,[11, 64, 84, 71, 21],⟨areaIndex (0,7,8),true,(46679/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(46679/500000)⟩, ⟨areaIndex (1,2,7),true,(19591/200000)⟩, ⟨areaIndex (2,3,8),true,(241539/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(166099/1000000)⟩, ⟨areaIndex (0,3,9),true,(3939/12500)⟩, ⟨areaIndex (0,2,3),true,(696731/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(144211/1000000)⟩, ⟨areaIndex (0,4,8),false,(81751/200000)⟩, ⟨areaIndex (4,5,7),false,(124813/200000)⟩,
   ⟨areaIndex (2,4,7),true,(1639/10000)⟩, ⟨areaIndex (0,4,7),false,(602053/1000000)⟩, ⟨areaIndex (2,3,8),false,(13001/25000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 27,[3, 82, 61, 5, 65, 84, 33],⟨areaIndex (2,4,8),true,(38347/250000)⟩⟩, .regular ⟨.polynomial 8,[6, 73, 83, 2, 86, 75, 12],⟨areaIndex (0,1,7),true,(192009/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[86, 68, 65, 89, 84, 70, 28],⟨areaIndex (0,4,8),true,(112383/1000000)⟩⟩, .regular ⟨.polynomial 28,[94, 70, 86, 4, 93, 39, 53],⟨areaIndex (0,2,7),true,(46877/500000)⟩⟩,
   .regular ⟨.polynomial 11,[95, 69, 34, 0, 86, 5, 29],⟨areaIndex (2,3,7),true,(20379/100000)⟩⟩, .regular ⟨.polynomial 12,[73, 87, 86, 7, 92, 68, 60],⟨areaIndex (3,5,8),true,(2717/25000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 67, 76, 6, 90, 71, 61],⟨areaIndex (3,7,8),true,(97219/1000000)⟩⟩, .regular ⟨.polynomial 29,[3, 7, 72],⟨areaIndex (0,2,8),true,(17507/62500)⟩⟩,
   .regular ⟨.polynomial 30,[9, 80, 73],⟨areaIndex (1,2,8),true,(56791/200000)⟩⟩, .regular ⟨.polynomial 17,[83, 81, 2],⟨areaIndex (1,3,8),true,(283219/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[36, 76, 4],⟨areaIndex (2,3,8),false,(12983/25000)⟩⟩, .regular ⟨.polynomial 32,[59, 14, 78],⟨areaIndex (4,5,7),false,(310519/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(310519/500000)⟩, ⟨areaIndex (2,3,8),false,(12983/25000)⟩, ⟨areaIndex (1,3,8),true,(283219/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(56791/200000)⟩, ⟨areaIndex (0,2,8),true,(17507/62500)⟩, ⟨areaIndex (3,7,8),true,(97219/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(2717/25000)⟩, ⟨areaIndex (2,3,7),true,(20379/100000)⟩, ⟨areaIndex (0,2,7),true,(46877/500000)⟩,
   ⟨areaIndex (0,4,8),true,(112383/1000000)⟩, ⟨areaIndex (0,1,7),true,(192009/1000000)⟩, ⟨areaIndex (2,4,8),true,(38347/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[0, 73, 72],⟨areaIndex (4,5,8),false,(217519/500000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [4, 33] ⟨areaIndex (1,2,5),true,(30737/200000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 33] ⟨areaIndex (1,2,3),true,(146881/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[73, 5, 97, 27, 73],⟨areaIndex (0,1,8),false,(491211/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[74, 6, 98, 28, 108, 72],⟨areaIndex (0,2,8),false,(248989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,3, false⟩,[75, 7, 99, 29, 75],⟨areaIndex (0,3,8),false,(306339/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[76, 8, 100, 30, 77, 70],⟨areaIndex (1,2,8),false,(69339/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[77, 9, 101, 31, 24, 4],⟨areaIndex (2,3,8),true,(7601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[78, 10, 102, 32, 107, 6, 46],⟨areaIndex (2,5,8),false,(466777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[77, 1, 103, 13, 79, 6],⟨areaIndex (1,3,8),false,(61423/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[77, 21, 19, 14, 26, 91, 84],⟨areaIndex (3,8,9),true,(13171/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 88, 23, 19, 27, 92, 0],⟨areaIndex (3,7,9),true,(141769/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(141769/1000000)⟩, ⟨areaIndex (3,8,9),true,(13171/100000)⟩, ⟨areaIndex (1,3,8),false,(61423/125000)⟩,
   ⟨areaIndex (2,5,8),false,(466777/1000000)⟩, ⟨areaIndex (2,3,8),true,(7601/31250)⟩, ⟨areaIndex (1,2,8),false,(69339/125000)⟩,
   ⟨areaIndex (0,3,8),false,(306339/1000000)⟩, ⟨areaIndex (0,2,8),false,(248989/500000)⟩, ⟨areaIndex (0,1,8),false,(491211/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(146881/1000000)⟩, ⟨areaIndex (1,2,5),true,(30737/200000)⟩, ⟨areaIndex (4,5,8),false,(217519/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[34, 85, 24, 21, 28, 86, 0],⟨areaIndex (3,8,9),true,(68207/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[6, 90, 97, 26, 37, 17],⟨areaIndex (0,7,8),true,(23387/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[5, 86, 91, 93, 82, 109, 8],⟨areaIndex (0,3,7),false,(36379/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[6, 87, 92, 94, 82, 108, 34],⟨areaIndex (0,4,7),false,(296167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 88, 93, 95, 96, 27],⟨areaIndex (2,4,7),true,(2638/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[8, 89, 94, 96, 77, 16],⟨areaIndex (4,5,7),false,(616099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 90, 91, 48, 111, 2],⟨areaIndex (0,4,8),false,(399471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 91, 92, 49, 1],⟨areaIndex (4,5,8),false,(430099/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[97, 25],⟨areaIndex (0,2,3),true,(697069/1000000)⟩⟩, .regular ⟨.polynomial 35,[29, 7, 98],⟨areaIndex (0,2,8),true,(140151/500000)⟩⟩,
   .regular ⟨.polynomial 23,[116, 113, 9],⟨areaIndex (0,3,9),true,(161207/500000)⟩⟩, .regular ⟨.polynomial 5,[2, 25, 117, 20, 93],⟨areaIndex (2,3,8),true,(243343/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(243343/1000000)⟩, ⟨areaIndex (0,3,9),true,(161207/500000)⟩, ⟨areaIndex (0,2,8),true,(140151/500000)⟩,
   ⟨areaIndex (0,2,3),true,(697069/1000000)⟩, ⟨areaIndex (4,5,8),false,(430099/1000000)⟩, ⟨areaIndex (0,4,8),false,(399471/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(616099/1000000)⟩, ⟨areaIndex (2,4,7),true,(2638/15625)⟩, ⟨areaIndex (0,4,7),false,(296167/500000)⟩,
   ⟨areaIndex (0,3,7),false,(36379/62500)⟩, ⟨areaIndex (0,7,8),true,(23387/250000)⟩, ⟨areaIndex (3,8,9),true,(68207/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[34, 101, 32, 108, 83],⟨areaIndex (1,2,7),true,(99319/1000000)⟩⟩, .regular ⟨.polynomial 26,[49, 102, 3, 109, 18],⟨areaIndex (0,7,8),true,(4679/50000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 120, 99, 5, 103, 122, 11],⟨areaIndex (2,4,8),true,(154809/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 111, 121, 2, 5, 113, 28],⟨areaIndex (0,1,7),true,(96407/500000)⟩⟩,
   .regular ⟨.polynomial 28,[131, 107, 123, 3, 130, 35, 90],⟨areaIndex (0,2,7),true,(94231/1000000)⟩⟩, .regular ⟨.polynomial 11,[132, 106, 31, 0, 123, 4, 25],⟨areaIndex (2,3,7),true,(12783/62500)⟩⟩,
   .regular ⟨.polynomial 12,[110, 124, 123, 6, 129, 105, 97],⟨areaIndex (3,5,8),true,(108871/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 104, 113, 5, 127, 108, 98],⟨areaIndex (3,7,8),true,(19457/200000)⟩⟩,
   .regular ⟨.polynomial 14,[102, 4, 118],⟨areaIndex (0,3,7),false,(36351/62500)⟩⟩, .regular ⟨.polynomial 29,[4, 7, 110],⟨areaIndex (0,2,8),true,(280811/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 118, 111],⟨areaIndex (1,2,8),true,(285319/1000000)⟩⟩, .regular ⟨.polynomial 17,[121, 119, 3],⟨areaIndex (1,3,8),true,(56657/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(56657/200000)⟩, ⟨areaIndex (1,2,8),true,(285319/1000000)⟩, ⟨areaIndex (0,2,8),true,(280811/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(36351/62500)⟩, ⟨areaIndex (3,7,8),true,(19457/200000)⟩, ⟨areaIndex (3,5,8),true,(108871/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12783/62500)⟩, ⟨areaIndex (0,2,7),true,(94231/1000000)⟩, ⟨areaIndex (0,1,7),true,(96407/500000)⟩,
   ⟨areaIndex (2,4,8),true,(154809/1000000)⟩, ⟨areaIndex (0,7,8),true,(4679/50000)⟩, ⟨areaIndex (1,2,7),true,(99319/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[74, 114, 5],⟨areaIndex (2,3,8),false,(519129/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 28] ⟨areaIndex (1,2,5),true,(38783/250000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 28] ⟨areaIndex (1,2,3),true,(148269/1000000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[109, 3, 133, 63, 109],⟨areaIndex (0,1,8),false,(98229/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[110, 4, 134, 64, 144, 108],⟨areaIndex (0,2,8),false,(49791/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[111, 5, 135, 65, 112, 105],⟨areaIndex (1,2,8),false,(554707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[112, 6, 136, 66, 21, 3],⟨areaIndex (2,3,8),true,(48709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[113, 7, 137, 67, 142, 5, 81],⟨areaIndex (2,5,8),false,(233273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[112, 1, 138, 10, 114, 5],⟨areaIndex (1,3,8),false,(122641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 122, 19, 16, 22, 126, 32],⟨areaIndex (3,7,9),true,(72033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[30, 119, 20, 55, 23, 120, 0],⟨areaIndex (3,8,9),true,(34677/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[5, 124, 131, 22, 71, 13],⟨areaIndex (0,7,8),true,(46833/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(46833/500000)⟩, ⟨areaIndex (3,8,9),true,(34677/250000)⟩, ⟨areaIndex (3,7,9),true,(72033/500000)⟩,
   ⟨areaIndex (1,3,8),false,(122641/250000)⟩, ⟨areaIndex (2,5,8),false,(233273/500000)⟩, ⟨areaIndex (2,3,8),true,(48709/200000)⟩,
   ⟨areaIndex (1,2,8),false,(554707/1000000)⟩, ⟨areaIndex (0,2,8),false,(49791/100000)⟩, ⟨areaIndex (0,1,8),false,(98229/200000)⟩,
   ⟨areaIndex (1,2,3),true,(148269/1000000)⟩, ⟨areaIndex (1,2,5),true,(38783/250000)⟩, ⟨areaIndex (2,3,8),false,(519129/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[4, 120, 125, 127, 115, 141, 29],⟨areaIndex (0,4,7),false,(29517/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 121, 126, 128, 129, 22],⟨areaIndex (2,4,7),true,(169199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 122, 127, 129, 110, 30],⟨areaIndex (4,5,7),false,(76873/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 123, 124, 81, 144, 2],⟨areaIndex (0,4,8),false,(39773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 124, 125, 82, 1],⟨areaIndex (4,5,8),false,(53623/125000)⟩⟩, .regular ⟨.polynomial 22,[130, 21],⟨areaIndex (0,2,3),true,(139427/200000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 6, 131],⟨areaIndex (0,2,8),true,(280897/1000000)⟩⟩, .regular ⟨.polynomial 23,[149, 146, 8],⟨areaIndex (0,3,9),true,(81177/250000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 20, 150, 17, 126],⟨areaIndex (2,3,8),true,(121783/500000)⟩⟩, .regular ⟨.polynomial 25,[29, 134, 28, 141, 116],⟨areaIndex (1,2,7),true,(19953/200000)⟩⟩,
   .regular ⟨.polynomial 26,[82, 135, 3, 142, 16],⟨areaIndex (0,7,8),true,(93681/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 153, 132, 5, 136, 155, 26],⟨areaIndex (2,4,8),true,(154997/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154997/1000000)⟩, ⟨areaIndex (0,7,8),true,(93681/1000000)⟩, ⟨areaIndex (1,2,7),true,(19953/200000)⟩,
   ⟨areaIndex (2,3,8),true,(121783/500000)⟩, ⟨areaIndex (0,3,9),true,(81177/250000)⟩, ⟨areaIndex (0,2,8),true,(280897/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(139427/200000)⟩, ⟨areaIndex (4,5,8),false,(53623/125000)⟩, ⟨areaIndex (0,4,8),false,(39773/100000)⟩,
   ⟨areaIndex (4,5,7),false,(76873/125000)⟩, ⟨areaIndex (2,4,7),true,(169199/1000000)⟩, ⟨areaIndex (0,4,7),false,(29517/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 8,[6, 144, 154, 2, 5, 146, 23],⟨areaIndex (0,1,7),true,(193083/1000000)⟩⟩, .regular ⟨.polynomial 28,[164, 140, 156, 3, 163, 31, 123],⟨areaIndex (0,2,7),true,(94343/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[165, 139, 26, 0, 156, 4, 22],⟨areaIndex (2,3,7),true,(204717/1000000)⟩⟩, .regular ⟨.polynomial 12,[143, 157, 156, 6, 162, 138, 130],⟨areaIndex (3,5,8),true,(21779/200000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 137, 146, 5, 160, 141, 131],⟨areaIndex (3,7,8),true,(19461/200000)⟩⟩, .regular ⟨.polynomial 14,[135, 4, 151],⟨areaIndex (0,3,7),false,(581347/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 7, 143],⟨areaIndex (0,2,8),true,(4391/15625)⟩⟩, .regular ⟨.polynomial 30,[9, 151, 144],⟨areaIndex (1,2,8),true,(57153/200000)⟩⟩,
   .regular ⟨.polynomial 17,[154, 152, 3],⟨areaIndex (1,3,8),true,(56661/200000)⟩⟩, .regular ⟨.polynomial 31,[107, 147, 5],⟨areaIndex (2,3,8),false,(103821/200000)⟩⟩,
   .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 26] ⟨areaIndex (1,2,5),true,(155439/1000000)⟩, .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 26] ⟨areaIndex (1,2,3),true,(14873/100000)⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(14873/100000)⟩, ⟨areaIndex (1,2,5),true,(155439/1000000)⟩, ⟨areaIndex (2,3,8),false,(103821/200000)⟩,
   ⟨areaIndex (1,3,8),true,(56661/200000)⟩, ⟨areaIndex (1,2,8),true,(57153/200000)⟩, ⟨areaIndex (0,2,8),true,(4391/15625)⟩,
   ⟨areaIndex (0,3,7),false,(581347/1000000)⟩, ⟨areaIndex (3,7,8),true,(19461/200000)⟩, ⟨areaIndex (3,5,8),true,(21779/200000)⟩,
   ⟨areaIndex (2,3,7),true,(204717/1000000)⟩, ⟨areaIndex (0,2,7),true,(94343/1000000)⟩, ⟨areaIndex (0,1,7),true,(193083/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[142, 3, 166, 96, 142],⟨areaIndex (0,1,8),false,(3929/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[143, 4, 167, 97, 177, 141],⟨areaIndex (0,2,8),false,(497889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[144, 5, 168, 98, 145, 138],⟨areaIndex (1,2,8),false,(277353/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[145, 6, 169, 99, 21, 3],⟨areaIndex (2,3,8),true,(15227/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[146, 7, 170, 100, 175, 5, 114],⟨areaIndex (2,5,8),false,(46649/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[145, 1, 171, 10, 147, 5],⟨areaIndex (1,3,8),false,(490311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 155, 19, 16, 22, 159, 31],⟨areaIndex (3,7,9),true,(144941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[30, 152, 20, 88, 23, 153, 0],⟨areaIndex (3,8,9),true,(13939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[5, 157, 164, 22, 104, 13],⟨areaIndex (0,7,8),true,(46851/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[4, 153, 158, 160, 148, 174, 29],⟨areaIndex (0,4,7),false,(589959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 154, 159, 161, 162, 22],⟨areaIndex (2,4,7),true,(169257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 155, 160, 162, 143, 30],⟨areaIndex (4,5,7),false,(61473/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(61473/100000)⟩, ⟨areaIndex (2,4,7),true,(169257/1000000)⟩, ⟨areaIndex (0,4,7),false,(589959/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(46851/500000)⟩, ⟨areaIndex (3,8,9),true,(13939/100000)⟩, ⟨areaIndex (3,7,9),true,(144941/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(490311/1000000)⟩, ⟨areaIndex (2,5,8),false,(46649/100000)⟩, ⟨areaIndex (2,3,8),true,(15227/62500)⟩,
   ⟨areaIndex (1,2,8),false,(277353/500000)⟩, ⟨areaIndex (0,2,8),false,(497889/1000000)⟩, ⟨areaIndex (0,1,8),false,(3929/8000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 156, 157, 114, 177, 2],⟨areaIndex (0,4,8),false,(79477/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 157, 158, 115, 1],⟨areaIndex (4,5,8),false,(42873/100000)⟩⟩,
   .regular ⟨.polynomial 22,[163, 21],⟨areaIndex (0,2,3),true,(139431/200000)⟩⟩, .regular ⟨.polynomial 35,[25, 6, 164],⟨areaIndex (0,2,8),true,(56209/200000)⟩⟩,
   .regular ⟨.polynomial 23,[182, 179, 8],⟨areaIndex (0,3,9),true,(32539/100000)⟩⟩, .regular ⟨.polynomial 5,[2, 20, 183, 17, 159],⟨areaIndex (2,3,8),true,(121819/500000)⟩⟩,
   .regular ⟨.polynomial 25,[29, 167, 28, 174, 149],⟨areaIndex (1,2,7),true,(99897/1000000)⟩⟩, .regular ⟨.polynomial 26,[115, 168, 3, 175, 16],⟨areaIndex (0,7,8),true,(46853/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 186, 165, 5, 169, 188, 26],⟨areaIndex (2,4,8),true,(77541/500000)⟩⟩, .regular ⟨.polynomial 8,[6, 177, 187, 2, 5, 179, 23],⟨areaIndex (0,1,7),true,(38629/200000)⟩⟩,
   .regular ⟨.polynomial 28,[197, 173, 189, 3, 196, 31, 156],⟨areaIndex (0,2,7),true,(94373/1000000)⟩⟩, .regular ⟨.polynomial 11,[198, 172, 26, 0, 189, 4, 22],⟨areaIndex (2,3,7),true,(51193/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(51193/250000)⟩, ⟨areaIndex (0,2,7),true,(94373/1000000)⟩, ⟨areaIndex (0,1,7),true,(38629/200000)⟩,
   ⟨areaIndex (2,4,8),true,(77541/500000)⟩, ⟨areaIndex (0,7,8),true,(46853/500000)⟩, ⟨areaIndex (1,2,7),true,(99897/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(121819/500000)⟩, ⟨areaIndex (0,3,9),true,(32539/100000)⟩, ⟨areaIndex (0,2,8),true,(56209/200000)⟩,
   ⟨areaIndex (0,2,3),true,(139431/200000)⟩, ⟨areaIndex (4,5,8),false,(42873/100000)⟩, ⟨areaIndex (0,4,8),false,(79477/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[176, 190, 189, 6, 195, 171, 163],⟨areaIndex (3,5,8),true,(54451/500000)⟩⟩, .regular ⟨.polynomial 13,[10, 170, 179, 5, 193, 174, 164],⟨areaIndex (3,7,8),true,(97311/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[168, 4, 184],⟨areaIndex (0,3,7),false,(116257/200000)⟩⟩, .regular ⟨.polynomial 29,[4, 7, 176],⟨areaIndex (0,2,8),true,(281079/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 184, 177],⟨areaIndex (1,2,8),true,(285897/1000000)⟩⟩, .regular ⟨.polynomial 17,[187, 185, 3],⟨areaIndex (1,3,8),true,(283311/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[140, 180, 5],⟨areaIndex (2,3,8),false,(259549/500000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 26] ⟨areaIndex (1,2,5),true,(155527/1000000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 26] ⟨areaIndex (1,2,3),true,(14887/100000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[175, 3, 199, 129, 175],⟨areaIndex (0,1,8),false,(491119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[176, 4, 200, 130, 210, 174],⟨areaIndex (0,2,8),false,(497883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[177, 5, 201, 131, 20, 2],⟨areaIndex (2,3,8),true,(121829/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(121829/500000)⟩, ⟨areaIndex (0,2,8),false,(497883/1000000)⟩, ⟨areaIndex (0,1,8),false,(491119/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(14887/100000)⟩, ⟨areaIndex (1,2,5),true,(155527/1000000)⟩, ⟨areaIndex (2,3,8),false,(259549/500000)⟩,
   ⟨areaIndex (1,3,8),true,(283311/1000000)⟩, ⟨areaIndex (1,2,8),true,(285897/1000000)⟩, ⟨areaIndex (0,2,8),true,(281079/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(116257/200000)⟩, ⟨areaIndex (3,7,8),true,(97311/1000000)⟩, ⟨areaIndex (3,5,8),true,(54451/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[178, 6, 202, 132, 207, 4, 146],⟨areaIndex (2,5,8),false,(233237/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[177, 1, 203, 9, 179, 4],⟨areaIndex (1,3,8),false,(490243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 187, 18, 15, 21, 191, 30],⟨areaIndex (3,7,9),true,(145201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 184, 19, 120, 22, 185, 0],⟨areaIndex (3,8,9),true,(139577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[37, 189, 196, 21, 136, 12],⟨areaIndex (0,7,8),true,(93711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[4, 185, 190, 192, 180, 206, 28],⟨areaIndex (0,4,7),false,(14747/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 186, 191, 193, 194, 21],⟨areaIndex (2,4,7),true,(169279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 187, 192, 194, 175, 29],⟨areaIndex (4,5,7),false,(61467/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 188, 189, 146, 209, 2],⟨areaIndex (0,4,8),false,(397311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 189, 190, 147, 1],⟨areaIndex (4,5,8),false,(42867/100000)⟩⟩,
   .regular ⟨.polynomial 22,[195, 20],⟨areaIndex (0,2,3),true,(697161/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 6, 196],⟨areaIndex (0,2,8),true,(70271/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(70271/250000)⟩, ⟨areaIndex (0,2,3),true,(697161/1000000)⟩, ⟨areaIndex (4,5,8),false,(42867/100000)⟩,
   ⟨areaIndex (0,4,8),false,(397311/1000000)⟩, ⟨areaIndex (4,5,7),false,(61467/100000)⟩, ⟨areaIndex (2,4,7),true,(169279/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(14747/25000)⟩, ⟨areaIndex (0,7,8),true,(93711/1000000)⟩, ⟨areaIndex (3,8,9),true,(139577/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(145201/1000000)⟩, ⟨areaIndex (1,3,8),false,(490243/1000000)⟩, ⟨areaIndex (2,5,8),false,(233237/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 23,[214, 211, 8],⟨areaIndex (0,3,9),true,(325577/1000000)⟩⟩, .regular ⟨.polynomial 5,[2, 19, 215, 16, 191],⟨areaIndex (2,3,8),true,(12183/50000)⟩⟩,
   .regular ⟨.polynomial 25,[28, 199, 27, 206, 181],⟨areaIndex (1,2,7),true,(99929/1000000)⟩⟩, .regular ⟨.polynomial 26,[147, 200, 3, 207, 48],⟨areaIndex (0,7,8),true,(5857/62500)⟩⟩,
   .regular ⟨.polynomial 27,[9, 218, 197, 5, 201, 220, 25],⟨areaIndex (2,4,8),true,(155103/1000000)⟩⟩, .regular ⟨.polynomial 8,[6, 209, 219, 2, 5, 211, 22],⟨areaIndex (0,1,7),true,(96581/500000)⟩⟩,
   .regular ⟨.polynomial 28,[229, 205, 221, 3, 228, 30, 188],⟨areaIndex (0,2,7),true,(47191/500000)⟩⟩, .regular ⟨.polynomial 11,[230, 204, 25, 0, 221, 4, 21],⟨areaIndex (2,3,7),true,(204787/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[208, 222, 221, 6, 227, 203, 195],⟨areaIndex (3,5,8),true,(21781/200000)⟩⟩, .regular ⟨.polynomial 13,[10, 202, 211, 5, 225, 206, 196],⟨areaIndex (3,7,8),true,(3041/31250)⟩⟩,
   .regular ⟨.polynomial 14,[200, 4, 216],⟨areaIndex (0,3,7),false,(145317/250000)⟩⟩, .regular ⟨.polynomial 29,[4, 7, 208],⟨areaIndex (0,2,8),true,(140547/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(140547/500000)⟩, ⟨areaIndex (0,3,7),false,(145317/250000)⟩, ⟨areaIndex (3,7,8),true,(3041/31250)⟩,
   ⟨areaIndex (3,5,8),true,(21781/200000)⟩, ⟨areaIndex (2,3,7),true,(204787/1000000)⟩, ⟨areaIndex (0,2,7),true,(47191/500000)⟩,
   ⟨areaIndex (0,1,7),true,(96581/500000)⟩, ⟨areaIndex (2,4,8),true,(155103/1000000)⟩, ⟨areaIndex (0,7,8),true,(5857/62500)⟩,
   ⟨areaIndex (1,2,7),true,(99929/1000000)⟩, ⟨areaIndex (2,3,8),true,(12183/50000)⟩, ⟨areaIndex (0,3,9),true,(325577/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 30,[9, 216, 209],⟨areaIndex (1,2,8),true,(285929/1000000)⟩⟩, .regular ⟨.polynomial 17,[219, 217, 3],⟨areaIndex (1,3,8),true,(17707/62500)⟩⟩,
   .regular ⟨.polynomial 31,[172, 212, 5],⟨areaIndex (2,3,8),false,(103819/200000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [2, 26] ⟨areaIndex (1,2,5),true,(155549/1000000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 26] ⟨areaIndex (1,2,3),true,(29781/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[207, 3, 231, 161, 241, 205],⟨areaIndex (0,2,8),false,(248941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[208, 4, 232, 162, 209, 202],⟨areaIndex (1,2,8),false,(110941/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[209, 5, 233, 163, 20, 2],⟨areaIndex (2,3,8),true,(48733/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[210, 6, 234, 164, 239, 4, 178],⟨areaIndex (2,5,8),false,(46647/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[209, 1, 235, 9, 211, 4],⟨areaIndex (1,3,8),false,(19609/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 219, 18, 15, 21, 223, 30],⟨areaIndex (3,7,9),true,(18159/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[29, 216, 19, 152, 22, 217, 0],⟨areaIndex (3,8,9),true,(69813/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(69813/500000)⟩, ⟨areaIndex (3,7,9),true,(18159/125000)⟩, ⟨areaIndex (1,3,8),false,(19609/40000)⟩,
   ⟨areaIndex (2,5,8),false,(46647/100000)⟩, ⟨areaIndex (2,3,8),true,(48733/200000)⟩, ⟨areaIndex (1,2,8),false,(110941/200000)⟩,
   ⟨areaIndex (0,2,8),false,(248941/500000)⟩, ⟨areaIndex (1,2,3),true,(29781/200000)⟩, ⟨areaIndex (1,2,5),true,(155549/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(103819/200000)⟩, ⟨areaIndex (1,3,8),true,(17707/62500)⟩, ⟨areaIndex (1,2,8),true,(285929/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[5, 221, 228, 21, 168, 12],⟨areaIndex (0,7,8),true,(46857/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[4, 217, 222, 224, 212, 238, 28],⟨areaIndex (0,4,7),false,(589863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[5, 218, 223, 225, 226, 21],⟨areaIndex (2,4,7),true,(33857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[6, 219, 224, 226, 207, 29],⟨areaIndex (4,5,7),false,(9604/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 220, 221, 178, 241, 2],⟨areaIndex (0,4,8),false,(79459/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,5, true⟩,[1, 221, 222, 179, 1],⟨areaIndex (4,5,8),false,(26791/62500)⟩⟩,
   .regular ⟨.polynomial 22,[227, 20],⟨areaIndex (0,2,3),true,(348581/500000)⟩⟩, .regular ⟨.polynomial 35,[24, 6, 228],⟨areaIndex (0,2,8),true,(35137/125000)⟩⟩,
   .regular ⟨.polynomial 23,[246, 243, 8],⟨areaIndex (0,3,9),true,(162813/500000)⟩⟩, .regular ⟨.polynomial 25,[27, 230, 26, 237, 212],⟨areaIndex (1,2,7),true,(49969/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 248, 227, 3, 231, 250, 23],⟨areaIndex (2,4,8),true,(38777/250000)⟩⟩, .regular ⟨.polynomial 8,[4, 239, 249, 1, 3, 241, 20],⟨areaIndex (0,1,7),true,(193167/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(193167/1000000)⟩, ⟨areaIndex (2,4,8),true,(38777/250000)⟩, ⟨areaIndex (1,2,7),true,(49969/500000)⟩,
   ⟨areaIndex (0,3,9),true,(162813/500000)⟩, ⟨areaIndex (0,2,8),true,(35137/125000)⟩, ⟨areaIndex (0,2,3),true,(348581/500000)⟩,
   ⟨areaIndex (4,5,8),false,(26791/62500)⟩, ⟨areaIndex (0,4,8),false,(79459/200000)⟩, ⟨areaIndex (4,5,7),false,(9604/15625)⟩,
   ⟨areaIndex (2,4,7),true,(33857/200000)⟩, ⟨areaIndex (0,4,7),false,(589863/1000000)⟩, ⟨areaIndex (0,7,8),true,(46857/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[259, 235, 251, 2, 258, 28, 218],⟨areaIndex (0,2,7),true,(5899/62500)⟩⟩, .regular ⟨.polynomial 13,[6, 230, 239, 12, 253, 234, 224],⟨areaIndex (3,7,8),true,(97313/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 13, 235],⟨areaIndex (0,2,8),true,(140549/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 243, 236],⟨areaIndex (1,2,8),true,(142969/500000)⟩⟩,
   .regular ⟨.polynomial 17,[246, 244, 2],⟨areaIndex (1,3,8),true,(283313/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [1, 20] ⟨areaIndex (1,2,5),true,(31111/200000)⟩,
   .support 19 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [2, 20] ⟨areaIndex (1,2,3),true,(29783/200000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[233, 2, 257, 187, 233],⟨areaIndex (0,1,8),false,(491117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[234, 3, 258, 188, 268, 232],⟨areaIndex (0,2,8),false,(497881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,3, false⟩,[235, 4, 259, 189, 14, 2],⟨areaIndex (2,3,8),true,(243667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[236, 5, 260, 190, 265, 4, 204],⟨areaIndex (2,5,8),false,(116617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 244, 22, 10, 14, 248, 23],⟨areaIndex (3,7,9),true,(145291/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(145291/1000000)⟩, ⟨areaIndex (2,5,8),false,(116617/250000)⟩, ⟨areaIndex (2,3,8),true,(243667/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(497881/1000000)⟩, ⟨areaIndex (0,1,8),false,(491117/1000000)⟩, ⟨areaIndex (1,2,3),true,(29783/200000)⟩,
   ⟨areaIndex (1,2,5),true,(31111/200000)⟩, ⟨areaIndex (1,3,8),true,(283313/1000000)⟩, ⟨areaIndex (1,2,8),true,(142969/500000)⟩,
   ⟨areaIndex (0,2,8),true,(140549/500000)⟩, ⟨areaIndex (3,7,8),true,(97313/1000000)⟩, ⟨areaIndex (0,2,7),true,(5899/62500)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[22, 241, 23, 177, 15, 242, 0],⟨areaIndex (3,8,9),true,(139639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,8, true⟩,[30, 246, 253, 15, 193, 10],⟨areaIndex (0,7,8),true,(18743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[3, 242, 247, 249, 237, 263, 21],⟨areaIndex (0,4,7),false,(294929/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[4, 243, 248, 250, 251, 16],⟨areaIndex (2,4,7),true,(169287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[5, 244, 249, 251, 232, 22],⟨areaIndex (4,5,7),false,(153663/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,4, false⟩,[0, 245, 246, 203, 266, 2],⟨areaIndex (0,4,8),false,(39729/100000)⟩⟩,
   .regular ⟨.polynomial 22,[251, 16],⟨areaIndex (0,2,3),true,(697163/1000000)⟩⟩, .regular ⟨.polynomial 23,[269, 266, 6],⟨areaIndex (0,3,9),true,(325639/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[20, 253, 19, 260, 235],⟨areaIndex (1,2,7),true,(99941/1000000)⟩⟩, .regular ⟨.polynomial 11,[280, 254, 16, 20, 271, 0, 13],⟨areaIndex (2,3,7),true,(204791/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 262, 255],⟨areaIndex (1,2,8),true,(285941/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [0, 12] ⟨areaIndex (1,2,5),true,(155557/1000000)⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(155557/1000000)⟩, ⟨areaIndex (1,2,8),true,(285941/1000000)⟩, ⟨areaIndex (2,3,7),true,(204791/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99941/1000000)⟩, ⟨areaIndex (0,3,9),true,(325639/1000000)⟩, ⟨areaIndex (0,2,3),true,(697163/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(39729/100000)⟩, ⟨areaIndex (4,5,7),false,(153663/250000)⟩, ⟨areaIndex (2,4,7),true,(169287/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(294929/500000)⟩, ⟨areaIndex (0,7,8),true,(18743/200000)⟩, ⟨areaIndex (3,8,9),true,(139639/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[15, 257, 10, 23, 4, 261, 11],⟨areaIndex (3,7,9),true,(9081/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[10, 254, 11, 190, 5, 255, 0],⟨areaIndex (3,8,9),true,(69821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[15, 254, 259, 261, 249, 275, 8],⟨areaIndex (0,4,7),false,(589857/1000000)⟩⟩, .regular ⟨.polynomial 23,[277, 274, 1],⟨areaIndex (0,3,9),true,(162821/500000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 278, 262, 287, 5, 279, 252],⟨areaIndex (1,5,8),true,(261637/1000000)⟩⟩, .regular ⟨.polynomial 28,[288, 264, 280, 8, 287, 7, 247],⟨areaIndex (0,2,7),true,(18877/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[21, 263, 16, 0, 2, 267, 4],⟨areaIndex (3,7,9),true,(145297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[4, 260, 17, 196, 3, 261, 0],⟨areaIndex (3,8,9),true,(139643/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[282, 279, 0],⟨areaIndex (0,3,9),true,(325643/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(325643/1000000)⟩, ⟨areaIndex (3,8,9),true,(139643/1000000)⟩, ⟨areaIndex (3,7,9),true,(145297/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(18877/200000)⟩, ⟨areaIndex (1,5,8),true,(261637/1000000)⟩, ⟨areaIndex (0,3,9),true,(162821/500000)⟩,
   ⟨areaIndex (0,4,7),false,(589857/1000000)⟩, ⟨areaIndex (3,8,9),true,(69821/500000)⟩, ⟨areaIndex (3,7,9),true,(9081/62500)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(697163/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(325643/1000000)⟩, ⟨areaIndex (1,2,4),false,(708911/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(99941/1000000)⟩, ⟨areaIndex (1,2,8),true,(285941/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(261637/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(243667/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,7),true,(169287/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmppmStage1
