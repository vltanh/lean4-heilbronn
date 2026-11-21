module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_FH/rpmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((15157/125000),(617111/1000000)), ((13229/125000),(135003/250000)), ((268859/500000),(54463/62500)), ((416029/1000000),(168383/200000)), ((268859/500000),(54463/62500)), ((100829/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((44907/200000),(194821/250000)), ((143689/500000),(696831/1000000)), ((123299/1000000),(72009/125000)), ((17051/31250),(89343/100000)), ((89047/125000),(1)), ((60639/500000),(8659/31250))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (5,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(51843022921/62500000000)⟩, ⟨areaIndex (3,5,9),false,(19152651001/25000000000)⟩, ⟨areaIndex (3,4,5),false,(4473749901/7812500000)⟩,
   ⟨areaIndex (2,4,5),false,(54463/62500)⟩, ⟨areaIndex (1,2,4),false,(95697/125000)⟩, ⟨areaIndex (0,4,9),false,(219683042551/250000000000)⟩,
   ⟨areaIndex (0,3,4),false,(360119625993/500000000000)⟩, ⟨areaIndex (0,2,4),false,(54463/62500)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(3338750099/7812500000)⟩, ⟨areaIndex (2,3,4),true,(8037/62500)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(268859/500000)⟩, ⟨areaIndex (0,2,3),true,(139880374007/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (51843022921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (19152651001/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (4473749901/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (54463/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (95697/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (219683042551/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (360119625993/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (54463/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (3338750099/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (8037/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (268859/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (139880374007/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (4,5,9) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨4,2,5,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 5 7 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 2 4 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 8 9 2 4 5 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (2,4,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,4,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,7,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (4,7,8,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (3,4,5) 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (3,5,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (3,8,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (4,8,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .plucker ⟨2,0,4,5,9⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨5,0,2,4,7⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨5,0,3,4,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 2 7 3 4 5 9

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 2 4 7 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (4,5,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 2 4 7 9

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 7 8 0 2 3 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 7 9 0 2 3 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 25, 14],⟨areaIndex (2,4,8),false,(21419/31250)⟩⟩, .regular ⟨.polynomial 1,[1, 15, 10],⟨areaIndex (4,8,9),false,(643489/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 16, 13],⟨areaIndex (5,8,9),false,(457489/1000000)⟩⟩, .regular ⟨.polynomial 2,[36, 29, 35, 31, 7],⟨areaIndex (2,5,9),true,(47801/500000)⟩⟩,
   .regular ⟨.polynomial 3,[31, 17, 30, 19, 7],⟨areaIndex (4,7,9),true,(51921/500000)⟩⟩, .regular ⟨.polynomial 4,[35, 19, 33, 25, 7],⟨areaIndex (2,5,8),true,(36423/200000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 19, 25, 20, 8],⟨areaIndex (5,8,9),true,(7901/50000)⟩⟩, .regular ⟨.polynomial 6,[27, 18, 23, 21, 4],⟨areaIndex (3,4,8),true,(14179/125000)⟩⟩,
   .regular ⟨.polynomial 7,[37, 21, 4, 30, 9],⟨areaIndex (2,4,9),true,(23963/250000)⟩⟩, .regular ⟨.polynomial 8,[19, 0, 17, 37, 2, 36, 8],⟨areaIndex (5,7,9),true,(32153/250000)⟩⟩,
   .regular ⟨.polynomial 9,[38, 18, 6, 22, 1, 20, 10],⟨areaIndex (2,7,8),true,(49637/500000)⟩⟩, .regular ⟨.polynomial 10,[39, 19, 26, 35, 38, 4, 9],⟨areaIndex (2,5,7),true,(8173/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(8173/50000)⟩, ⟨areaIndex (2,7,8),true,(49637/500000)⟩, ⟨areaIndex (5,7,9),true,(32153/250000)⟩,
   ⟨areaIndex (2,4,9),true,(23963/250000)⟩, ⟨areaIndex (3,4,8),true,(14179/125000)⟩, ⟨areaIndex (5,8,9),true,(7901/50000)⟩,
   ⟨areaIndex (2,5,8),true,(36423/200000)⟩, ⟨areaIndex (4,7,9),true,(51921/500000)⟩, ⟨areaIndex (2,5,9),true,(47801/500000)⟩,
   ⟨areaIndex (5,8,9),false,(457489/1000000)⟩, ⟨areaIndex (4,8,9),false,(643489/1000000)⟩, ⟨areaIndex (2,4,8),false,(21419/31250)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[15, 6, 26],⟨areaIndex (2,4,8),false,(596293/1000000)⟩⟩, .regular ⟨.polynomial 12,[5, 33, 27],⟨areaIndex (3,4,5),true,(37429/125000)⟩⟩,
   .regular ⟨.polynomial 13,[35, 31, 4],⟨areaIndex (3,5,9),true,(78653/250000)⟩⟩, .regular ⟨.polynomial 14,[27, 10, 23],⟨areaIndex (4,8,9),true,(144921/500000)⟩⟩,
   .regular ⟨.polynomial 15,[53],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(87571/125000)⟩⟩,
   .regular ⟨.polynomial 17,[46],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[25, 42, 55, 57, 58, 48, 10],⟨areaIndex (2,7,9),true,(11671/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[23, 35, 8, 47, 11, 33],⟨areaIndex (4,7,9),true,(20951/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,5, true⟩,[8, 33, 10, 48, 4, 58, 55],⟨areaIndex (0,5,7),true,(6119/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[9, 34, 11, 49, 51, 44, 38],⟨areaIndex (3,7,9),true,(122009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[25, 37, 43, 15, 4, 5],⟨areaIndex (2,3,8),false,(65339/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(65339/125000)⟩, ⟨areaIndex (3,7,9),true,(122009/1000000)⟩, ⟨areaIndex (0,5,7),true,(6119/40000)⟩,
   ⟨areaIndex (4,7,9),true,(20951/200000)⟩, ⟨areaIndex (2,7,9),true,(11671/125000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(87571/125000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(144921/500000)⟩,
   ⟨areaIndex (3,5,9),true,(78653/250000)⟩, ⟨areaIndex (3,4,5),true,(37429/125000)⟩, ⟨areaIndex (2,4,8),false,(596293/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[26, 38, 44, 16, 55, 27],⟨areaIndex (2,4,8),false,(567481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[27, 39, 45, 17, 47, 25],⟨areaIndex (4,8,9),false,(272479/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[28, 40, 46, 18, 11, 39],⟨areaIndex (5,8,9),true,(40951/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,3,4, false⟩,[27, 0, 11, 41, 13, 49],⟨areaIndex (3,4,8),true,(23011/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[28, 1, 12, 42, 28],⟨areaIndex (5,8,9),false,(446647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[3, 37, 8, 41, 57, 23, 25],⟨areaIndex (2,5,7),true,(214351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,5,9, false⟩,[4, 38, 9, 42, 43, 3],⟨areaIndex (5,7,9),true,(74961/500000)⟩⟩, .regular ⟨.polynomial 18,[20, 41],⟨areaIndex (2,4,5),true,(174781/250000)⟩⟩,
   .regular ⟨.polynomial 19,[70, 10, 53],⟨areaIndex (0,3,5),true,(13559/40000)⟩⟩, .regular ⟨.polynomial 20,[5, 53, 47],⟨areaIndex (3,4,5),true,(60211/200000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 11, 3],⟨areaIndex (3,5,9),true,(364931/1000000)⟩⟩, .regular ⟨.polynomial 22,[53, 12, 43],⟨areaIndex (3,8,9),true,(308009/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(308009/1000000)⟩, ⟨areaIndex (3,5,9),true,(364931/1000000)⟩, ⟨areaIndex (3,4,5),true,(60211/200000)⟩,
   ⟨areaIndex (0,3,5),true,(13559/40000)⟩, ⟨areaIndex (2,4,5),true,(174781/250000)⟩, ⟨areaIndex (5,7,9),true,(74961/500000)⟩,
   ⟨areaIndex (2,5,7),true,(214351/1000000)⟩, ⟨areaIndex (5,8,9),false,(446647/1000000)⟩, ⟨areaIndex (3,4,8),true,(23011/200000)⟩,
   ⟨areaIndex (5,8,9),true,(40951/250000)⟩, ⟨areaIndex (4,8,9),false,(272479/500000)⟩, ⟨areaIndex (2,4,8),false,(567481/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[48, 15, 44],⟨areaIndex (4,8,9),true,(58151/200000)⟩⟩, .regular ⟨.polynomial 24,[20, 28, 76, 5, 44],⟨areaIndex (2,5,9),true,(52651/500000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 0, 67, 6, 20],⟨areaIndex (2,4,9),true,(14017/125000)⟩⟩, .regular ⟨.polynomial 3,[66, 52, 0, 54, 42],⟨areaIndex (4,7,9),true,(109969/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 55, 77, 10, 43],⟨areaIndex (0,5,7),true,(39489/250000)⟩⟩, .regular ⟨.polynomial 27,[24, 54, 78, 3, 44],⟨areaIndex (0,5,9),true,(255913/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 56, 79, 62, 44],⟨areaIndex (0,5,8),true,(50181/500000)⟩⟩, .regular ⟨.polynomial 4,[73, 57, 11, 63, 45],⟨areaIndex (2,5,8),true,(182947/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[64, 57, 9, 58, 46],⟨areaIndex (5,8,9),true,(21497/125000)⟩⟩, .regular ⟨.polynomial 6,[65, 8, 9, 59, 16],⟨areaIndex (3,4,8),true,(124673/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 59, 4, 7, 51],⟨areaIndex (2,5,9),true,(53053/500000)⟩⟩, .regular ⟨.polynomial 8,[57, 8, 55, 15, 2, 74, 22],⟨areaIndex (5,7,9),true,(80567/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(80567/500000)⟩, ⟨areaIndex (2,5,9),true,(53053/500000)⟩, ⟨areaIndex (3,4,8),true,(124673/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(21497/125000)⟩, ⟨areaIndex (2,5,8),true,(182947/1000000)⟩, ⟨areaIndex (0,5,8),true,(50181/500000)⟩,
   ⟨areaIndex (0,5,9),true,(255913/1000000)⟩, ⟨areaIndex (0,5,7),true,(39489/250000)⟩, ⟨areaIndex (4,7,9),true,(109969/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(14017/125000)⟩, ⟨areaIndex (2,5,9),true,(52651/500000)⟩, ⟨areaIndex (4,8,9),true,(58151/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[14, 28, 13, 75, 70, 18, 48],⟨areaIndex (2,3,7),true,(49417/500000)⟩⟩, .regular ⟨.polynomial 9,[17, 57, 2, 61, 10, 59, 49],⟨areaIndex (2,7,8),true,(25713/250000)⟩⟩,
   .regular ⟨.polynomial 31,[88, 9, 71],⟨areaIndex (0,3,5),true,(85989/250000)⟩⟩, .regular ⟨.polynomial 32,[86, 8, 65],⟨areaIndex (0,4,5),true,(143181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[79, 2, 64],⟨areaIndex (2,4,8),true,(72213/250000)⟩⟩, .regular ⟨.polynomial 12,[7, 73, 67],⟨areaIndex (3,4,5),true,(310673/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[75, 31, 6],⟨areaIndex (3,5,9),true,(376143/1000000)⟩⟩, .regular ⟨.polynomial 14,[67, 15, 63],⟨areaIndex (4,8,9),true,(295969/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(143181/500000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(689327/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[26],⟨areaIndex (2,3,4),false,(75219/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[65, 82, 95, 97, 98, 88, 20],⟨areaIndex (2,7,9),true,(9547/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(9547/100000)⟩, ⟨areaIndex (2,3,4),false,(75219/250000)⟩, ⟨areaIndex (2,3,5),false,(689327/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(143181/500000)⟩, ⟨areaIndex (4,8,9),true,(295969/1000000)⟩, ⟨areaIndex (3,5,9),true,(376143/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(310673/1000000)⟩, ⟨areaIndex (2,4,8),true,(72213/250000)⟩, ⟨areaIndex (0,4,5),true,(143181/500000)⟩,
   ⟨areaIndex (0,3,5),true,(85989/250000)⟩, ⟨areaIndex (2,7,8),true,(25713/250000)⟩, ⟨areaIndex (2,3,7),true,(49417/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[36, 78, 10, 11, 3, 9, 17],⟨areaIndex (0,5,7),true,(36277/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[36, 73, 11, 88, 90, 83, 25],⟨areaIndex (3,7,9),true,(32059/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[64, 76, 82, 16, 11, 10],⟨areaIndex (0,5,8),true,(102367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[65, 77, 83, 17, 4, 5],⟨areaIndex (2,3,8),false,(51429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[66, 78, 84, 18, 9, 77],⟨areaIndex (5,8,9),true,(173797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[65, 0, 9, 79, 65],⟨areaIndex (5,8,9),false,(11013/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[40, 74, 26, 78, 34, 22, 19],⟨areaIndex (2,5,7),true,(222813/1000000)⟩⟩, .regular ⟨.polynomial 18,[17, 77],⟨areaIndex (2,4,5),true,(351351/500000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 7, 89],⟨areaIndex (0,3,5),true,(73477/200000)⟩⟩, .regular ⟨.polynomial 34,[104, 6, 83],⟨areaIndex (0,4,5),true,(288367/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[91, 8, 22],⟨areaIndex (3,5,9),true,(38237/100000)⟩⟩, .regular ⟨.polynomial 22,[89, 9, 79],⟨areaIndex (3,8,9),true,(78559/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(78559/250000)⟩, ⟨areaIndex (3,5,9),true,(38237/100000)⟩, ⟨areaIndex (0,4,5),true,(288367/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(73477/200000)⟩, ⟨areaIndex (2,4,5),true,(351351/500000)⟩, ⟨areaIndex (2,5,7),true,(222813/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(11013/25000)⟩, ⟨areaIndex (5,8,9),true,(173797/1000000)⟩, ⟨areaIndex (2,3,8),false,(51429/100000)⟩,
   ⟨areaIndex (0,5,8),true,(102367/1000000)⟩, ⟨areaIndex (3,7,9),true,(32059/250000)⟩, ⟨areaIndex (0,5,7),true,(36277/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 24,[15, 33, 111, 4, 79],⟨areaIndex (2,5,9),true,(22369/200000)⟩⟩, .regular ⟨.polynomial 25,[104, 0, 102, 5, 15],⟨areaIndex (2,4,9),true,(28917/250000)⟩⟩,
   .regular ⟨.polynomial 3,[101, 87, 0, 89, 77],⟨areaIndex (4,7,9),true,(111099/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 89, 5, 95, 77],⟨areaIndex (0,5,8),true,(106497/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[106, 90, 8, 96, 78],⟨areaIndex (2,5,8),true,(22941/125000)⟩⟩, .regular ⟨.polynomial 5,[97, 90, 6, 91, 79],⟨areaIndex (5,8,9),true,(21851/125000)⟩⟩,
   .regular ⟨.polynomial 6,[98, 22, 6, 92, 12],⟨areaIndex (3,4,8),true,(64411/500000)⟩⟩, .regular ⟨.polynomial 8,[89, 5, 87, 11, 1, 106, 54],⟨areaIndex (5,7,9),true,(40691/250000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 20, 9, 107, 102, 13, 80],⟨areaIndex (2,3,7),true,(12951/125000)⟩⟩, .regular ⟨.polynomial 35,[108, 101, 31, 27, 28, 102, 23],⟨areaIndex (4,7,8),true,(97871/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 90, 9, 0, 8, 92, 82],⟨areaIndex (2,7,8),true,(104949/1000000)⟩⟩, .regular ⟨.polynomial 32,[118, 7, 97],⟨areaIndex (0,4,5),true,(292497/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(292497/1000000)⟩, ⟨areaIndex (2,7,8),true,(104949/1000000)⟩, ⟨areaIndex (4,7,8),true,(97871/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(12951/125000)⟩, ⟨areaIndex (5,7,9),true,(40691/250000)⟩, ⟨areaIndex (3,4,8),true,(64411/500000)⟩,
   ⟨areaIndex (5,8,9),true,(21851/125000)⟩, ⟨areaIndex (2,5,8),true,(22941/125000)⟩, ⟨areaIndex (0,5,8),true,(106497/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(111099/1000000)⟩, ⟨areaIndex (2,4,9),true,(28917/250000)⟩, ⟨areaIndex (2,5,9),true,(22369/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 33,[111, 1, 2],⟨areaIndex (2,4,8),true,(14791/50000)⟩⟩, .regular ⟨.polynomial 12,[6, 105, 99],⟨areaIndex (3,4,5),true,(157411/500000)⟩⟩,
   .regular ⟨.polynomial 13,[107, 24, 6],⟨areaIndex (3,5,9),true,(48/125)⟩⟩, .regular ⟨.polynomial 36,[101, 5, 97],⟨areaIndex (4,5,7),true,(283871/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 13, 96],⟨areaIndex (4,8,9),true,(30197/100000)⟩⟩, .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(292497/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,5),false,(342589/500000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(148649/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[98, 115, 128, 130, 131, 121, 18],⟨areaIndex (2,7,9),true,(47963/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[29, 111, 10, 12, 3, 24, 17],⟨areaIndex (0,5,7),true,(19337/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[97, 6, 27, 121, 20, 107],⟨areaIndex (4,7,9),true,(55873/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[70, 13, 12, 122, 124, 117, 23],⟨areaIndex (3,7,9),true,(16157/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(16157/125000)⟩, ⟨areaIndex (4,7,9),true,(55873/500000)⟩, ⟨areaIndex (0,5,7),true,(19337/100000)⟩,
   ⟨areaIndex (2,7,9),true,(47963/500000)⟩, ⟨areaIndex (2,3,4),false,(148649/500000)⟩, ⟨areaIndex (2,3,5),false,(342589/500000)⟩,
   ⟨areaIndex (0,2,5),true,(292497/1000000)⟩, ⟨areaIndex (4,8,9),true,(30197/100000)⟩, ⟨areaIndex (4,5,7),true,(283871/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(48/125)⟩, ⟨areaIndex (3,4,5),true,(157411/500000)⟩, ⟨areaIndex (2,4,8),true,(14791/50000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[98, 110, 116, 17, 27, 12],⟨areaIndex (0,5,8),true,(3349/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[99, 111, 117, 18, 5, 6],⟨areaIndex (2,3,8),false,(127727/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[100, 112, 118, 19, 11, 111],⟨areaIndex (5,8,9),true,(175073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[99, 0, 10, 113, 99],⟨areaIndex (5,8,9),false,(434519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[74, 108, 5, 18, 32, 23, 27],⟨areaIndex (2,5,7),true,(14211/62500)⟩⟩, .regular ⟨.polynomial 18,[18, 111],⟨areaIndex (2,4,5),true,(704799/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[140, 8, 123],⟨areaIndex (0,3,5),true,(37937/100000)⟩⟩, .regular ⟨.polynomial 34,[138, 6, 117],⟨areaIndex (0,4,5),true,(18323/62500)⟩⟩,
   .regular ⟨.polynomial 21,[125, 8, 24],⟨areaIndex (3,5,9),true,(19251/50000)⟩⟩, .regular ⟨.polynomial 22,[123, 9, 113],⟨areaIndex (3,8,9),true,(39407/125000)⟩⟩,
   .regular ⟨.polynomial 23,[24, 11, 114],⟨areaIndex (4,8,9),true,(302617/1000000)⟩⟩, .regular ⟨.polynomial 24,[17, 33, 146, 5, 114],⟨areaIndex (2,5,9),true,(114043/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114043/1000000)⟩, ⟨areaIndex (4,8,9),true,(302617/1000000)⟩, ⟨areaIndex (3,8,9),true,(39407/125000)⟩,
   ⟨areaIndex (3,5,9),true,(19251/50000)⟩, ⟨areaIndex (0,4,5),true,(18323/62500)⟩, ⟨areaIndex (0,3,5),true,(37937/100000)⟩,
   ⟨areaIndex (2,4,5),true,(704799/1000000)⟩, ⟨areaIndex (2,5,7),true,(14211/62500)⟩, ⟨areaIndex (5,8,9),false,(434519/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(175073/1000000)⟩, ⟨areaIndex (2,3,8),false,(127727/250000)⟩, ⟨areaIndex (0,5,8),true,(3349/31250)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[139, 0, 137, 6, 17],⟨areaIndex (2,4,9),true,(58533/500000)⟩⟩, .regular ⟨.polynomial 28,[6, 123, 5, 129, 111],⟨areaIndex (0,5,8),true,(13653/125000)⟩⟩,
   .regular ⟨.polynomial 4,[140, 124, 8, 130, 112],⟨areaIndex (2,5,8),true,(183869/1000000)⟩⟩, .regular ⟨.polynomial 5,[131, 124, 6, 125, 113],⟨areaIndex (5,8,9),true,(175239/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[132, 5, 6, 126, 12],⟨areaIndex (3,4,8),true,(132243/1000000)⟩⟩, .regular ⟨.polynomial 8,[123, 4, 121, 11, 1, 140, 88],⟨areaIndex (5,7,9),true,(163407/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 21, 9, 141, 136, 13, 114],⟨areaIndex (2,3,7),true,(105067/1000000)⟩⟩, .regular ⟨.polynomial 35,[142, 135, 32, 29, 30, 136, 24],⟨areaIndex (4,7,8),true,(25249/250000)⟩⟩,
   .regular ⟨.polynomial 37,[143, 11, 23, 30, 7, 137, 25],⟨areaIndex (4,7,9),true,(3507/31250)⟩⟩, .regular ⟨.polynomial 9,[15, 125, 9, 1, 8, 127, 117],⟨areaIndex (2,7,8),true,(10603/100000)⟩⟩,
   .regular ⟨.polynomial 32,[153, 8, 132],⟨areaIndex (0,4,5),true,(36903/125000)⟩⟩, .regular ⟨.polynomial 33,[146, 1, 3],⟨areaIndex (2,4,8),true,(150013/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(150013/500000)⟩, ⟨areaIndex (0,4,5),true,(36903/125000)⟩, ⟨areaIndex (2,7,8),true,(10603/100000)⟩,
   ⟨areaIndex (4,7,9),true,(3507/31250)⟩, ⟨areaIndex (4,7,8),true,(25249/250000)⟩, ⟨areaIndex (2,3,7),true,(105067/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(163407/1000000)⟩, ⟨areaIndex (3,4,8),true,(132243/1000000)⟩, ⟨areaIndex (5,8,9),true,(175239/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(183869/1000000)⟩, ⟨areaIndex (0,5,8),true,(13653/125000)⟩, ⟨areaIndex (2,4,9),true,(58533/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[7, 140, 134],⟨areaIndex (3,4,5),true,(318243/1000000)⟩⟩, .regular ⟨.polynomial 13,[142, 25, 7],⟨areaIndex (3,5,9),true,(385663/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[136, 6, 132],⟨areaIndex (4,5,7),true,(71749/250000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 131],⟨areaIndex (4,8,9),true,(15311/50000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(36903/125000)⟩⟩, .regular ⟨.polynomial 16,[4],⟨areaIndex (2,3,5),false,(681757/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[24],⟨areaIndex (2,3,4),false,(295201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[133, 150, 163, 165, 166, 156, 18],⟨areaIndex (2,7,9),true,(96107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 146, 10, 13, 3, 25, 18],⟨areaIndex (0,5,7),true,(39829/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,9, true⟩,[132, 6, 28, 156, 20, 142],⟨areaIndex (4,7,9),true,(112621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[105, 14, 12, 157, 159, 152, 24],⟨areaIndex (3,7,9),true,(129423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[133, 145, 151, 18, 28, 12],⟨areaIndex (0,5,8),true,(109557/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(109557/1000000)⟩, ⟨areaIndex (3,7,9),true,(129423/1000000)⟩, ⟨areaIndex (4,7,9),true,(112621/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(39829/200000)⟩, ⟨areaIndex (2,7,9),true,(96107/1000000)⟩, ⟨areaIndex (2,3,4),false,(295201/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(681757/1000000)⟩, ⟨areaIndex (0,2,5),true,(36903/125000)⟩, ⟨areaIndex (4,8,9),true,(15311/50000)⟩,
   ⟨areaIndex (4,5,7),true,(71749/250000)⟩, ⟨areaIndex (3,5,9),true,(385663/1000000)⟩, ⟨areaIndex (3,4,5),true,(318243/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[134, 146, 152, 19, 5, 6],⟨areaIndex (2,3,8),false,(508257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[135, 147, 153, 20, 11, 146],⟨areaIndex (5,8,9),true,(175343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[134, 0, 10, 148, 134],⟨areaIndex (5,8,9),false,(430269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[109, 143, 5, 19, 33, 24, 27],⟨areaIndex (2,5,7),true,(28661/125000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 146],⟨areaIndex (2,4,5),true,(17647/25000)⟩⟩, .regular ⟨.polynomial 19,[175, 8, 158],⟨areaIndex (0,3,5),true,(77029/200000)⟩⟩,
   .regular ⟨.polynomial 34,[173, 6, 152],⟨areaIndex (0,4,5),true,(295557/1000000)⟩⟩, .regular ⟨.polynomial 21,[160, 8, 25],⟨areaIndex (3,5,9),true,(38583/100000)⟩⟩,
   .regular ⟨.polynomial 22,[158, 9, 148],⟨areaIndex (3,8,9),true,(315423/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 11, 149],⟨areaIndex (4,8,9),true,(306617/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 33, 181, 5, 149],⟨areaIndex (2,5,9),true,(57497/500000)⟩⟩, .regular ⟨.polynomial 25,[174, 0, 172, 6, 17],⟨areaIndex (2,4,9),true,(5899/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(5899/50000)⟩, ⟨areaIndex (2,5,9),true,(57497/500000)⟩, ⟨areaIndex (4,8,9),true,(306617/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(315423/1000000)⟩, ⟨areaIndex (3,5,9),true,(38583/100000)⟩, ⟨areaIndex (0,4,5),true,(295557/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(77029/200000)⟩, ⟨areaIndex (2,4,5),true,(17647/25000)⟩, ⟨areaIndex (2,5,7),true,(28661/125000)⟩,
   ⟨areaIndex (5,8,9),false,(430269/1000000)⟩, ⟨areaIndex (5,8,9),true,(175343/1000000)⟩, ⟨areaIndex (2,3,8),false,(508257/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[6, 158, 5, 164, 146],⟨areaIndex (0,5,8),true,(110549/1000000)⟩⟩, .regular ⟨.polynomial 5,[165, 158, 5, 159, 147],⟨areaIndex (5,8,9),true,(17537/100000)⟩⟩,
   .regular ⟨.polynomial 6,[166, 4, 5, 160, 11],⟨areaIndex (3,4,8),true,(2689/20000)⟩⟩, .regular ⟨.polynomial 8,[157, 3, 155, 10, 1, 174, 122],⟨areaIndex (5,7,9),true,(32751/200000)⟩⟩,
   .regular ⟨.polynomial 30,[27, 20, 8, 175, 170, 12, 148],⟨areaIndex (2,3,7),true,(105837/1000000)⟩⟩, .regular ⟨.polynomial 35,[176, 169, 31, 28, 29, 170, 23],⟨areaIndex (4,7,8),true,(25777/250000)⟩⟩,
   .regular ⟨.polynomial 37,[177, 10, 22, 29, 6, 171, 24],⟨areaIndex (4,7,9),true,(28397/250000)⟩⟩, .regular ⟨.polynomial 9,[14, 159, 8, 1, 7, 161, 151],⟨areaIndex (2,7,8),true,(106663/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[187, 7, 166],⟨areaIndex (0,4,5),true,(296549/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 17, 174],⟨areaIndex (2,3,5),true,(137/320)⟩⟩,
   .regular ⟨.polynomial 33,[181, 2, 4],⟨areaIndex (2,4,8),true,(302771/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 175, 169],⟨areaIndex (3,4,5),true,(6409/20000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(6409/20000)⟩, ⟨areaIndex (2,4,8),true,(302771/1000000)⟩, ⟨areaIndex (2,3,5),true,(137/320)⟩,
   ⟨areaIndex (0,4,5),true,(296549/1000000)⟩, ⟨areaIndex (2,7,8),true,(106663/1000000)⟩, ⟨areaIndex (4,7,9),true,(28397/250000)⟩,
   ⟨areaIndex (4,7,8),true,(25777/250000)⟩, ⟨areaIndex (2,3,7),true,(105837/1000000)⟩, ⟨areaIndex (5,7,9),true,(32751/200000)⟩,
   ⟨areaIndex (3,4,8),true,(2689/20000)⟩, ⟨areaIndex (5,8,9),true,(17537/100000)⟩, ⟨areaIndex (0,5,8),true,(110549/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 13,[177, 25, 8],⟨areaIndex (3,5,9),true,(193089/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 165],⟨areaIndex (4,8,9),true,(4839/15625)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(296549/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(13591/20000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(183/320)⟩⟩, .regular ⟨.polynomial 17,[24],⟨areaIndex (2,3,4),false,(7353/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[168, 185, 198, 200, 201, 191, 18],⟨areaIndex (2,7,9),true,(3849/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[30, 181, 11, 14, 4, 25, 18],⟨areaIndex (0,5,7),true,(202209/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[139, 14, 12, 191, 193, 186, 23],⟨areaIndex (3,7,9),true,(129451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 179, 185, 18, 27, 12],⟨areaIndex (0,5,8),true,(110859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 180, 186, 19, 4, 6],⟨areaIndex (2,3,8),false,(12659/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 181, 187, 20, 198, 170],⟨areaIndex (2,4,8),false,(22683/40000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(22683/40000)⟩, ⟨areaIndex (2,3,8),false,(12659/25000)⟩, ⟨areaIndex (0,5,8),true,(110859/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(129451/1000000)⟩, ⟨areaIndex (0,5,7),true,(202209/1000000)⟩, ⟨areaIndex (2,7,9),true,(3849/40000)⟩,
   ⟨areaIndex (2,3,4),false,(7353/25000)⟩, ⟨areaIndex (3,4,5),false,(183/320)⟩, ⟨areaIndex (2,3,5),false,(13591/20000)⟩,
   ⟨areaIndex (0,2,5),true,(296549/1000000)⟩, ⟨areaIndex (4,8,9),true,(4839/15625)⟩, ⟨areaIndex (3,5,9),true,(193089/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 182, 188, 21, 14, 31],⟨areaIndex (2,5,8),true,(36883/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 183, 189, 22, 191, 169],⟨areaIndex (4,8,9),false,(544577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 184, 190, 23, 13, 183],⟨areaIndex (5,8,9),true,(175661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[171, 0, 13, 185, 171],⟨areaIndex (5,8,9),false,(426793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 180, 21, 22, 35, 3, 29],⟨areaIndex (2,5,7),true,(115191/500000)⟩⟩, .regular ⟨.polynomial 18,[21, 183],⟨areaIndex (2,4,5),true,(706513/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 10, 195],⟨areaIndex (0,3,5),true,(388209/1000000)⟩⟩, .regular ⟨.polynomial 34,[210, 9, 189],⟨areaIndex (0,4,5),true,(296859/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[197, 11, 28],⟨areaIndex (3,5,9),true,(193103/500000)⟩⟩, .regular ⟨.polynomial 22,[195, 12, 185],⟨areaIndex (3,8,9),true,(315451/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 34, 217, 4, 185],⟨areaIndex (2,5,9),true,(115551/1000000)⟩⟩, .regular ⟨.polynomial 25,[210, 0, 208, 5, 19],⟨areaIndex (2,4,9),true,(23711/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(23711/200000)⟩, ⟨areaIndex (2,5,9),true,(115551/1000000)⟩, ⟨areaIndex (3,8,9),true,(315451/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(193103/500000)⟩, ⟨areaIndex (0,4,5),true,(296859/1000000)⟩, ⟨areaIndex (0,3,5),true,(388209/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(706513/1000000)⟩, ⟨areaIndex (2,5,7),true,(115191/500000)⟩, ⟨areaIndex (5,8,9),false,(426793/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(175661/1000000)⟩, ⟨areaIndex (4,8,9),false,(544577/1000000)⟩, ⟨areaIndex (2,5,8),true,(36883/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 28,[5, 194, 4, 200, 19],⟨areaIndex (0,5,8),true,(111407/1000000)⟩⟩, .regular ⟨.polynomial 5,[201, 194, 4, 195, 20],⟨areaIndex (5,8,9),true,(87833/500000)⟩⟩,
   .regular ⟨.polynomial 6,[202, 24, 4, 196, 10],⟨areaIndex (3,4,8),true,(68111/500000)⟩⟩, .regular ⟨.polynomial 8,[193, 3, 191, 9, 1, 210, 15],⟨areaIndex (5,7,9),true,(164119/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 21, 7, 211, 206, 11, 184],⟨areaIndex (2,3,7),true,(1661/15625)⟩⟩, .regular ⟨.polynomial 35,[212, 205, 33, 29, 30, 206, 25],⟨areaIndex (4,7,8),true,(104461/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[213, 9, 23, 30, 6, 207, 26],⟨areaIndex (4,7,9),true,(22891/200000)⟩⟩, .regular ⟨.polynomial 9,[13, 195, 8, 1, 7, 197, 187],⟨areaIndex (2,7,8),true,(6691/62500)⟩⟩,
   .regular ⟨.polynomial 32,[223, 7, 202],⟨areaIndex (0,4,5),true,(297407/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 16, 210],⟨areaIndex (2,3,5),true,(214843/500000)⟩⟩,
   .regular ⟨.polynomial 33,[217, 2, 4],⟨areaIndex (2,4,8),true,(304517/1000000)⟩⟩, .regular ⟨.polynomial 12,[8, 211, 205],⟨areaIndex (3,4,5),true,(161111/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(161111/500000)⟩, ⟨areaIndex (2,4,8),true,(304517/1000000)⟩, ⟨areaIndex (2,3,5),true,(214843/500000)⟩,
   ⟨areaIndex (0,4,5),true,(297407/1000000)⟩, ⟨areaIndex (2,7,8),true,(6691/62500)⟩, ⟨areaIndex (4,7,9),true,(22891/200000)⟩,
   ⟨areaIndex (4,7,8),true,(104461/1000000)⟩, ⟨areaIndex (2,3,7),true,(1661/15625)⟩, ⟨areaIndex (5,7,9),true,(164119/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(68111/500000)⟩, ⟨areaIndex (5,8,9),true,(87833/500000)⟩, ⟨areaIndex (0,5,8),true,(111407/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[213, 27, 8],⟨areaIndex (3,5,9),true,(38657/100000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 201],⟨areaIndex (4,8,9),true,(77979/250000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(297407/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(338889/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(285157/500000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(293487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[204, 221, 234, 236, 237, 227, 18],⟨areaIndex (2,7,9),true,(96299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[32, 217, 11, 14, 4, 24, 18],⟨areaIndex (0,5,7),true,(20409/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[32, 14, 12, 227, 229, 222, 22],⟨areaIndex (3,7,9),true,(129481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 215, 221, 18, 26, 12],⟨areaIndex (0,5,8),true,(55901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 216, 222, 19, 4, 6],⟨areaIndex (2,3,8),false,(504589/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 217, 223, 20, 234, 206],⟨areaIndex (2,4,8),false,(283121/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(283121/500000)⟩, ⟨areaIndex (2,3,8),false,(504589/1000000)⟩, ⟨areaIndex (0,5,8),true,(55901/500000)⟩,
   ⟨areaIndex (3,7,9),true,(129481/1000000)⟩, ⟨areaIndex (0,5,7),true,(20409/100000)⟩, ⟨areaIndex (2,7,9),true,(96299/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(293487/1000000)⟩, ⟨areaIndex (3,4,5),false,(285157/500000)⟩, ⟨areaIndex (2,3,5),false,(338889/500000)⟩,
   ⟨areaIndex (0,2,5),true,(297407/1000000)⟩, ⟨areaIndex (4,8,9),true,(77979/250000)⟩, ⟨areaIndex (3,5,9),true,(38657/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 218, 224, 21, 14, 30],⟨areaIndex (2,5,8),true,(185277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 219, 225, 22, 227, 205],⟨areaIndex (4,8,9),false,(543797/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 220, 226, 23, 13, 219],⟨areaIndex (5,8,9),true,(88103/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[207, 0, 13, 221, 207],⟨areaIndex (5,8,9),false,(424573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 216, 21, 22, 34, 3, 29],⟨areaIndex (2,5,7),true,(57823/250000)⟩⟩, .regular ⟨.polynomial 18,[21, 219],⟨areaIndex (2,4,5),true,(353453/500000)⟩⟩,
   .regular ⟨.polynomial 19,[248, 10, 231],⟨areaIndex (0,3,5),true,(39009/100000)⟩⟩, .regular ⟨.polynomial 34,[246, 9, 225],⟨areaIndex (0,4,5),true,(148901/500000)⟩⟩,
   .regular ⟨.polynomial 21,[233, 11, 28],⟨areaIndex (3,5,9),true,(1933/5000)⟩⟩, .regular ⟨.polynomial 22,[231, 12, 221],⟨areaIndex (3,8,9),true,(315481/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 34, 253, 4, 221],⟨areaIndex (2,5,9),true,(23181/200000)⟩⟩, .regular ⟨.polynomial 25,[246, 0, 244, 5, 19],⟨areaIndex (2,4,9),true,(59493/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(59493/500000)⟩, ⟨areaIndex (2,5,9),true,(23181/200000)⟩, ⟨areaIndex (3,8,9),true,(315481/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(1933/5000)⟩, ⟨areaIndex (0,4,5),true,(148901/500000)⟩, ⟨areaIndex (0,3,5),true,(39009/100000)⟩,
   ⟨areaIndex (2,4,5),true,(353453/500000)⟩, ⟨areaIndex (2,5,7),true,(57823/250000)⟩, ⟨areaIndex (5,8,9),false,(424573/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(88103/500000)⟩, ⟨areaIndex (4,8,9),false,(543797/1000000)⟩, ⟨areaIndex (2,5,8),true,(185277/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[5, 230, 4, 236, 19],⟨areaIndex (0,5,8),true,(112173/1000000)⟩⟩, .regular ⟨.polynomial 5,[237, 230, 4, 231, 20],⟨areaIndex (5,8,9),true,(176211/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[238, 24, 4, 232, 10],⟨areaIndex (3,4,8),true,(137427/1000000)⟩⟩, .regular ⟨.polynomial 8,[229, 3, 227, 9, 1, 246, 15],⟨areaIndex (5,7,9),true,(82293/500000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 21, 7, 247, 242, 11, 220],⟨areaIndex (2,3,7),true,(26671/250000)⟩⟩, .regular ⟨.polynomial 35,[248, 241, 33, 29, 30, 242, 25],⟨areaIndex (4,7,8),true,(105439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[249, 9, 23, 30, 6, 243, 26],⟨areaIndex (4,7,9),true,(57577/500000)⟩⟩, .regular ⟨.polynomial 9,[13, 231, 8, 1, 7, 233, 223],⟨areaIndex (2,7,8),true,(107329/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[259, 7, 238],⟨areaIndex (0,4,5),true,(298173/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 16, 246],⟨areaIndex (2,3,5),true,(6734/15625)⟩⟩,
   .regular ⟨.polynomial 33,[253, 2, 4],⟨areaIndex (2,4,8),true,(38221/125000)⟩⟩, .regular ⟨.polynomial 12,[8, 247, 241],⟨areaIndex (3,4,5),true,(323427/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(323427/1000000)⟩, ⟨areaIndex (2,4,8),true,(38221/125000)⟩, ⟨areaIndex (2,3,5),true,(6734/15625)⟩,
   ⟨areaIndex (0,4,5),true,(298173/1000000)⟩, ⟨areaIndex (2,7,8),true,(107329/1000000)⟩, ⟨areaIndex (4,7,9),true,(57577/500000)⟩,
   ⟨areaIndex (4,7,8),true,(105439/1000000)⟩, ⟨areaIndex (2,3,7),true,(26671/250000)⟩, ⟨areaIndex (5,7,9),true,(82293/500000)⟩,
   ⟨areaIndex (3,4,8),true,(137427/1000000)⟩, ⟨areaIndex (5,8,9),true,(176211/1000000)⟩, ⟨areaIndex (0,5,8),true,(112173/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 13,[249, 27, 8],⟨areaIndex (3,5,9),true,(387067/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 237],⟨areaIndex (4,8,9),true,(313593/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(298173/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(676573/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(8891/15625)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(146547/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[240, 257, 270, 272, 273, 263, 18],⟨areaIndex (2,7,9),true,(19271/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[32, 253, 11, 14, 4, 24, 18],⟨areaIndex (0,5,7),true,(3212/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[32, 14, 12, 263, 265, 258, 22],⟨areaIndex (3,7,9),true,(6477/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 251, 257, 18, 26, 12],⟨areaIndex (0,5,8),true,(14061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 252, 258, 19, 4, 6],⟨areaIndex (2,3,8),false,(503321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 253, 259, 20, 270, 242],⟨areaIndex (2,4,8),false,(11311/20000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(11311/20000)⟩, ⟨areaIndex (2,3,8),false,(503321/1000000)⟩, ⟨areaIndex (0,5,8),true,(14061/125000)⟩,
   ⟨areaIndex (3,7,9),true,(6477/50000)⟩, ⟨areaIndex (0,5,7),true,(3212/15625)⟩, ⟨areaIndex (2,7,9),true,(19271/200000)⟩,
   ⟨areaIndex (2,3,4),false,(146547/500000)⟩, ⟨areaIndex (3,4,5),false,(8891/15625)⟩, ⟨areaIndex (2,3,5),false,(676573/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(298173/1000000)⟩, ⟨areaIndex (4,8,9),true,(313593/1000000)⟩, ⟨areaIndex (3,5,9),true,(387067/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 254, 260, 21, 14, 30],⟨areaIndex (2,5,8),true,(46493/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 255, 261, 22, 263, 241],⟨areaIndex (4,8,9),false,(10863/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 256, 262, 23, 13, 255],⟨areaIndex (5,8,9),true,(176687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[243, 0, 13, 257, 243],⟨areaIndex (5,8,9),false,(26431/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 252, 21, 22, 34, 3, 29],⟨areaIndex (2,5,7),true,(231953/1000000)⟩⟩, .regular ⟨.polynomial 18,[21, 255],⟨areaIndex (2,4,5),true,(707179/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[284, 10, 267],⟨areaIndex (0,3,5),true,(24473/62500)⟩⟩, .regular ⟨.polynomial 34,[282, 9, 261],⟨areaIndex (0,4,5),true,(37311/125000)⟩⟩,
   .regular ⟨.polynomial 21,[269, 11, 28],⟨areaIndex (3,5,9),true,(193563/500000)⟩⟩, .regular ⟨.polynomial 22,[267, 12, 257],⟨areaIndex (3,8,9),true,(15777/50000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 34, 289, 4, 257],⟨areaIndex (2,5,9),true,(58093/500000)⟩⟩, .regular ⟨.polynomial 25,[282, 0, 280, 5, 19],⟨areaIndex (2,4,9),true,(119289/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(119289/1000000)⟩, ⟨areaIndex (2,5,9),true,(58093/500000)⟩, ⟨areaIndex (3,8,9),true,(15777/50000)⟩,
   ⟨areaIndex (3,5,9),true,(193563/500000)⟩, ⟨areaIndex (0,4,5),true,(37311/125000)⟩, ⟨areaIndex (0,3,5),true,(24473/62500)⟩,
   ⟨areaIndex (2,4,5),true,(707179/1000000)⟩, ⟨areaIndex (2,5,7),true,(231953/1000000)⟩, ⟨areaIndex (5,8,9),false,(26431/62500)⟩,
   ⟨areaIndex (5,8,9),true,(176687/1000000)⟩, ⟨areaIndex (4,8,9),false,(10863/20000)⟩, ⟨areaIndex (2,5,8),true,(46493/250000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[5, 266, 4, 272, 19],⟨areaIndex (0,5,8),true,(112781/1000000)⟩⟩, .regular ⟨.polynomial 5,[273, 266, 4, 267, 20],⟨areaIndex (5,8,9),true,(22087/125000)⟩⟩,
   .regular ⟨.polynomial 6,[274, 24, 4, 268, 10],⟨areaIndex (3,4,8),true,(69177/500000)⟩⟩, .regular ⟨.polynomial 8,[265, 3, 263, 9, 1, 282, 15],⟨areaIndex (5,7,9),true,(164961/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 21, 7, 283, 278, 11, 256],⟨areaIndex (2,3,7),true,(106979/1000000)⟩⟩, .regular ⟨.polynomial 35,[284, 277, 33, 29, 30, 278, 25],⟨areaIndex (4,7,8),true,(2653/25000)⟩⟩,
   .regular ⟨.polynomial 37,[285, 9, 23, 30, 6, 279, 26],⟨areaIndex (4,7,9),true,(115671/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 267, 8, 1, 7, 269, 259],⟨areaIndex (2,7,8),true,(4301/40000)⟩⟩,
   .regular ⟨.polynomial 32,[295, 7, 274],⟨areaIndex (0,4,5),true,(298781/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 16, 282],⟨areaIndex (2,3,5),true,(107983/250000)⟩⟩,
   .regular ⟨.polynomial 33,[289, 2, 4],⟨areaIndex (2,4,8),true,(61329/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 283, 277],⟨areaIndex (3,4,5),true,(162177/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(162177/500000)⟩, ⟨areaIndex (2,4,8),true,(61329/200000)⟩, ⟨areaIndex (2,3,5),true,(107983/250000)⟩,
   ⟨areaIndex (0,4,5),true,(298781/1000000)⟩, ⟨areaIndex (2,7,8),true,(4301/40000)⟩, ⟨areaIndex (4,7,9),true,(115671/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(2653/25000)⟩, ⟨areaIndex (2,3,7),true,(106979/1000000)⟩, ⟨areaIndex (5,7,9),true,(164961/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(69177/500000)⟩, ⟨areaIndex (5,8,9),true,(22087/125000)⟩, ⟨areaIndex (0,5,8),true,(112781/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 13,[285, 27, 8],⟨areaIndex (3,5,9),true,(387501/1000000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 273],⟨areaIndex (4,8,9),true,(314791/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(298781/1000000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(337823/500000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(142017/250000)⟩⟩, .regular ⟨.polynomial 17,[23],⟨areaIndex (2,3,4),false,(292821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[276, 293, 306, 308, 309, 299, 18],⟨areaIndex (2,7,9),true,(48197/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[32, 289, 11, 14, 4, 24, 18],⟨areaIndex (0,5,7),true,(103353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[32, 14, 12, 299, 301, 294, 22],⟨areaIndex (3,7,9),true,(64797/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[4, 287, 293, 18, 26, 12],⟨areaIndex (0,5,8),true,(56509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[5, 288, 294, 19, 4, 6],⟨areaIndex (2,3,8),false,(502361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,4, true⟩,[6, 289, 295, 20, 306, 278],⟨areaIndex (2,4,8),false,(113007/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(113007/200000)⟩, ⟨areaIndex (2,3,8),false,(502361/1000000)⟩, ⟨areaIndex (0,5,8),true,(56509/500000)⟩,
   ⟨areaIndex (3,7,9),true,(64797/500000)⟩, ⟨areaIndex (0,5,7),true,(103353/500000)⟩, ⟨areaIndex (2,7,9),true,(48197/500000)⟩,
   ⟨areaIndex (2,3,4),false,(292821/1000000)⟩, ⟨areaIndex (3,4,5),false,(142017/250000)⟩, ⟨areaIndex (2,3,5),false,(337823/500000)⟩,
   ⟨areaIndex (0,2,5),true,(298781/1000000)⟩, ⟨areaIndex (4,8,9),true,(314791/1000000)⟩, ⟨areaIndex (3,5,9),true,(387501/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 290, 296, 21, 14, 30],⟨areaIndex (2,5,8),true,(186487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 291, 297, 22, 299, 277],⟨areaIndex (4,8,9),false,(135667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 292, 298, 23, 13, 291],⟨areaIndex (5,8,9),true,(35411/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[279, 0, 13, 293, 279],⟨areaIndex (5,8,9),false,(210849/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 288, 21, 22, 34, 3, 29],⟨areaIndex (2,5,7),true,(58113/250000)⟩⟩, .regular ⟨.polynomial 18,[21, 291],⟨areaIndex (2,4,5),true,(5659/8000)⟩⟩,
   .regular ⟨.polynomial 19,[320, 10, 303],⟨areaIndex (0,3,5),true,(196353/500000)⟩⟩, .regular ⟨.polynomial 34,[318, 9, 297],⟨areaIndex (0,4,5),true,(149509/500000)⟩⟩,
   .regular ⟨.polynomial 21,[305, 11, 28],⟨areaIndex (3,5,9),true,(77511/200000)⟩⟩, .regular ⟨.polynomial 22,[303, 12, 293],⟨areaIndex (3,8,9),true,(157797/500000)⟩⟩,
   .regular ⟨.polynomial 24,[19, 34, 325, 4, 293],⟨areaIndex (2,5,9),true,(58197/500000)⟩⟩, .regular ⟨.polynomial 25,[318, 0, 316, 5, 19],⟨areaIndex (2,4,9),true,(747/6250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(747/6250)⟩, ⟨areaIndex (2,5,9),true,(58197/500000)⟩, ⟨areaIndex (3,8,9),true,(157797/500000)⟩,
   ⟨areaIndex (3,5,9),true,(77511/200000)⟩, ⟨areaIndex (0,4,5),true,(149509/500000)⟩, ⟨areaIndex (0,3,5),true,(196353/500000)⟩,
   ⟨areaIndex (2,4,5),true,(5659/8000)⟩, ⟨areaIndex (2,5,7),true,(58113/250000)⟩, ⟨areaIndex (5,8,9),false,(210849/500000)⟩,
   ⟨areaIndex (5,8,9),true,(35411/200000)⟩, ⟨areaIndex (4,8,9),false,(135667/250000)⟩, ⟨areaIndex (2,5,8),true,(186487/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[5, 302, 4, 308, 19],⟨areaIndex (0,5,8),true,(28311/250000)⟩⟩, .regular ⟨.polynomial 5,[309, 302, 4, 303, 20],⟨areaIndex (5,8,9),true,(22133/125000)⟩⟩,
   .regular ⟨.polynomial 6,[310, 24, 4, 304, 10],⟨areaIndex (3,4,8),true,(139023/1000000)⟩⟩, .regular ⟨.polynomial 8,[301, 3, 299, 9, 1, 318, 15],⟨areaIndex (5,7,9),true,(165243/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 21, 7, 319, 314, 11, 292],⟨areaIndex (2,3,7),true,(53603/500000)⟩⟩, .regular ⟨.polynomial 35,[320, 313, 33, 29, 30, 314, 25],⟨areaIndex (4,7,8),true,(26657/250000)⟩⟩,
   .regular ⟨.polynomial 37,[321, 9, 23, 30, 6, 315, 26],⟨areaIndex (4,7,9),true,(14509/125000)⟩⟩, .regular ⟨.polynomial 39,[336, 305, 12, 35, 28, 313, 27],⟨areaIndex (0,7,8),true,(14213/100000)⟩⟩,
   .regular ⟨.polynomial 9,[14, 304, 9, 2, 8, 306, 296],⟨areaIndex (2,7,8),true,(107671/1000000)⟩⟩, .regular ⟨.polynomial 40,[335, 1, 315],⟨areaIndex (0,3,8),true,(32813/100000)⟩⟩,
   .regular ⟨.polynomial 32,[333, 9, 312],⟨areaIndex (0,4,5),true,(74811/250000)⟩⟩, .regular ⟨.polynomial 38,[6, 18, 320],⟨areaIndex (2,3,5),true,(216329/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(216329/500000)⟩, ⟨areaIndex (0,4,5),true,(74811/250000)⟩, ⟨areaIndex (0,3,8),true,(32813/100000)⟩,
   ⟨areaIndex (2,7,8),true,(107671/1000000)⟩, ⟨areaIndex (0,7,8),true,(14213/100000)⟩, ⟨areaIndex (4,7,9),true,(14509/125000)⟩,
   ⟨areaIndex (4,7,8),true,(26657/250000)⟩, ⟨areaIndex (2,3,7),true,(53603/500000)⟩, ⟨areaIndex (5,7,9),true,(165243/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(139023/1000000)⟩, ⟨areaIndex (5,8,9),true,(22133/125000)⟩, ⟨areaIndex (0,5,8),true,(28311/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[327, 3, 6],⟨areaIndex (2,4,8),true,(307299/1000000)⟩⟩, .regular ⟨.polynomial 12,[10, 321, 315],⟨areaIndex (3,4,5),true,(325023/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[323, 29, 10],⟨areaIndex (3,5,9),true,(387837/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 8, 311],⟨areaIndex (4,8,9),true,(3157/10000)⟩⟩,
   .regular ⟨.polynomial 15,[5],⟨areaIndex (0,2,5),true,(74811/250000)⟩⟩, .regular ⟨.polynomial 16,[3],⟨areaIndex (2,3,5),false,(674977/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[6],⟨areaIndex (3,4,5),false,(283671/500000)⟩⟩, .regular ⟨.polynomial 17,[25],⟨areaIndex (2,3,4),false,(2341/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,2,9, false⟩,[314, 331, 344, 346, 347, 337, 20],⟨areaIndex (2,7,9),true,(12053/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[34, 327, 12, 16, 4, 26, 20],⟨areaIndex (0,5,7),true,(103787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[34, 16, 13, 337, 339, 332, 24],⟨areaIndex (3,7,9),true,(129637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,2, false⟩,[4, 325, 331, 20, 352, 351, 6],⟨areaIndex (0,2,8),true,(326819/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(326819/1000000)⟩, ⟨areaIndex (3,7,9),true,(129637/1000000)⟩, ⟨areaIndex (0,5,7),true,(103787/500000)⟩,
   ⟨areaIndex (2,7,9),true,(12053/125000)⟩, ⟨areaIndex (2,3,4),false,(2341/8000)⟩, ⟨areaIndex (3,4,5),false,(283671/500000)⟩,
   ⟨areaIndex (2,3,5),false,(674977/1000000)⟩, ⟨areaIndex (0,2,5),true,(74811/250000)⟩, ⟨areaIndex (4,8,9),true,(3157/10000)⟩,
   ⟨areaIndex (3,5,9),true,(387837/1000000)⟩, ⟨areaIndex (3,4,5),true,(325023/1000000)⟩, ⟨areaIndex (2,4,8),true,(307299/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[5, 326, 332, 21, 29, 13],⟨areaIndex (0,5,8),true,(56713/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,3, true⟩,[6, 327, 333, 22, 5, 7],⟨areaIndex (2,3,8),false,(250829/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, true⟩,[7, 328, 334, 23, 14, 32],⟨areaIndex (2,5,8),true,(46719/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,4,9, false⟩,[8, 329, 335, 24, 337, 315],⟨areaIndex (4,8,9),false,(542301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,5,9, false⟩,[9, 330, 336, 25, 13, 329],⟨areaIndex (5,8,9),true,(177337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[317, 0, 13, 331, 317],⟨areaIndex (5,8,9),false,(420789/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,8,9), 7,2,5, true⟩,[2, 326, 23, 24, 36, 3, 31],⟨areaIndex (2,5,7),true,(232827/1000000)⟩⟩, .regular ⟨.polynomial 18,[22, 329],⟨areaIndex (2,4,5),true,(707521/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[358, 10, 341],⟨areaIndex (0,3,5),true,(196787/500000)⟩⟩, .regular ⟨.polynomial 34,[356, 8, 335],⟨areaIndex (0,4,5),true,(149713/500000)⟩⟩,
   .regular ⟨.polynomial 21,[343, 11, 30],⟨areaIndex (3,5,9),true,(9697/25000)⟩⟩, .regular ⟨.polynomial 22,[341, 12, 331],⟨areaIndex (3,8,9),true,(315637/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(315637/1000000)⟩, ⟨areaIndex (3,5,9),true,(9697/25000)⟩, ⟨areaIndex (0,4,5),true,(149713/500000)⟩,
   ⟨areaIndex (0,3,5),true,(196787/500000)⟩, ⟨areaIndex (2,4,5),true,(707521/1000000)⟩, ⟨areaIndex (2,5,7),true,(232827/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(420789/1000000)⟩, ⟨areaIndex (5,8,9),true,(177337/1000000)⟩, ⟨areaIndex (4,8,9),false,(542301/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(46719/250000)⟩, ⟨areaIndex (2,3,8),false,(250829/500000)⟩, ⟨areaIndex (0,5,8),true,(56713/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 24,[19, 36, 363, 4, 331],⟨areaIndex (2,5,9),true,(14569/125000)⟩⟩, .regular ⟨.polynomial 25,[356, 0, 354, 5, 19],⟨areaIndex (2,4,9),true,(14961/125000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 340, 4, 346, 19],⟨areaIndex (0,5,8),true,(56799/500000)⟩⟩, .regular ⟨.polynomial 6,[347, 23, 3, 341, 9],⟨areaIndex (3,4,8),true,(139533/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 19, 5, 355, 350, 9, 328],⟨areaIndex (2,3,7),true,(53687/500000)⟩⟩, .regular ⟨.polynomial 35,[356, 349, 32, 27, 28, 350, 23],⟨areaIndex (4,7,8),true,(107001/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 338, 5, 0, 4, 340, 330],⟨areaIndex (2,7,8),true,(107779/1000000)⟩⟩, .regular ⟨.polynomial 41,[372, 339, 33, 22, 19, 20, 17],⟨areaIndex (0,7,9),true,(199389/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[367, 5, 346],⟨areaIndex (0,4,5),true,(149799/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 14, 354],⟨areaIndex (2,3,5),true,(433201/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[361, 3, 4],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩, .regular ⟨.polynomial 12,[7, 355, 349],⟨areaIndex (3,4,5),true,(325533/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(325533/1000000)⟩, ⟨areaIndex (2,4,8),true,(15389/50000)⟩, ⟨areaIndex (2,3,5),true,(433201/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(149799/500000)⟩, ⟨areaIndex (0,7,9),true,(199389/1000000)⟩, ⟨areaIndex (2,7,8),true,(107779/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(107001/1000000)⟩, ⟨areaIndex (2,3,7),true,(53687/500000)⟩, ⟨areaIndex (3,4,8),true,(139533/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(56799/500000)⟩, ⟨areaIndex (2,4,9),true,(14961/125000)⟩, ⟨areaIndex (2,5,9),true,(14569/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[350, 6, 346],⟨areaIndex (4,5,7),true,(293001/1000000)⟩⟩, .regular ⟨.polynomial 15,[4],⟨areaIndex (0,2,5),true,(149799/500000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (2,3,5),false,(674467/1000000)⟩⟩, .regular ⟨.polynomial 16,[5],⟨areaIndex (3,4,5),false,(566799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,5, true⟩,[26, 358, 9, 11, 2, 19, 13],⟨areaIndex (0,5,7),true,(208231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,0,5, true⟩,[1, 355, 361, 13, 20, 8],⟨areaIndex (0,5,8),true,(22747/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(22747/200000)⟩, ⟨areaIndex (0,5,7),true,(208231/1000000)⟩, ⟨areaIndex (3,4,5),false,(566799/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(674467/1000000)⟩, ⟨areaIndex (0,2,5),true,(149799/500000)⟩, ⟨areaIndex (4,5,7),true,(293001/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(196787/500000)⟩,
   ⟨areaIndex (0,5,7),true,(208231/1000000)⟩, ⟨areaIndex (0,5,8),true,(22747/200000)⟩, ⟨areaIndex (0,7,9),true,(199389/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),false,(674467/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(707521/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(15389/50000)⟩,
   ⟨areaIndex (3,4,5),true,(325533/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(315637/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(293001/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,7,8),true,(107001/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEFH.RpmppmStage1
