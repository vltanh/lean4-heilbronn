module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(145543/250000)), ((21139/200000),(291353/1000000)), ((451079/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(291353/1000000)), ((606427/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((338687/1000000),(102997/125000)), ((119863/1000000),(594481/1000000)), ((495121/1000000),(907/1000)), ((113351/250000),(13368/15625)), ((624263/1000000),(1)), ((119863/1000000),(722937/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true,
   Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(99826484101/125000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(708647/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(79863/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩,
   ⟨areaIndex (0,1,8),true,(47300152209/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (99826484101/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (26943259/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (708647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (79863/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7812690811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (47300152209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,0,1,4,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 4 1 7 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 7 1 2 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 0 4 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 4 7 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 7 2 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 2 7 1 3 4 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 0 1 2 3

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 9 0 2 3 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 0 1 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (1,3,4,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (2,4,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,4,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,4,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,8,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (1,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (3,4,7) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨7,0,1,4,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨7,1,3,4,9⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,0,1,3,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨8,0,1,7,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,0,2,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 0 8 1 2 3 7

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 3 0 4 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 3 2 4 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 3 2 7 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (1,4,7,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (1,4,8,9)

def clause63 : Clause := [(relation63.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 33],⟨areaIndex (4,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 18],⟨areaIndex (7,8,9),false,(99381/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 34, 13],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 27, 13],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 20, 14],⟨areaIndex (2,4,8),false,(153153/250000)⟩⟩, .regular ⟨.polynomial 4,[5, 24, 15],⟨areaIndex (2,8,9),false,(106653/250000)⟩⟩,
   .regular ⟨.polynomial 5,[49, 33, 47, 36, 11],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 6,[29, 25, 28, 26, 8],⟨areaIndex (2,8,9),true,(104953/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[28, 0, 26, 25, 3],⟨areaIndex (2,7,9),true,(15161/125000)⟩⟩, .regular ⟨.polynomial 8,[51, 23, 45, 38, 17],⟨areaIndex (1,3,8),true,(98739/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[48, 25, 45, 33, 18],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩, .regular ⟨.polynomial 10,[49, 21, 45, 30, 11],⟨areaIndex (0,4,8),true,(135783/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(135783/500000)⟩, ⟨areaIndex (2,4,5),true,(105933/1000000)⟩, ⟨areaIndex (1,3,8),true,(98739/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15161/125000)⟩, ⟨areaIndex (2,8,9),true,(104953/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (2,8,9),false,(106653/250000)⟩, ⟨areaIndex (2,4,8),false,(153153/250000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩,
   ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(99381/500000)⟩, ⟨areaIndex (4,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[43, 22, 39, 31, 12],⟨areaIndex (1,4,8),true,(261053/1000000)⟩⟩, .regular ⟨.polynomial 12,[36, 23, 32, 26, 13],⟨areaIndex (3,4,8),true,(113307/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 5, 39, 31, 12],⟨areaIndex (1,2,7),true,(12533/125000)⟩⟩, .regular ⟨.polynomial 14,[8, 33, 49, 45, 17],⟨areaIndex (0,2,9),true,(73277/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 27, 48, 43, 23],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 16,[19, 11, 47, 27, 35],⟨areaIndex (1,8,9),false,(1679/3125)⟩⟩,
   .regular ⟨.polynomial 17,[44, 52, 27, 59, 1, 6, 0],⟨areaIndex (0,4,7),true,(38169/200000)⟩⟩, .regular ⟨.polynomial 18,[50, 51, 37, 59, 49, 0, 21],⟨areaIndex (0,2,7),true,(54313/500000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 62, 52, 49, 54, 48, 23],⟨areaIndex (0,4,7),true,(126591/500000)⟩⟩, .regular ⟨.polynomial 19,[32, 63, 53, 50, 55, 49, 18],⟨areaIndex (1,3,9),true,(175371/500000)⟩⟩,
   .regular ⟨.polynomial 20,[42, 12, 39, 51, 41, 50, 28],⟨areaIndex (4,7,8),true,(145581/1000000)⟩⟩, .regular ⟨.polynomial 20,[43, 13, 40, 52, 42, 51, 22],⟨areaIndex (1,2,3),true,(72093/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(72093/200000)⟩, ⟨areaIndex (4,7,8),true,(145581/1000000)⟩, ⟨areaIndex (1,3,9),true,(175371/500000)⟩,
   ⟨areaIndex (0,4,7),true,(126591/500000)⟩, ⟨areaIndex (0,2,7),true,(54313/500000)⟩, ⟨areaIndex (0,4,7),true,(38169/200000)⟩,
   ⟨areaIndex (1,8,9),false,(1679/3125)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(73277/500000)⟩,
   ⟨areaIndex (1,2,7),true,(12533/125000)⟩, ⟨areaIndex (3,4,8),true,(113307/1000000)⟩, ⟨areaIndex (1,4,8),true,(261053/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[1, 2, 34, 52, 35, 14, 28],⟨areaIndex (7,8,9),true,(97571/1000000)⟩⟩, .regular ⟨.polynomial 22,[44, 8, 35, 10, 43, 51, 19],⟨areaIndex (1,4,7),true,(15061/62500)⟩⟩,
   .regular ⟨.polynomial 23,[55, 43, 12, 11, 16, 46, 22],⟨areaIndex (2,3,7),true,(165511/1000000)⟩⟩, .regular ⟨.polynomial 24,[70, 40, 3, 61, 69, 45, 29],⟨areaIndex (0,2,3),true,(211147/500000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 38, 64, 46, 65, 41, 35],⟨areaIndex (2,3,8),true,(73717/500000)⟩⟩, .regular ⟨.polynomial 26,[70, 4, 63, 55, 22, 6, 31],⟨areaIndex (0,7,8),true,(19861/200000)⟩⟩,
   .regular ⟨.polynomial 27,[43, 47, 48, 42, 51, 7, 31],⟨areaIndex (7,8,9),true,(100593/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 1, 48],⟨areaIndex (0,2,8),true,(300931/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 39, 42],⟨areaIndex (0,8,9),false,(515571/1000000)⟩⟩, .regular ⟨.polynomial 30,[3, 65, 2],⟨areaIndex (0,8,9),true,(146449/500000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 60, 51],⟨areaIndex (1,2,8),true,(35783/125000)⟩⟩, .regular ⟨.polynomial 32,[64, 13, 37],⟨areaIndex (3,4,9),true,(41271/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(41271/250000)⟩, ⟨areaIndex (1,2,8),true,(35783/125000)⟩, ⟨areaIndex (0,8,9),true,(146449/500000)⟩,
   ⟨areaIndex (0,8,9),false,(515571/1000000)⟩, ⟨areaIndex (0,2,8),true,(300931/1000000)⟩, ⟨areaIndex (7,8,9),true,(100593/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19861/200000)⟩, ⟨areaIndex (2,3,8),true,(73717/500000)⟩, ⟨areaIndex (0,2,3),true,(211147/500000)⟩,
   ⟨areaIndex (2,3,7),true,(165511/1000000)⟩, ⟨areaIndex (1,4,7),true,(15061/62500)⟩, ⟨areaIndex (7,8,9),true,(97571/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[62, 19, 5],⟨areaIndex (1,8,9),true,(29731/100000)⟩⟩, .regular ⟨.polynomial 34,[57, 54, 14],⟨areaIndex (2,4,8),true,(331581/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[0, 38, 48],⟨areaIndex (2,8,9),false,(374031/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 51, 16],⟨areaIndex (3,4,7),true,(21993/62500)⟩⟩,
   .regular ⟨.polynomial 37,[17, 50, 9],⟨areaIndex (4,7,9),true,(169587/500000)⟩⟩, .regular ⟨.polynomial 38,[17],⟨areaIndex (1,2,5),true,(72093/200000)⟩⟩,
   .regular ⟨.polynomial 39,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[51, 29, 31, 79, 83, 71, 17],⟨areaIndex (1,7,8),true,(21921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[51, 3, 76, 23, 51],⟨areaIndex (0,4,7),false,(447963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[52, 4, 77, 24, 86, 47],⟨areaIndex (1,4,7),false,(414443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[53, 56, 12, 34, 53],⟨areaIndex (0,4,8),false,(494239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,4, false⟩,[54, 57, 13, 35, 85, 47],⟨areaIndex (2,4,8),false,(211021/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(211021/500000)⟩, ⟨areaIndex (0,4,8),false,(494239/1000000)⟩, ⟨areaIndex (1,4,7),false,(414443/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(447963/1000000)⟩, ⟨areaIndex (1,7,8),true,(21921/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(72093/200000)⟩, ⟨areaIndex (4,7,9),true,(169587/500000)⟩, ⟨areaIndex (3,4,7),true,(21993/62500)⟩,
   ⟨areaIndex (2,8,9),false,(374031/1000000)⟩, ⟨areaIndex (2,4,8),true,(331581/1000000)⟩, ⟨areaIndex (1,8,9),true,(29731/100000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[55, 58, 14, 36, 32, 66],⟨areaIndex (2,8,9),true,(246439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[16, 18, 81, 19, 92, 14, 79],⟨areaIndex (1,2,7),true,(127861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[56, 23, 78, 0, 89, 18, 86],⟨areaIndex (0,7,8),true,(24249/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,3,4, false⟩,[53, 61, 14, 38, 80, 15],⟨areaIndex (3,4,8),true,(60941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[53, 12, 72, 25, 95, 94, 93],⟨areaIndex (0,1,7),true,(103877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[54, 1, 15, 24, 96, 95, 94],⟨areaIndex (0,1,8),true,(25053/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 31, 71, 74, 92, 22],⟨areaIndex (0,2,7),true,(60701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[7, 32, 72, 75, 78, 26],⟨areaIndex (2,3,7),true,(23177/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[56, 66, 7, 18, 94, 90],⟨areaIndex (0,4,8),true,(15863/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,7, true⟩,[57, 67, 8, 19, 2, 12, 89],⟨areaIndex (0,7,8),false,(78527/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[58, 68, 9, 20, 42, 65],⟨areaIndex (0,8,9),false,(395147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[59, 69, 10, 21, 89, 61],⟨areaIndex (1,8,9),false,(408019/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(408019/1000000)⟩, ⟨areaIndex (0,8,9),false,(395147/1000000)⟩, ⟨areaIndex (0,7,8),false,(78527/500000)⟩,
   ⟨areaIndex (0,4,8),true,(15863/50000)⟩, ⟨areaIndex (2,3,7),true,(23177/125000)⟩, ⟨areaIndex (0,2,7),true,(60701/500000)⟩,
   ⟨areaIndex (0,1,8),true,(25053/200000)⟩, ⟨areaIndex (0,1,7),true,(103877/1000000)⟩, ⟨areaIndex (3,4,8),true,(60941/500000)⟩,
   ⟨areaIndex (0,7,8),true,(24249/200000)⟩, ⟨areaIndex (1,2,7),true,(127861/1000000)⟩, ⟨areaIndex (2,8,9),true,(246439/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[60, 70, 11, 22, 83, 24],⟨areaIndex (3,4,8),true,(1867/12500)⟩⟩, .regular ⟨.polynomial 0,[10, 38],⟨areaIndex (0,4,9),true,(193419/250000)⟩⟩,
   .regular ⟨.polynomial 1,[79, 31],⟨areaIndex (2,4,9),true,(700443/1000000)⟩⟩, .regular ⟨.polynomial 40,[8, 12, 80],⟨areaIndex (0,2,8),true,(335647/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[13, 96, 33],⟨areaIndex (0,8,9),true,(157419/500000)⟩⟩, .regular ⟨.polynomial 41,[6, 14, 97],⟨areaIndex (7,8,9),false,(90451/500000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 94, 10],⟨areaIndex (1,2,3),true,(406277/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 79, 44],⟨areaIndex (3,4,7),true,(387941/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 100, 6, 17, 9],⟨areaIndex (0,4,7),true,(312059/1000000)⟩⟩, .regular ⟨.polynomial 45,[110, 97, 16, 98, 23],⟨areaIndex (0,1,3),true,(100667/500000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 59, 28, 93, 27],⟨areaIndex (1,2,4),true,(5051/15625)⟩⟩, .regular ⟨.polynomial 7,[91, 22, 8, 88, 23],⟨areaIndex (2,7,9),true,(52163/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(52163/250000)⟩, ⟨areaIndex (1,2,4),true,(5051/15625)⟩, ⟨areaIndex (0,1,3),true,(100667/500000)⟩,
   ⟨areaIndex (0,4,7),true,(312059/1000000)⟩, ⟨areaIndex (3,4,7),true,(387941/1000000)⟩, ⟨areaIndex (1,2,3),true,(406277/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(90451/500000)⟩, ⟨areaIndex (0,8,9),true,(157419/500000)⟩, ⟨areaIndex (0,2,8),true,(335647/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(700443/1000000)⟩, ⟨areaIndex (0,4,9),true,(193419/250000)⟩, ⟨areaIndex (3,4,8),true,(1867/12500)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[113, 9, 10, 1, 74],⟨areaIndex (0,2,4),true,(362443/1000000)⟩⟩, .regular ⟨.polynomial 10,[0, 83, 11, 35, 73],⟨areaIndex (0,4,8),true,(181717/500000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 51, 5, 30, 16],⟨areaIndex (1,4,7),true,(78517/250000)⟩⟩, .regular ⟨.polynomial 49,[22, 34, 107, 0, 30],⟨areaIndex (1,7,9),true,(35963/250000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 4, 0, 93, 10],⟨areaIndex (1,2,7),true,(200371/1000000)⟩⟩, .regular ⟨.polynomial 50,[105, 36, 1, 9, 31],⟨areaIndex (3,7,9),true,(210763/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 37, 2, 55, 32],⟨areaIndex (7,8,9),true,(140229/1000000)⟩⟩, .regular ⟨.polynomial 52,[96, 1, 7, 91, 13],⟨areaIndex (2,3,7),true,(215617/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[26, 92, 116, 36, 22],⟨areaIndex (1,3,8),true,(69539/500000)⟩⟩, .regular ⟨.polynomial 54,[27, 2, 16, 37, 21],⟨areaIndex (0,7,8),true,(1021/8000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 92, 17, 44, 35],⟨areaIndex (2,8,9),true,(13719/50000)⟩⟩, .regular ⟨.polynomial 56,[1, 0, 18, 100, 17],⟨areaIndex (0,2,8),true,(88857/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(88857/250000)⟩, ⟨areaIndex (2,8,9),true,(13719/50000)⟩, ⟨areaIndex (0,7,8),true,(1021/8000)⟩,
   ⟨areaIndex (1,3,8),true,(69539/500000)⟩, ⟨areaIndex (2,3,7),true,(215617/1000000)⟩, ⟨areaIndex (7,8,9),true,(140229/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(210763/1000000)⟩, ⟨areaIndex (1,2,7),true,(200371/1000000)⟩, ⟨areaIndex (1,7,9),true,(35963/250000)⟩,
   ⟨areaIndex (1,4,7),true,(78517/250000)⟩, ⟨areaIndex (0,4,8),true,(181717/500000)⟩, ⟨areaIndex (0,2,4),true,(362443/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[46, 5, 101, 94, 45],⟨areaIndex (4,7,8),true,(147437/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 23, 6, 126, 9, 11, 25],⟨areaIndex (0,4,7),true,(5817/15625)⟩⟩,
   .regular ⟨.polynomial 58,[6, 32, 114, 2, 9, 122, 28],⟨areaIndex (1,2,3),true,(125273/250000)⟩⟩, .regular ⟨.polynomial 59,[1, 6, 2, 17, 13, 115, 29],⟨areaIndex (1,3,4),true,(73389/100000)⟩⟩,
   .regular ⟨.polynomial 19,[47, 18, 120, 0, 26, 116, 43],⟨areaIndex (1,3,9),true,(465419/1000000)⟩⟩, .regular ⟨.polynomial 20,[109, 8, 106, 1, 51, 117, 95],⟨areaIndex (4,7,8),true,(20177/125000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 1, 100, 3, 27, 9, 94],⟨areaIndex (2,8,9),true,(333601/1000000)⟩⟩, .regular ⟨.polynomial 61,[108, 2, 0, 119, 19, 10, 97],⟨areaIndex (7,8,9),true,(148887/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[54, 16, 102, 15, 29, 48, 53],⟨areaIndex (1,4,7),true,(191301/500000)⟩⟩, .regular ⟨.polynomial 22,[54, 47, 55, 17, 103, 16, 30],⟨areaIndex (1,7,8),false,(7913/62500)⟩⟩,
   .regular ⟨.polynomial 62,[1, 0, 4],⟨areaIndex (1,4,8),true,(41741/100000)⟩⟩, .regular ⟨.polynomial 63,[0, 97, 105],⟨areaIndex (1,8,9),false,(76779/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(76779/200000)⟩, ⟨areaIndex (1,4,8),true,(41741/100000)⟩, ⟨areaIndex (1,7,8),false,(7913/62500)⟩,
   ⟨areaIndex (1,4,7),true,(191301/500000)⟩, ⟨areaIndex (7,8,9),true,(148887/1000000)⟩, ⟨areaIndex (2,8,9),true,(333601/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(20177/125000)⟩, ⟨areaIndex (1,3,9),true,(465419/1000000)⟩, ⟨areaIndex (1,3,4),true,(73389/100000)⟩,
   ⟨areaIndex (1,2,3),true,(125273/250000)⟩, ⟨areaIndex (0,4,7),true,(5817/15625)⟩, ⟨areaIndex (4,7,8),true,(147437/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[20, 0, 4],⟨areaIndex (1,7,8),false,(22789/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),false,(22789/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 53) (u := 0)
    (index := areaIndex (1,7,8)) (low := (21921/200000))
    (high := (22789/250000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmpStage0
