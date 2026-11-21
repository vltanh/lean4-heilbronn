module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmpStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(875022699023/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(99826484101/125000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩, ⟨areaIndex (1,3,4),true,(708647/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(79863/500000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(3975791689/31250000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (875022699023/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (303160182401/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (708647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (79863/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (3975791689/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7812690811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation2 : Relation := .fan (0,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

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

def relation14 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 1 2 4 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 2 4 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 7 1 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 7 1 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 8 0 1 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 8 1 3 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 9 1 2 3 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 8 2 3 4 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,2,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,3,4)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,3,4,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (4,7,9) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨7,0,1,8,9⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨8,1,2,4,7⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,1,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 27],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[2, 17],⟨areaIndex (7,8,9),false,(99381/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 38, 11],⟨areaIndex (0,4,9),true,(12529/40000)⟩⟩, .regular ⟨.polynomial 3,[6, 28, 12],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 19, 13],⟨areaIndex (2,4,8),false,(153153/250000)⟩⟩, .regular ⟨.polynomial 4,[6, 25, 14],⟨areaIndex (2,8,9),false,(106653/250000)⟩⟩,
   .regular ⟨.polynomial 5,[52, 35, 50, 38, 9],⟨areaIndex (0,1,3),true,(254053/1000000)⟩⟩, .regular ⟨.polynomial 6,[30, 26, 29, 27, 9],⟨areaIndex (2,8,9),true,(104953/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[29, 0, 27, 24, 3],⟨areaIndex (2,7,9),true,(15161/125000)⟩⟩, .regular ⟨.polynomial 8,[2, 22, 49, 41, 16],⟨areaIndex (1,3,8),true,(108031/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[53, 24, 49, 34, 17],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩, .regular ⟨.polynomial 10,[54, 20, 8, 31, 12],⟨areaIndex (0,4,8),true,(6927/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(6927/50000)⟩, ⟨areaIndex (2,4,5),true,(105933/1000000)⟩, ⟨areaIndex (1,3,8),true,(108031/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(15161/125000)⟩, ⟨areaIndex (2,8,9),true,(104953/1000000)⟩, ⟨areaIndex (0,1,3),true,(254053/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(106653/250000)⟩, ⟨areaIndex (2,4,8),false,(153153/250000)⟩, ⟨areaIndex (1,4,8),false,(104461/200000)⟩,
   ⟨areaIndex (0,4,9),true,(12529/40000)⟩, ⟨areaIndex (7,8,9),false,(99381/500000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[47, 21, 40, 32, 13],⟨areaIndex (1,4,8),true,(261053/1000000)⟩⟩, .regular ⟨.polynomial 12,[37, 22, 33, 25, 14],⟨areaIndex (3,4,8),true,(113307/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[41, 5, 40, 30, 12],⟨areaIndex (1,2,7),true,(12533/125000)⟩⟩, .regular ⟨.polynomial 14,[48, 24, 40, 34, 18],⟨areaIndex (2,8,9),true,(226181/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[36, 60, 25, 63, 0, 62, 17],⟨areaIndex (0,1,8),true,(27647/200000)⟩⟩, .regular ⟨.polynomial 16,[38, 7, 33, 49, 37, 47, 22],⟨areaIndex (4,7,8),true,(146827/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 8, 34, 50, 38, 48, 17],⟨areaIndex (1,2,3),true,(43257/125000)⟩⟩, .regular ⟨.polynomial 17,[37, 9, 35, 50, 36, 49, 24],⟨areaIndex (5,7,8),true,(66557/500000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 46, 29, 5, 39, 47, 14],⟨areaIndex (1,4,7),true,(233967/1000000)⟩⟩, .regular ⟨.polynomial 19,[53, 37, 7, 6, 11, 42, 17],⟨areaIndex (2,3,7),true,(83583/500000)⟩⟩,
   .regular ⟨.polynomial 20,[31, 7, 47, 43, 50, 38, 18],⟨areaIndex (2,7,9),true,(95551/500000)⟩⟩, .regular ⟨.polynomial 21,[69, 33, 51, 63, 67, 9, 29],⟨areaIndex (1,3,8),true,(120417/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(120417/1000000)⟩, ⟨areaIndex (2,7,9),true,(95551/500000)⟩, ⟨areaIndex (2,3,7),true,(83583/500000)⟩,
   ⟨areaIndex (1,4,7),true,(233967/1000000)⟩, ⟨areaIndex (5,7,8),true,(66557/500000)⟩, ⟨areaIndex (1,2,3),true,(43257/125000)⟩,
   ⟨areaIndex (4,7,8),true,(146827/1000000)⟩, ⟨areaIndex (0,1,8),true,(27647/200000)⟩, ⟨areaIndex (2,8,9),true,(226181/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12533/125000)⟩, ⟨areaIndex (3,4,8),true,(113307/1000000)⟩, ⟨areaIndex (1,4,8),true,(261053/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[54, 33, 50, 10, 53, 6, 20],⟨areaIndex (3,7,9),true,(23033/200000)⟩⟩, .regular ⟨.polynomial 23,[6, 34, 1, 44, 59, 37, 28],⟨areaIndex (2,3,8),true,(79223/500000)⟩⟩,
   .regular ⟨.polynomial 24,[38, 42, 45, 37, 48, 8, 28],⟨areaIndex (7,8,9),true,(100727/1000000)⟩⟩, .regular ⟨.polynomial 25,[69, 64, 4],⟨areaIndex (0,2,9),true,(188551/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 60, 30],⟨areaIndex (1,2,4),true,(96259/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 59, 7],⟨areaIndex (1,2,3),true,(36043/100000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 57, 46],⟨areaIndex (1,2,8),true,(35783/125000)⟩⟩, .regular ⟨.polynomial 29,[63, 60, 34],⟨areaIndex (3,4,9),true,(46671/500000)⟩⟩,
   .regular ⟨.polynomial 30,[62, 58, 7],⟨areaIndex (1,3,9),true,(60233/200000)⟩⟩, .regular ⟨.polynomial 31,[54, 49, 15],⟨areaIndex (2,4,8),true,(332827/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[0, 35, 43],⟨areaIndex (2,8,9),false,(74557/200000)⟩⟩, .regular ⟨.polynomial 33,[53, 51, 15],⟨areaIndex (2,5,8),true,(159557/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(159557/500000)⟩, ⟨areaIndex (2,8,9),false,(74557/200000)⟩, ⟨areaIndex (2,4,8),true,(332827/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(60233/200000)⟩, ⟨areaIndex (3,4,9),true,(46671/500000)⟩, ⟨areaIndex (1,2,8),true,(35783/125000)⟩,
   ⟨areaIndex (1,2,3),true,(36043/100000)⟩, ⟨areaIndex (1,2,4),true,(96259/500000)⟩, ⟨areaIndex (0,2,9),true,(188551/500000)⟩,
   ⟨areaIndex (7,8,9),true,(100727/1000000)⟩, ⟨areaIndex (2,3,8),true,(79223/500000)⟩, ⟨areaIndex (3,7,9),true,(23033/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[18, 45, 9],⟨areaIndex (4,7,9),true,(170277/500000)⟩⟩, .regular ⟨.polynomial 35,[7],⟨areaIndex (1,2,5),true,(36043/100000)⟩⟩,
   .regular ⟨.polynomial 36,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 37,[63],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[48, 17, 77, 82, 80, 14, 50],⟨areaIndex (3,7,8),true,(10177/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[48, 27, 29, 81, 86, 71, 20],⟨areaIndex (1,7,8),true,(54409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[49, 28, 30, 82, 86, 9, 70],⟨areaIndex (1,8,9),true,(13171/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[50, 29, 31, 83, 80, 18, 6],⟨areaIndex (7,8,9),true,(24897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[49, 22, 74, 29, 27, 85, 84],⟨areaIndex (0,7,8),true,(6441/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,9, true⟩,[48, 8, 71, 24, 12, 13],⟨areaIndex (3,7,9),true,(124391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[49, 55, 3, 33, 49],⟨areaIndex (1,4,8),false,(47203/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[50, 56, 4, 34, 18, 48],⟨areaIndex (2,4,8),false,(200751/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(200751/500000)⟩, ⟨areaIndex (1,4,8),false,(47203/100000)⟩, ⟨areaIndex (3,7,9),true,(124391/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(6441/50000)⟩, ⟨areaIndex (7,8,9),true,(24897/200000)⟩, ⟨areaIndex (1,8,9),true,(13171/40000)⟩,
   ⟨areaIndex (1,7,8),true,(54409/500000)⟩, ⟨areaIndex (3,7,8),true,(10177/100000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(36043/100000)⟩, ⟨areaIndex (4,7,9),true,(170277/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,5, false⟩,[51, 57, 5, 35, 10, 8, 48],⟨areaIndex (2,5,8),false,(268519/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,2,9, false⟩,[52, 58, 6, 36, 82, 68],⟨areaIndex (2,8,9),true,(53039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[2, 32, 66, 71, 93, 91],⟨areaIndex (0,2,7),true,(122533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 33, 67, 72, 75, 25],⟨areaIndex (2,3,7),true,(49363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,5, true⟩,[4, 34, 68, 73, 41, 16],⟨areaIndex (2,5,7),true,(98453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,4,8, false⟩,[5, 35, 69, 74, 5],⟨areaIndex (4,7,8),false,(107751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[6, 36, 70, 75, 19, 63],⟨areaIndex (7,8,9),false,(178547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[56, 64, 5, 21, 102, 101, 99],⟨areaIndex (0,1,8),true,(43683/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[57, 65, 6, 22, 28, 62],⟨areaIndex (0,8,9),false,(183463/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[58, 66, 7, 23, 27, 61, 24],⟨areaIndex (1,3,8),false,(249969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 38, 74, 5, 20, 27],⟨areaIndex (1,2,7),true,(7181/62500)⟩⟩, .regular ⟨.polynomial 0,[17, 41],⟨areaIndex (1,4,9),true,(152499/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(152499/200000)⟩, ⟨areaIndex (1,2,7),true,(7181/62500)⟩, ⟨areaIndex (1,3,8),false,(249969/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(183463/500000)⟩, ⟨areaIndex (0,1,8),true,(43683/250000)⟩, ⟨areaIndex (7,8,9),false,(178547/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(107751/500000)⟩, ⟨areaIndex (2,5,7),true,(98453/1000000)⟩, ⟨areaIndex (2,3,7),true,(49363/250000)⟩,
   ⟨areaIndex (0,2,7),true,(122533/1000000)⟩, ⟨areaIndex (2,8,9),true,(53039/200000)⟩, ⟨areaIndex (2,5,8),false,(268519/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[76, 19],⟨areaIndex (2,3,4),true,(35081/50000)⟩⟩, .regular ⟨.polynomial 1,[77, 17],⟨areaIndex (2,4,9),true,(144867/200000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 17, 78],⟨areaIndex (0,2,8),true,(344353/1000000)⟩⟩, .regular ⟨.polynomial 40,[4, 93, 11],⟨areaIndex (1,2,3),true,(101337/250000)⟩⟩,
   .regular ⟨.polynomial 41,[94, 90, 18],⟨areaIndex (1,3,9),true,(310391/1000000)⟩⟩, .regular ⟨.polynomial 42,[47, 74, 21],⟨areaIndex (4,7,9),true,(45539/125000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 55, 28, 5, 27],⟨areaIndex (1,2,4),true,(326157/1000000)⟩⟩, .regular ⟨.polynomial 7,[88, 17, 5, 83, 19],⟨areaIndex (2,7,9),true,(45841/200000)⟩⟩,
   .regular ⟨.polynomial 11,[1, 77, 8, 34, 69],⟨areaIndex (1,4,8),true,(88939/250000)⟩⟩, .regular ⟨.polynomial 12,[8, 78, 35, 37, 70],⟨areaIndex (3,4,8),true,(60303/500000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 96, 107, 28, 15],⟨areaIndex (0,1,7),true,(61889/500000)⟩⟩, .regular ⟨.polynomial 13,[29, 3, 97, 87, 16],⟨areaIndex (1,2,7),true,(188133/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(188133/1000000)⟩, ⟨areaIndex (0,1,7),true,(61889/500000)⟩, ⟨areaIndex (3,4,8),true,(60303/500000)⟩,
   ⟨areaIndex (1,4,8),true,(88939/250000)⟩, ⟨areaIndex (2,7,9),true,(45841/200000)⟩, ⟨areaIndex (1,2,4),true,(326157/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(45539/125000)⟩, ⟨areaIndex (1,3,9),true,(310391/1000000)⟩, ⟨areaIndex (1,2,3),true,(101337/250000)⟩,
   ⟨areaIndex (0,2,8),true,(344353/1000000)⟩, ⟨areaIndex (2,4,9),true,(144867/200000)⟩, ⟨areaIndex (2,3,4),true,(35081/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[16, 82, 112, 29, 14],⟨areaIndex (0,8,9),true,(187513/1000000)⟩⟩, .regular ⟨.polynomial 45,[17, 83, 113, 30, 16],⟨areaIndex (1,3,8),true,(1996/15625)⟩⟩,
   .regular ⟨.polynomial 46,[11, 83, 1, 40, 39],⟨areaIndex (0,4,8),true,(6333/25000)⟩⟩, .regular ⟨.polynomial 47,[6, 91, 33, 41, 21],⟨areaIndex (1,2,8),true,(80397/250000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 85, 33, 42, 41],⟨areaIndex (1,4,8),true,(5847/15625)⟩⟩, .regular ⟨.polynomial 49,[43, 36, 93, 7, 23],⟨areaIndex (2,3,8),true,(209223/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 87, 44, 88, 43],⟨areaIndex (3,4,8),true,(135227/1000000)⟩⟩, .regular ⟨.polynomial 16,[100, 5, 95, 111, 45, 109, 84],⟨areaIndex (4,7,8),true,(156681/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 106, 89, 8, 18, 38, 45],⟨areaIndex (1,4,7),true,(341403/1000000)⟩⟩, .regular ⟨.polynomial 22,[111, 90, 107, 2, 16, 1, 34],⟨areaIndex (3,7,9),true,(147993/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 119, 108],⟨areaIndex (0,1,9),true,(154889/500000)⟩⟩, .regular ⟨.polynomial 28,[11, 41, 99],⟨areaIndex (1,2,8),true,(389951/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(389951/1000000)⟩, ⟨areaIndex (0,1,9),true,(154889/500000)⟩, ⟨areaIndex (3,7,9),true,(147993/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(341403/1000000)⟩, ⟨areaIndex (4,7,8),true,(156681/1000000)⟩, ⟨areaIndex (3,4,8),true,(135227/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(209223/1000000)⟩, ⟨areaIndex (1,4,8),true,(5847/15625)⟩, ⟨areaIndex (1,2,8),true,(80397/250000)⟩,
   ⟨areaIndex (0,4,8),true,(6333/25000)⟩, ⟨areaIndex (1,3,8),true,(1996/15625)⟩, ⟨areaIndex (0,8,9),true,(187513/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 30,[114, 110, 2],⟨areaIndex (1,3,9),true,(333993/1000000)⟩⟩, .regular ⟨.polynomial 52,[4, 111, 19],⟨areaIndex (1,4,9),true,(159743/200000)⟩⟩,
   .regular ⟨.polynomial 31,[107, 102, 6],⟨areaIndex (2,4,8),true,(342681/1000000)⟩⟩, .regular ⟨.polynomial 32,[0, 88, 96],⟨areaIndex (2,8,9),false,(362931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[95, 9, 13, 128, 5, 3, 2],⟨areaIndex (1,8,9),true,(186023/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(186023/500000)⟩, ⟨areaIndex (2,8,9),false,(362931/1000000)⟩, ⟨areaIndex (2,4,8),true,(342681/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(159743/200000)⟩, ⟨areaIndex (1,3,9),true,(333993/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,9,4), 8,2,8, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (1,8,9),true,(186023/500000)⟩,
   ⟨areaIndex (1,4,8),true,(5847/15625)⟩, ⟨areaIndex (1,2,8),true,(389951/1000000)⟩, ⟨areaIndex (2,4,8),true,(342681/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(362931/1000000)⟩]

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
  have hsub : zeroInputs.all (state7.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb8 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-7967140197/894305000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmpStage0
