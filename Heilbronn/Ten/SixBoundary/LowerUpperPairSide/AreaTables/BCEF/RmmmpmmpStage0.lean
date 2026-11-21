module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((461863/1000000),(881577/1000000)), ((60673/100000),(907/1000)), ((21139/200000),(83737/100000)), ((60673/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(783279/1000000)), ((119863/1000000),(56143/100000)), ((269773/1000000),(907/1000)), ((35959/100000),(801157/1000000)), ((127103/200000),(1)), ((119863/1000000),(367091/500000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(876278216359/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60673/100000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(115459203/1000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (876278216359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60673/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (115459203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,3,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨7,1,4,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,1,4,7,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,0,3,4,7⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 2 0 3 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 4 5 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 5 7 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 3 8 0 4 7 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 7 8 0 1 4 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 2 3 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,1,3,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,4,7,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (4,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def terms38 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,2,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,2,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 9 2 3 7 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 2 4 0 1 3 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 4 0 3 7 8

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .six 2 4 3 7 8 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 3 7 2 4 8 9

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (3,4,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((1),[(3,4,8),(3,4,5)]), ((-1023/1000),[(3,4,8)]), ((1023/1000),[(3,5,8)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms60 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation61 : Relation := .fan (1,3,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 5 1 3 4 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 0 3 7 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,3,4,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 2 4 0 3 7 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,7,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,2,4,5)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,4,5,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,4,7,9)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (0,2,8) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 1 3 0 4 7 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 8 0 3 7 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,2,3,8)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,3,5,8)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (0,3,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (0,8,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (4,7,9) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨7,0,3,4,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨7,3,4,8,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   clause60_holds S hs,
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 11],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 42, 37],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 11],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 39, 11],⟨areaIndex (0,4,8),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 44, 53, 48, 10],⟨areaIndex (0,1,9),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 5,[51, 42, 49, 47, 9],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[10, 3, 49, 43, 44],⟨areaIndex (0,3,7),false,(560859/1000000)⟩⟩, .regular ⟨.polynomial 7,[57, 30, 53, 41, 9],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 29, 2, 33, 13],⟨areaIndex (2,3,7),true,(6891/62500)⟩⟩, .regular ⟨.polynomial 9,[55, 20, 50, 0, 2],⟨areaIndex (2,3,8),true,(133359/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[52, 33, 50, 1, 16],⟨areaIndex (3,7,9),true,(23009/200000)⟩⟩, .regular ⟨.polynomial 11,[52, 0, 51, 22, 4],⟨areaIndex (3,8,9),true,(134153/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134153/1000000)⟩, ⟨areaIndex (3,7,9),true,(23009/200000)⟩, ⟨areaIndex (2,3,8),true,(133359/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6891/62500)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,3,7),false,(560859/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(114959/1000000)⟩, ⟨areaIndex (0,1,9),true,(101599/1000000)⟩, ⟨areaIndex (0,4,8),false,(508137/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (7,8,9),false,(187287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 21, 49, 26, 9],⟨areaIndex (3,7,9),true,(51063/250000)⟩⟩, .regular ⟨.polynomial 13,[41, 22, 40, 23, 12],⟨areaIndex (1,4,7),true,(184721/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 1, 30, 25, 13],⟨areaIndex (2,3,7),true,(36901/250000)⟩⟩, .regular ⟨.polynomial 15,[56, 41, 51, 45, 13],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 24, 52, 36, 12],⟨areaIndex (2,8,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 17,[45, 25, 43, 27, 16],⟨areaIndex (1,4,8),true,(184721/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 26, 6, 28, 17],⟨areaIndex (3,4,8),true,(28199/250000)⟩⟩, .regular ⟨.polynomial 19,[59, 28, 56, 32, 22],⟨areaIndex (3,7,9),true,(114911/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 54, 0, 70, 57, 55, 24],⟨areaIndex (1,2,7),true,(2327/25000)⟩⟩, .regular ⟨.polynomial 21,[43, 52, 40, 54, 42, 53, 23],⟨areaIndex (4,5,7),true,(1951/12500)⟩⟩,
   .regular ⟨.polynomial 22,[41, 52, 39, 54, 40, 53, 24],⟨areaIndex (5,7,8),true,(26231/200000)⟩⟩, .regular ⟨.polynomial 23,[32, 64, 60, 4, 61, 34, 20],⟨areaIndex (3,8,9),true,(49681/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(49681/250000)⟩, ⟨areaIndex (5,7,8),true,(26231/200000)⟩, ⟨areaIndex (4,5,7),true,(1951/12500)⟩,
   ⟨areaIndex (1,2,7),true,(2327/25000)⟩, ⟨areaIndex (3,7,9),true,(114911/500000)⟩, ⟨areaIndex (3,4,8),true,(28199/250000)⟩,
   ⟨areaIndex (1,4,8),true,(184721/1000000)⟩, ⟨areaIndex (2,8,9),true,(51063/500000)⟩, ⟨areaIndex (0,1,8),true,(31251/250000)⟩,
   ⟨areaIndex (2,3,7),true,(36901/250000)⟩, ⟨areaIndex (1,4,7),true,(184721/1000000)⟩, ⟨areaIndex (3,7,9),true,(51063/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[72, 31, 62, 52, 19, 34, 24],⟨areaIndex (0,7,8),true,(46863/500000)⟩⟩, .regular ⟨.polynomial 25,[48, 0, 65, 42, 17, 36, 31],⟨areaIndex (7,8,9),true,(18653/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 67, 56],⟨areaIndex (0,1,3),true,(77751/250000)⟩⟩, .regular ⟨.polynomial 27,[68, 2, 38],⟨areaIndex (0,3,7),true,(139863/500000)⟩⟩,
   .regular ⟨.polynomial 28,[32, 65, 8],⟨areaIndex (0,3,7),false,(92863/200000)⟩⟩, .regular ⟨.polynomial 29,[70, 33, 5],⟨areaIndex (0,8,9),false,(495413/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[9, 58, 47],⟨areaIndex (1,2,8),true,(6977/25000)⟩⟩, .regular ⟨.polynomial 31,[61, 13, 12],⟨areaIndex (1,3,4),true,(390517/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 52, 13],⟨areaIndex (2,3,4),true,(67831/200000)⟩⟩, .regular ⟨.polynomial 33,[54, 52, 11],⟨areaIndex (2,4,5),true,(1069/3125)⟩⟩,
   .regular ⟨.polynomial 34,[54, 17, 42],⟨areaIndex (2,4,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 35,[54, 52, 12],⟨areaIndex (2,5,8),true,(63431/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(63431/200000)⟩, ⟨areaIndex (2,4,9),true,(144063/500000)⟩, ⟨areaIndex (2,4,5),true,(1069/3125)⟩,
   ⟨areaIndex (2,3,4),true,(67831/200000)⟩, ⟨areaIndex (1,3,4),true,(390517/1000000)⟩, ⟨areaIndex (1,2,8),true,(6977/25000)⟩,
   ⟨areaIndex (0,8,9),false,(495413/1000000)⟩, ⟨areaIndex (0,3,7),false,(92863/200000)⟩, ⟨areaIndex (0,3,7),true,(139863/500000)⟩,
   ⟨areaIndex (0,1,3),true,(77751/250000)⟩, ⟨areaIndex (7,8,9),true,(18653/200000)⟩, ⟨areaIndex (0,7,8),true,(46863/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[17, 47, 46],⟨areaIndex (3,4,7),true,(74699/250000)⟩⟩, .regular ⟨.polynomial 37,[47, 45, 11],⟨areaIndex (4,7,9),true,(55853/200000)⟩⟩,
   .support 38 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [1, 9] ⟨areaIndex (0,3,4),true,(163179/1000000)⟩, .regular ⟨.polynomial 39,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[64],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 40,[8],⟨areaIndex (2,4,5),false,(132169/200000)⟩⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (2,3,4),false,(2056/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[49, 28, 15, 37, 82, 9, 58],⟨areaIndex (4,5,7),true,(42807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[15, 55, 19, 85, 90, 29],⟨areaIndex (2,3,8),true,(168569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[49, 25, 82, 17, 91, 37],⟨areaIndex (0,2,7),true,(59737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[50, 26, 83, 18, 7, 84],⟨areaIndex (0,4,7),true,(265907/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[51, 27, 84, 19, 50, 60],⟨areaIndex (4,7,9),false,(226193/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(226193/500000)⟩, ⟨areaIndex (0,4,7),true,(265907/1000000)⟩, ⟨areaIndex (0,2,7),true,(59737/500000)⟩,
   ⟨areaIndex (2,3,8),true,(168569/1000000)⟩, ⟨areaIndex (4,5,7),true,(42807/250000)⟩, ⟨areaIndex (2,3,4),false,(2056/3125)⟩,
   ⟨areaIndex (2,4,5),false,(132169/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,3,4),true,(163179/1000000)⟩, ⟨areaIndex (4,7,9),true,(55853/200000)⟩, ⟨areaIndex (3,4,7),true,(74699/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[51, 10, 85, 1, 9, 52],⟨areaIndex (0,3,7),false,(218483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[52, 11, 86, 2, 52],⟨areaIndex (0,4,7),false,(15871/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,9, false⟩,[53, 12, 87, 3, 45, 79],⟨areaIndex (1,7,9),true,(3299/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[54, 13, 88, 4, 91, 64],⟨areaIndex (3,7,9),true,(230031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 26, 89, 27, 102, 21, 86],⟨areaIndex (1,2,7),true,(127931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[13, 65, 17, 8, 103, 26, 100],⟨areaIndex (0,1,8),true,(16923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 10, 73, 75, 11, 13],⟨areaIndex (3,4,7),false,(515807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[0, 65, 66, 36, 27, 8],⟨areaIndex (0,7,8),true,(98377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[1, 66, 67, 37, 79, 21, 72],⟨areaIndex (2,8,9),true,(128181/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 67],⟨areaIndex (0,4,9),true,(698227/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 99, 88],⟨areaIndex (0,1,3),true,(35523/100000)⟩⟩, .regular ⟨.polynomial 43,[13, 12, 80],⟨areaIndex (0,2,4),true,(478381/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(478381/1000000)⟩, ⟨areaIndex (0,1,3),true,(35523/100000)⟩, ⟨areaIndex (0,4,9),true,(698227/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(128181/1000000)⟩, ⟨areaIndex (0,7,8),true,(98377/1000000)⟩, ⟨areaIndex (3,4,7),false,(515807/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(16923/100000)⟩, ⟨areaIndex (1,2,7),true,(127931/1000000)⟩, ⟨areaIndex (3,7,9),true,(230031/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(3299/31250)⟩, ⟨areaIndex (0,4,7),false,(15871/31250)⟩, ⟨areaIndex (0,3,7),false,(218483/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 44,[101, 4, 71],⟨areaIndex (0,3,7),true,(284377/1000000)⟩⟩, .regular ⟨.polynomial 45,[8, 47, 82],⟨areaIndex (1,2,4),true,(101413/250000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 90, 79],⟨areaIndex (1,2,8),true,(313931/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 83, 44],⟨areaIndex (2,3,4),true,(74873/200000)⟩⟩,
   .regular ⟨.polynomial 48,[85, 83, 20],⟨areaIndex (2,4,5),true,(89307/250000)⟩⟩, .regular ⟨.polynomial 49,[85, 8, 73],⟨areaIndex (2,4,9),true,(314181/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[116, 106, 7, 58, 72],⟨areaIndex (0,1,9),true,(114529/1000000)⟩⟩, .regular ⟨.polynomial 5,[113, 104, 59, 6, 71],⟨areaIndex (0,2,7),true,(120097/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[4, 87, 92, 89, 26],⟨areaIndex (2,3,7),true,(150349/1000000)⟩⟩, .regular ⟨.polynomial 9,[115, 80, 110, 0, 20],⟨areaIndex (2,3,8),true,(179703/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[98, 32, 19, 80, 69],⟨areaIndex (1,4,7),true,(95547/500000)⟩⟩, .regular ⟨.polynomial 18,[82, 79, 47, 81, 70],⟨areaIndex (3,4,8),true,(144859/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(144859/1000000)⟩, ⟨areaIndex (1,4,7),true,(95547/500000)⟩, ⟨areaIndex (2,3,8),true,(179703/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(150349/1000000)⟩, ⟨areaIndex (0,2,7),true,(120097/1000000)⟩, ⟨areaIndex (0,1,9),true,(114529/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(314181/1000000)⟩, ⟨areaIndex (2,4,5),true,(89307/250000)⟩, ⟨areaIndex (2,3,4),true,(74873/200000)⟩,
   ⟨areaIndex (1,2,8),true,(313931/1000000)⟩, ⟨areaIndex (1,2,4),true,(101413/250000)⟩, ⟨areaIndex (0,3,7),true,(284377/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[5, 6, 14, 106, 72],⟨areaIndex (0,2,9),true,(22569/200000)⟩⟩, .regular ⟨.polynomial 52,[84, 0, 90, 113, 3, 110, 43],⟨areaIndex (2,3,7),true,(46299/250000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 105, 93, 42, 95, 106, 76],⟨areaIndex (4,5,7),true,(181507/1000000)⟩⟩, .regular ⟨.polynomial 22,[94, 105, 92, 107, 39, 106, 77],⟨areaIndex (5,7,8),true,(34067/250000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 96, 106, 16, 117, 14, 33],⟨areaIndex (0,1,8),true,(7007/40000)⟩⟩, .regular ⟨.polynomial 54,[16, 97, 88, 17, 118, 98, 34],⟨areaIndex (0,7,8),true,(24193/200000)⟩⟩,
   .regular ⟨.polynomial 55,[89, 12, 54, 99, 26, 98, 35],⟨areaIndex (7,8,9),true,(105017/1000000)⟩⟩, .regular ⟨.polynomial 56,[99, 27, 87, 5, 13, 90, 24],⟨areaIndex (2,8,9),true,(16439/125000)⟩⟩,
   .regular ⟨.polynomial 23,[42, 121, 117, 8, 22, 91, 30],⟨areaIndex (3,8,9),true,(205521/1000000)⟩⟩, .regular ⟨.polynomial 26,[4, 122, 111],⟨areaIndex (0,1,3),true,(14447/40000)⟩⟩,
   .regular ⟨.polynomial 27,[123, 4, 93],⟨areaIndex (0,3,7),true,(61393/200000)⟩⟩, .regular ⟨.polynomial 28,[0, 87, 120],⟨areaIndex (3,7,9),false,(96793/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(96793/250000)⟩, ⟨areaIndex (0,3,7),true,(61393/200000)⟩, ⟨areaIndex (0,1,3),true,(14447/40000)⟩,
   ⟨areaIndex (3,8,9),true,(205521/1000000)⟩, ⟨areaIndex (2,8,9),true,(16439/125000)⟩, ⟨areaIndex (7,8,9),true,(105017/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(24193/200000)⟩, ⟨areaIndex (0,1,8),true,(7007/40000)⟩, ⟨areaIndex (5,7,8),true,(34067/250000)⟩,
   ⟨areaIndex (4,5,7),true,(181507/1000000)⟩, ⟨areaIndex (2,3,7),true,(46299/250000)⟩, ⟨areaIndex (0,2,9),true,(22569/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[125, 88, 3],⟨areaIndex (0,8,9),false,(61077/125000)⟩⟩, .regular ⟨.polynomial 57,[32, 116, 11],⟨areaIndex (1,2,3),true,(406127/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 106, 14],⟨areaIndex (2,3,4),true,(208781/500000)⟩⟩, .regular ⟨.polynomial 33,[108, 106, 12],⟨areaIndex (2,4,5),true,(367507/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[108, 8, 96],⟨areaIndex (2,4,9),true,(39689/125000)⟩⟩, .regular ⟨.polynomial 35,[108, 106, 13],⟨areaIndex (2,5,8),true,(80567/250000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 101, 100],⟨areaIndex (3,4,7),true,(330859/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 39, 43],⟨areaIndex (3,4,9),true,(13563/125000)⟩⟩,
   .regular ⟨.polynomial 37,[102, 100, 13],⟨areaIndex (4,7,9),true,(291017/1000000)⟩⟩, .support 38 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [2, 44] ⟨areaIndex (0,3,4),true,(37907/200000)⟩,
   .support 59 ⟨areaIndex (3,4,8), areaIndex (3,4,5), areaIndex (3,5,8), (1023/1000)⟩ [22, 53] ⟨areaIndex (3,5,8),true,(12691/125000)⟩, .regular ⟨.polynomial 60,[9],⟨areaIndex (1,2,5),true,(406127/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(406127/1000000)⟩, ⟨areaIndex (3,5,8),true,(12691/125000)⟩, ⟨areaIndex (0,3,4),true,(37907/200000)⟩,
   ⟨areaIndex (4,7,9),true,(291017/1000000)⟩, ⟨areaIndex (3,4,9),true,(13563/125000)⟩, ⟨areaIndex (3,4,7),true,(330859/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(80567/250000)⟩, ⟨areaIndex (2,4,9),true,(39689/125000)⟩, ⟨areaIndex (2,4,5),true,(367507/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(208781/500000)⟩, ⟨areaIndex (1,2,3),true,(406127/1000000)⟩, ⟨areaIndex (0,8,9),false,(61077/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 40,[9],⟨areaIndex (2,4,5),false,(291219/500000)⟩⟩, .regular ⟨.polynomial 40,[9],⟨areaIndex (2,3,4),false,(632493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[104, 24, 15, 30, 137, 10, 113],⟨areaIndex (4,5,7),true,(18761/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[50, 110, 21, 140, 145, 25],⟨areaIndex (2,3,8),true,(2339/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[104, 48, 137, 17, 146, 27],⟨areaIndex (0,2,7),true,(63001/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[105, 49, 138, 18, 7, 43],⟨areaIndex (0,4,7),true,(58937/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[106, 50, 139, 19, 105, 10],⟨areaIndex (4,7,9),false,(420097/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[106, 10, 140, 1, 9, 107],⟨areaIndex (0,3,7),false,(423671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[107, 11, 141, 2, 107],⟨areaIndex (0,4,7),false,(12403/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[108, 12, 142, 3, 145, 13],⟨areaIndex (3,7,9),true,(48187/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[21, 27, 143, 28, 156, 43, 140],⟨areaIndex (1,2,7),true,(2701/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[67, 12, 17, 7, 157, 25, 154],⟨areaIndex (0,1,8),true,(37657/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(37657/200000)⟩, ⟨areaIndex (1,2,7),true,(2701/20000)⟩, ⟨areaIndex (3,7,9),true,(48187/200000)⟩,
   ⟨areaIndex (0,4,7),false,(12403/25000)⟩, ⟨areaIndex (0,3,7),false,(423671/1000000)⟩, ⟨areaIndex (4,7,9),false,(420097/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(58937/200000)⟩, ⟨areaIndex (0,2,7),true,(63001/500000)⟩, ⟨areaIndex (2,3,8),true,(2339/12500)⟩,
   ⟨areaIndex (4,5,7),true,(18761/100000)⟩, ⟨areaIndex (2,3,4),false,(632493/1000000)⟩, ⟨areaIndex (2,4,5),false,(291219/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 9, 127, 129, 10, 67],⟨areaIndex (3,4,7),false,(479369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[0, 119, 120, 37, 132, 20, 125],⟨areaIndex (2,8,9),true,(34139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[7, 31, 118, 120, 39, 139],⟨areaIndex (1,4,8),true,(195939/1000000)⟩⟩, .regular ⟨.polynomial 0,[122, 32],⟨areaIndex (0,3,9),true,(704867/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[34, 122],⟨areaIndex (0,4,9),true,(144163/200000)⟩⟩, .regular ⟨.polynomial 42,[5, 154, 143],⟨areaIndex (0,1,3),true,(74857/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 12, 135],⟨areaIndex (0,2,4),true,(513687/1000000)⟩⟩, .regular ⟨.polynomial 44,[11, 37, 126],⟨areaIndex (0,3,8),false,(104853/500000)⟩⟩,
   .regular ⟨.polynomial 45,[9, 45, 137],⟨areaIndex (1,2,4),true,(52393/125000)⟩⟩, .regular ⟨.polynomial 61,[147, 6, 45],⟨areaIndex (1,3,4),true,(216899/500000)⟩⟩,
   .regular ⟨.polynomial 48,[139, 137, 19],⟨areaIndex (2,4,5),true,(37361/100000)⟩⟩, .regular ⟨.polynomial 49,[139, 9, 127],⟨areaIndex (2,4,9),true,(80639/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(80639/250000)⟩, ⟨areaIndex (2,4,5),true,(37361/100000)⟩, ⟨areaIndex (1,3,4),true,(216899/500000)⟩,
   ⟨areaIndex (1,2,4),true,(52393/125000)⟩, ⟨areaIndex (0,3,8),false,(104853/500000)⟩, ⟨areaIndex (0,2,4),true,(513687/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(74857/200000)⟩, ⟨areaIndex (0,4,9),true,(144163/200000)⟩, ⟨areaIndex (0,3,9),true,(704867/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(195939/1000000)⟩, ⟨areaIndex (2,8,9),true,(34139/250000)⟩, ⟨areaIndex (3,4,7),false,(479369/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 4,[170, 8, 6, 47, 126],⟨areaIndex (0,1,9),true,(121023/1000000)⟩⟩, .regular ⟨.polynomial 9,[167, 132, 162, 47, 17],⟨areaIndex (2,3,8),true,(6031/31250)⟩⟩,
   .regular ⟨.polynomial 11,[163, 16, 10, 133, 18],⟨areaIndex (3,8,9),true,(51903/250000)⟩⟩, .regular ⟨.polynomial 18,[134, 131, 0, 133, 122],⟨areaIndex (3,4,8),true,(149273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 4, 11, 158, 124],⟨areaIndex (0,2,9),true,(7413/62500)⟩⟩, .regular ⟨.polynomial 19,[13, 32, 162, 33, 128],⟨areaIndex (3,7,9),true,(244529/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[137, 1, 143, 14, 4, 163, 41],⟨areaIndex (2,3,7),true,(193467/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 158, 146, 9, 148, 159, 129],⟨areaIndex (4,5,7),true,(94751/500000)⟩⟩,
   .regular ⟨.polynomial 22,[147, 158, 145, 160, 38, 159, 130],⟨areaIndex (5,7,8),true,(136953/1000000)⟩⟩, .regular ⟨.polynomial 53,[15, 149, 159, 14, 170, 12, 31],⟨areaIndex (0,1,8),true,(96097/500000)⟩⟩,
   .regular ⟨.polynomial 54,[47, 150, 141, 15, 171, 151, 32],⟨areaIndex (0,7,8),true,(6717/50000)⟩⟩, .regular ⟨.polynomial 55,[142, 11, 8, 152, 5, 151, 33],⟨areaIndex (7,8,9),true,(113909/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(113909/1000000)⟩, ⟨areaIndex (0,7,8),true,(6717/50000)⟩, ⟨areaIndex (0,1,8),true,(96097/500000)⟩,
   ⟨areaIndex (5,7,8),true,(136953/1000000)⟩, ⟨areaIndex (4,5,7),true,(94751/500000)⟩, ⟨areaIndex (2,3,7),true,(193467/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(244529/1000000)⟩, ⟨areaIndex (0,2,9),true,(7413/62500)⟩, ⟨areaIndex (3,4,8),true,(149273/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(51903/250000)⟩, ⟨areaIndex (2,3,8),true,(6031/31250)⟩, ⟨areaIndex (0,1,9),true,(121023/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 62,[14, 151, 41, 36, 163, 13, 92],⟨areaIndex (1,4,7),true,(28867/125000)⟩⟩, .regular ⟨.polynomial 56,[153, 7, 141, 6, 13, 144, 24],⟨areaIndex (2,8,9),true,(2951/20000)⟩⟩,
   .regular ⟨.polynomial 23,[41, 175, 171, 10, 21, 145, 29],⟨areaIndex (3,8,9),true,(108827/500000)⟩⟩, .regular ⟨.polynomial 63,[52, 143, 172, 11, 23, 145, 51],⟨areaIndex (0,4,8),true,(278901/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 177, 166],⟨areaIndex (0,1,3),true,(189097/500000)⟩⟩, .regular ⟨.polynomial 64,[21, 1, 13],⟨areaIndex (0,3,4),true,(54617/250000)⟩⟩,
   .regular ⟨.polynomial 27,[179, 7, 149],⟨areaIndex (0,3,7),true,(16017/50000)⟩⟩, .regular ⟨.polynomial 28,[0, 143, 176],⟨areaIndex (3,7,9),false,(373797/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[181, 144, 5],⟨areaIndex (0,8,9),false,(476483/1000000)⟩⟩, .regular ⟨.polynomial 57,[34, 172, 14],⟨areaIndex (1,2,3),true,(421517/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 9, 163],⟨areaIndex (1,2,4),true,(229493/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 163, 19],⟨areaIndex (2,3,4),true,(87053/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(87053/200000)⟩, ⟨areaIndex (1,2,4),true,(229493/500000)⟩, ⟨areaIndex (1,2,3),true,(421517/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(476483/1000000)⟩, ⟨areaIndex (3,7,9),false,(373797/1000000)⟩, ⟨areaIndex (0,3,7),true,(16017/50000)⟩,
   ⟨areaIndex (0,3,4),true,(54617/250000)⟩, ⟨areaIndex (0,1,3),true,(189097/500000)⟩, ⟨areaIndex (0,4,8),true,(278901/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(108827/500000)⟩, ⟨areaIndex (2,8,9),true,(2951/20000)⟩, ⟨areaIndex (1,4,7),true,(28867/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[165, 163, 16],⟨areaIndex (2,4,5),true,(187751/500000)⟩⟩, .regular ⟨.polynomial 34,[165, 11, 153],⟨areaIndex (2,4,9),true,(6671/20000)⟩⟩,
   .regular ⟨.polynomial 35,[165, 163, 17],⟨areaIndex (2,5,8),true,(322953/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 158, 157],⟨areaIndex (3,4,7),true,(335273/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[0, 22, 45],⟨areaIndex (3,4,9),true,(31941/200000)⟩⟩, .regular ⟨.polynomial 37,[159, 157, 17],⟨areaIndex (4,7,9),true,(299909/1000000)⟩⟩,
   .support 59 ⟨areaIndex (3,4,8), areaIndex (3,4,5), areaIndex (3,5,8), (1023/1000)⟩ [26, 109] ⟨areaIndex (3,5,8),true,(52311/500000)⟩, .regular ⟨.polynomial 60,[9],⟨areaIndex (1,2,5),true,(421517/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8],⟨areaIndex (2,4,5),false,(112947/200000)⟩⟩, .regular ⟨.polynomial 40,[8],⟨areaIndex (2,3,4),false,(312249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[160, 27, 15, 53, 193, 9, 169],⟨areaIndex (4,5,7),true,(194607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[51, 166, 24, 196, 201, 28],⟨areaIndex (2,3,8),true,(194807/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(194807/1000000)⟩, ⟨areaIndex (4,5,7),true,(194607/1000000)⟩, ⟨areaIndex (2,3,4),false,(312249/500000)⟩,
   ⟨areaIndex (2,4,5),false,(112947/200000)⟩, ⟨areaIndex (1,2,5),true,(421517/1000000)⟩, ⟨areaIndex (3,5,8),true,(52311/500000)⟩,
   ⟨areaIndex (4,7,9),true,(299909/1000000)⟩, ⟨areaIndex (3,4,9),true,(31941/200000)⟩, ⟨areaIndex (3,4,7),true,(335273/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(322953/1000000)⟩, ⟨areaIndex (2,4,9),true,(6671/20000)⟩, ⟨areaIndex (2,4,5),true,(187751/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[160, 30, 193, 17, 202, 31],⟨areaIndex (0,2,7),true,(26053/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[161, 31, 194, 18, 19, 44],⟨areaIndex (0,4,7),true,(7979/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[162, 32, 195, 19, 161, 9],⟨areaIndex (4,7,9),false,(99773/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[162, 9, 196, 1, 21, 163],⟨areaIndex (0,3,7),false,(412661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[163, 10, 197, 2, 163],⟨areaIndex (0,4,7),false,(121807/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[164, 11, 198, 3, 49, 12],⟨areaIndex (3,7,9),true,(12853/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[122, 11, 15, 6, 212, 25, 209],⟨areaIndex (0,1,8),true,(48637/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 8, 182, 184, 20, 11],⟨areaIndex (1,2,7),true,(29/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 9, 183, 185, 10, 123],⟨areaIndex (3,4,7),false,(469207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[6, 33, 173, 175, 32, 194],⟨areaIndex (1,4,8),true,(13471/62500)⟩⟩,
   .regular ⟨.polynomial 0,[177, 34],⟨areaIndex (0,3,9),true,(713759/1000000)⟩⟩, .regular ⟨.polynomial 41,[36, 177],⟨areaIndex (0,4,9),true,(73419/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(73419/100000)⟩, ⟨areaIndex (0,3,9),true,(713759/1000000)⟩, ⟨areaIndex (1,4,8),true,(13471/62500)⟩,
   ⟨areaIndex (3,4,7),false,(469207/1000000)⟩, ⟨areaIndex (1,2,7),true,(29/200)⟩, ⟨areaIndex (0,1,8),true,(48637/250000)⟩,
   ⟨areaIndex (3,7,9),true,(12853/50000)⟩, ⟨areaIndex (0,4,7),false,(121807/250000)⟩, ⟨areaIndex (0,3,7),false,(412661/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(99773/250000)⟩, ⟨areaIndex (0,4,7),true,(7979/25000)⟩, ⟨areaIndex (0,2,7),true,(26053/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 42,[5, 209, 198],⟨areaIndex (0,1,3),true,(95137/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 11, 190],⟨areaIndex (0,2,4),true,(21697/40000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 39, 181],⟨areaIndex (0,3,8),false,(185321/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 38, 192],⟨areaIndex (1,2,4),true,(58617/125000)⟩⟩,
   .regular ⟨.polynomial 61,[202, 6, 48],⟨areaIndex (1,3,4),true,(457809/1000000)⟩⟩, .regular ⟨.polynomial 47,[17, 193, 49],⟨areaIndex (2,3,4),true,(10927/25000)⟩⟩,
   .regular ⟨.polynomial 48,[195, 193, 19],⟨areaIndex (2,4,5),true,(380607/1000000)⟩⟩, .regular ⟨.polynomial 4,[225, 8, 6, 50, 181],⟨areaIndex (0,1,9),true,(125207/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[4, 195, 24, 197, 23],⟨areaIndex (1,2,7),true,(73319/500000)⟩⟩, .regular ⟨.polynomial 9,[223, 188, 218, 50, 17],⟨areaIndex (2,3,8),true,(40001/200000)⟩⟩,
   .regular ⟨.polynomial 11,[219, 16, 11, 189, 18],⟨areaIndex (3,8,9),true,(21879/100000)⟩⟩, .regular ⟨.polynomial 12,[40, 29, 216, 31, 39],⟨areaIndex (0,4,7),true,(170217/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(170217/500000)⟩, ⟨areaIndex (3,8,9),true,(21879/100000)⟩, ⟨areaIndex (2,3,8),true,(40001/200000)⟩,
   ⟨areaIndex (1,2,7),true,(73319/500000)⟩, ⟨areaIndex (0,1,9),true,(125207/1000000)⟩, ⟨areaIndex (2,4,5),true,(380607/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(10927/25000)⟩, ⟨areaIndex (1,3,4),true,(457809/1000000)⟩, ⟨areaIndex (1,2,4),true,(58617/125000)⟩,
   ⟨areaIndex (0,3,8),false,(185321/1000000)⟩, ⟨areaIndex (0,2,4),true,(21697/40000)⟩, ⟨areaIndex (0,1,3),true,(95137/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 12,[41, 30, 217, 32, 19],⟨areaIndex (3,7,9),true,(130589/500000)⟩⟩, .regular ⟨.polynomial 18,[192, 189, 2, 191, 180],⟨areaIndex (3,4,8),true,(154823/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[6, 36, 14, 216, 182],⟨areaIndex (0,2,9),true,(15381/125000)⟩⟩, .regular ⟨.polynomial 52,[194, 0, 200, 16, 5, 220, 42],⟨areaIndex (2,3,7),true,(40473/200000)⟩⟩,
   .regular ⟨.polynomial 22,[203, 214, 201, 216, 37, 215, 186],⟨areaIndex (5,7,8),true,(27409/200000)⟩⟩, .regular ⟨.polynomial 53,[16, 205, 215, 15, 226, 13, 31],⟨areaIndex (0,1,8),true,(103641/500000)⟩⟩,
   .regular ⟨.polynomial 54,[47, 206, 197, 16, 227, 207, 32],⟨areaIndex (0,7,8),true,(35583/250000)⟩⟩, .regular ⟨.polynomial 67,[48, 41, 224, 13, 20, 208, 47],⟨areaIndex (0,2,4),true,(22887/40000)⟩⟩,
   .regular ⟨.polynomial 55,[199, 42, 9, 209, 7, 208, 34],⟨areaIndex (7,8,9),true,(30287/250000)⟩⟩, .regular ⟨.polynomial 62,[16, 208, 41, 37, 220, 14, 149],⟨areaIndex (1,4,7),true,(241781/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[210, 9, 198, 6, 44, 201, 25],⟨areaIndex (2,8,9),true,(157989/1000000)⟩⟩, .regular ⟨.polynomial 23,[41, 232, 228, 9, 23, 202, 30],⟨areaIndex (3,8,9),true,(28367/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(28367/125000)⟩, ⟨areaIndex (2,8,9),true,(157989/1000000)⟩, ⟨areaIndex (1,4,7),true,(241781/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(30287/250000)⟩, ⟨areaIndex (0,2,4),true,(22887/40000)⟩, ⟨areaIndex (0,7,8),true,(35583/250000)⟩,
   ⟨areaIndex (0,1,8),true,(103641/500000)⟩, ⟨areaIndex (5,7,8),true,(27409/200000)⟩, ⟨areaIndex (2,3,7),true,(40473/200000)⟩,
   ⟨areaIndex (0,2,9),true,(15381/125000)⟩, ⟨areaIndex (3,4,8),true,(154823/1000000)⟩, ⟨areaIndex (3,7,9),true,(130589/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 63,[53, 200, 229, 10, 25, 202, 52],⟨areaIndex (0,4,8),true,(295801/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 234, 223],⟨areaIndex (0,1,3),true,(196641/500000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 1, 12],⟨areaIndex (0,3,4),true,(265303/1000000)⟩⟩, .regular ⟨.polynomial 27,[236, 8, 206],⟨areaIndex (0,3,7),true,(82083/250000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 200, 233],⟨areaIndex (3,7,9),false,(73161/200000)⟩⟩, .regular ⟨.polynomial 29,[238, 201, 5],⟨areaIndex (0,8,9),false,(467201/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 235, 9],⟨areaIndex (0,8,9),true,(1114/3125)⟩⟩, .regular ⟨.polynomial 57,[22, 230, 15],⟨areaIndex (1,2,3),true,(442003/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[23, 10, 221],⟨areaIndex (1,2,4),true,(481419/1000000)⟩⟩, .regular ⟨.polynomial 32,[23, 221, 19],⟨areaIndex (2,3,4),true,(111957/250000)⟩⟩,
   .regular ⟨.polynomial 34,[222, 11, 210],⟨areaIndex (2,4,9),true,(343989/1000000)⟩⟩, .regular ⟨.polynomial 35,[222, 220, 18],⟨areaIndex (2,5,8),true,(64609/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(64609/200000)⟩, ⟨areaIndex (2,4,9),true,(343989/1000000)⟩, ⟨areaIndex (2,3,4),true,(111957/250000)⟩,
   ⟨areaIndex (1,2,4),true,(481419/1000000)⟩, ⟨areaIndex (1,2,3),true,(442003/1000000)⟩, ⟨areaIndex (0,8,9),true,(1114/3125)⟩,
   ⟨areaIndex (0,8,9),false,(467201/1000000)⟩, ⟨areaIndex (3,7,9),false,(73161/200000)⟩, ⟨areaIndex (0,3,7),true,(82083/250000)⟩,
   ⟨areaIndex (0,3,4),true,(265303/1000000)⟩, ⟨areaIndex (0,1,3),true,(196641/500000)⟩, ⟨areaIndex (0,4,8),true,(295801/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[22, 215, 214],⟨areaIndex (3,4,7),true,(340823/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 24, 46],⟨areaIndex (3,4,9),true,(202909/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[216, 214, 17],⟨areaIndex (4,7,9),true,(76787/250000)⟩⟩, .regular ⟨.polynomial 60,[7],⟨areaIndex (1,2,5),true,(442003/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(138043/250000)⟩⟩, .regular ⟨.polynomial 40,[34],⟨areaIndex (2,3,4),false,(619393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[216, 26, 14, 53, 249, 35, 225],⟨areaIndex (4,5,7),true,(12439/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[51, 222, 24, 252, 257, 27],⟨areaIndex (2,3,8),true,(20201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[216, 31, 249, 16, 215, 6],⟨areaIndex (4,7,9),false,(96263/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[216, 6, 250, 33, 18, 217],⟨areaIndex (0,3,7),false,(200619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[217, 7, 251, 34, 217],⟨areaIndex (0,4,7),false,(479989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[218, 8, 252, 35, 48, 9],⟨areaIndex (3,7,9),true,(135263/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(135263/500000)⟩, ⟨areaIndex (0,4,7),false,(479989/1000000)⟩, ⟨areaIndex (0,3,7),false,(200619/500000)⟩,
   ⟨areaIndex (4,7,9),false,(96263/250000)⟩, ⟨areaIndex (2,3,8),true,(20201/100000)⟩, ⟨areaIndex (4,5,7),true,(12439/62500)⟩,
   ⟨areaIndex (2,3,4),false,(619393/1000000)⟩, ⟨areaIndex (2,4,5),false,(138043/250000)⟩, ⟨areaIndex (1,2,5),true,(442003/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(76787/250000)⟩, ⟨areaIndex (3,4,9),true,(202909/1000000)⟩, ⟨areaIndex (3,4,7),true,(340823/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[7, 5, 235, 237, 15, 8],⟨areaIndex (1,2,7),true,(19441/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 6, 236, 238, 7, 176],⟨areaIndex (3,4,7),false,(28893/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, true⟩,[5, 29, 226, 228, 28, 247],⟨areaIndex (1,4,8),true,(45203/200000)⟩⟩, .regular ⟨.polynomial 0,[230, 30],⟨areaIndex (0,3,9),true,(360499/500000)⟩⟩,
   .regular ⟨.polynomial 44,[6, 33, 231],⟨areaIndex (0,3,8),false,(82953/500000)⟩⟩, .regular ⟨.polynomial 44,[7, 262, 232],⟨areaIndex (0,7,8),false,(107619/500000)⟩⟩,
   .regular ⟨.polynomial 3,[29, 23, 230],⟨areaIndex (0,4,9),true,(745281/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 33, 244],⟨areaIndex (1,2,4),true,(490309/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[254, 5, 42],⟨areaIndex (1,3,4),true,(236919/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 245, 43],⟨areaIndex (2,3,4),true,(449833/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[247, 245, 15],⟨areaIndex (2,4,5),true,(6016/15625)⟩⟩, .regular ⟨.polynomial 4,[277, 7, 33, 44, 233],⟨areaIndex (0,1,9),true,(129619/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(129619/1000000)⟩, ⟨areaIndex (2,4,5),true,(6016/15625)⟩, ⟨areaIndex (2,3,4),true,(449833/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(236919/500000)⟩, ⟨areaIndex (1,2,4),true,(490309/1000000)⟩, ⟨areaIndex (0,4,9),true,(745281/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(107619/500000)⟩, ⟨areaIndex (0,3,8),false,(82953/500000)⟩, ⟨areaIndex (0,3,9),true,(360499/500000)⟩,
   ⟨areaIndex (1,4,8),true,(45203/200000)⟩, ⟨areaIndex (3,4,7),false,(28893/62500)⟩, ⟨areaIndex (1,2,7),true,(19441/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 66,[4, 247, 20, 249, 19],⟨areaIndex (1,2,7),true,(6281/40000)⟩⟩, .regular ⟨.polynomial 69,[21, 26, 263, 2, 230],⟨areaIndex (2,5,9),true,(242113/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[251, 0, 27, 249, 21],⟨areaIndex (2,7,9),true,(49357/500000)⟩⟩, .regular ⟨.polynomial 9,[277, 242, 272, 47, 17],⟨areaIndex (2,3,8),true,(207761/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[273, 16, 12, 243, 18],⟨areaIndex (3,8,9),true,(114909/500000)⟩⟩, .regular ⟨.polynomial 71,[37, 2, 270, 49, 36],⟨areaIndex (0,2,7),true,(140049/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[38, 27, 271, 29, 37],⟨areaIndex (0,4,7),true,(90583/250000)⟩⟩, .regular ⟨.polynomial 12,[39, 28, 272, 30, 20],⟨areaIndex (3,7,9),true,(276137/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[277, 246, 43, 247, 14],⟨areaIndex (3,4,8),true,(167993/1000000)⟩⟩, .regular ⟨.polynomial 51,[9, 34, 14, 271, 237],⟨areaIndex (0,2,9),true,(127359/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[249, 0, 255, 18, 6, 275, 40],⟨areaIndex (2,3,7),true,(52557/250000)⟩⟩, .regular ⟨.polynomial 22,[258, 269, 256, 271, 35, 270, 241],⟨areaIndex (5,7,8),true,(137057/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(137057/1000000)⟩, ⟨areaIndex (2,3,7),true,(52557/250000)⟩, ⟨areaIndex (0,2,9),true,(127359/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(167993/1000000)⟩, ⟨areaIndex (3,7,9),true,(276137/1000000)⟩, ⟨areaIndex (0,4,7),true,(90583/250000)⟩,
   ⟨areaIndex (0,2,7),true,(140049/1000000)⟩, ⟨areaIndex (3,8,9),true,(114909/500000)⟩, ⟨areaIndex (2,3,8),true,(207761/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(49357/500000)⟩, ⟨areaIndex (2,5,9),true,(242113/1000000)⟩, ⟨areaIndex (1,2,7),true,(6281/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[46, 260, 270, 52, 281, 16, 30],⟨areaIndex (0,1,8),true,(109289/500000)⟩⟩, .regular ⟨.polynomial 54,[45, 261, 252, 53, 282, 262, 31],⟨areaIndex (0,7,8),true,(37293/250000)⟩⟩,
   .regular ⟨.polynomial 67,[46, 39, 279, 16, 22, 263, 45],⟨areaIndex (0,2,4),true,(121283/200000)⟩⟩, .regular ⟨.polynomial 55,[254, 40, 10, 264, 7, 263, 33],⟨areaIndex (7,8,9),true,(1994/15625)⟩⟩,
   .regular ⟨.polynomial 62,[19, 263, 39, 36, 275, 17, 204],⟨areaIndex (1,4,7),true,(50831/200000)⟩⟩, .regular ⟨.polynomial 56,[265, 9, 253, 6, 42, 256, 27],⟨areaIndex (2,8,9),true,(33409/200000)⟩⟩,
   .regular ⟨.polynomial 23,[39, 287, 283, 9, 23, 257, 31],⟨areaIndex (3,8,9),true,(118231/500000)⟩⟩, .regular ⟨.polynomial 63,[51, 255, 284, 10, 27, 257, 50],⟨areaIndex (0,4,8),true,(77371/250000)⟩⟩,
   .regular ⟨.polynomial 26,[7, 289, 278],⟨areaIndex (0,1,3),true,(202289/500000)⟩⟩, .regular ⟨.polynomial 73,[15, 7, 266],⟨areaIndex (0,2,8),true,(382221/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 2, 13],⟨areaIndex (0,3,4),true,(311571/1000000)⟩⟩, .regular ⟨.polynomial 27,[292, 9, 262],⟨areaIndex (0,3,7),true,(83793/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(83793/250000)⟩, ⟨areaIndex (0,3,4),true,(311571/1000000)⟩, ⟨areaIndex (0,2,8),true,(382221/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(202289/500000)⟩, ⟨areaIndex (0,4,8),true,(77371/250000)⟩, ⟨areaIndex (3,8,9),true,(118231/500000)⟩,
   ⟨areaIndex (2,8,9),true,(33409/200000)⟩, ⟨areaIndex (1,4,7),true,(50831/200000)⟩, ⟨areaIndex (7,8,9),true,(1994/15625)⟩,
   ⟨areaIndex (0,2,4),true,(121283/200000)⟩, ⟨areaIndex (0,7,8),true,(37293/250000)⟩, ⟨areaIndex (0,1,8),true,(109289/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 28,[0, 256, 289],⟨areaIndex (3,7,9),false,(71793/200000)⟩⟩, .regular ⟨.polynomial 29,[294, 257, 6],⟨areaIndex (0,8,9),false,(18307/40000)⟩⟩,
   .regular ⟨.polynomial 68,[12, 291, 10],⟨areaIndex (0,8,9),true,(92447/250000)⟩⟩, .regular ⟨.polynomial 57,[26, 286, 16],⟨areaIndex (1,2,3),true,(460253/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[27, 11, 277],⟨areaIndex (1,2,4),true,(25209/50000)⟩⟩, .regular ⟨.polynomial 32,[25, 277, 20],⟨areaIndex (2,3,4),true,(234377/500000)⟩⟩,
   .regular ⟨.polynomial 34,[278, 12, 266],⟨areaIndex (2,4,9),true,(70609/200000)⟩⟩, .regular ⟨.polynomial 35,[278, 276, 19],⟨areaIndex (2,5,8),true,(323057/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[23, 271, 270],⟨areaIndex (3,4,7),true,(353993/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 25, 48],⟨areaIndex (3,4,9),true,(122539/500000)⟩⟩,
   .regular ⟨.polynomial 37,[272, 270, 18],⟨areaIndex (4,7,9),true,(19601/62500)⟩⟩, .regular ⟨.polynomial 60,[7],⟨areaIndex (1,2,5),true,(460253/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(460253/1000000)⟩, ⟨areaIndex (4,7,9),true,(19601/62500)⟩, ⟨areaIndex (3,4,9),true,(122539/500000)⟩,
   ⟨areaIndex (3,4,7),true,(353993/1000000)⟩, ⟨areaIndex (2,5,8),true,(323057/1000000)⟩, ⟨areaIndex (2,4,9),true,(70609/200000)⟩,
   ⟨areaIndex (2,3,4),true,(234377/500000)⟩, ⟨areaIndex (1,2,4),true,(25209/50000)⟩, ⟨areaIndex (1,2,3),true,(460253/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(92447/250000)⟩, ⟨areaIndex (0,8,9),false,(18307/40000)⟩, ⟨areaIndex (3,7,9),false,(71793/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(265623/500000)⟩⟩, .regular ⟨.polynomial 40,[38],⟨areaIndex (2,3,4),false,(9609/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[272, 27, 14, 32, 305, 39, 281],⟨areaIndex (4,5,7),true,(40579/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[53, 278, 25, 308, 313, 28],⟨areaIndex (2,3,8),true,(13099/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,7,9, true⟩,[54, 279, 26, 309, 305, 15],⟨areaIndex (7,8,9),false,(85503/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[273, 33, 306, 17, 272, 7],⟨areaIndex (4,7,9),false,(372421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[273, 7, 307, 35, 19, 274],⟨areaIndex (0,3,7),false,(97641/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[274, 8, 308, 36, 274],⟨areaIndex (0,4,7),false,(473521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[275, 9, 309, 37, 52, 10],⟨areaIndex (3,7,9),true,(141403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[276, 281, 18, 25, 276],⟨areaIndex (0,4,8),false,(417349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 7, 293, 295, 17, 10],⟨areaIndex (1,2,7),true,(168833/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 8, 294, 296, 9, 234],⟨areaIndex (3,4,7),false,(453229/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(453229/1000000)⟩, ⟨areaIndex (1,2,7),true,(168833/1000000)⟩, ⟨areaIndex (0,4,8),false,(417349/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(141403/500000)⟩, ⟨areaIndex (0,4,7),false,(473521/1000000)⟩, ⟨areaIndex (0,3,7),false,(97641/250000)⟩,
   ⟨areaIndex (4,7,9),false,(372421/1000000)⟩, ⟨areaIndex (7,8,9),false,(85503/500000)⟩, ⟨areaIndex (2,3,8),true,(13099/62500)⟩,
   ⟨areaIndex (4,5,7),true,(40579/200000)⟩, ⟨areaIndex (2,3,4),false,(9609/15625)⟩, ⟨areaIndex (2,4,5),false,(265623/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[11, 9, 295, 297, 11],⟨areaIndex (4,5,7),false,(172623/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,4,5, true⟩,[1, 287, 288, 40, 236, 0],⟨areaIndex (4,5,8),false,(266351/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[289, 34],⟨areaIndex (0,3,9),true,(363733/500000)⟩⟩, .regular ⟨.polynomial 44,[8, 37, 290],⟨areaIndex (0,3,8),false,(18549/125000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 321, 291],⟨areaIndex (0,7,8),false,(51141/250000)⟩⟩, .regular ⟨.polynomial 3,[33, 26, 289],⟨areaIndex (0,4,9),true,(48267/62500)⟩⟩,
   .regular ⟨.polynomial 45,[7, 37, 303],⟨areaIndex (1,2,4),true,(128997/250000)⟩⟩, .regular ⟨.polynomial 47,[15, 303, 46],⟨areaIndex (2,3,4),true,(470577/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[305, 303, 17],⟨areaIndex (2,4,5),true,(77779/200000)⟩⟩, .regular ⟨.polynomial 4,[335, 6, 36, 47, 291],⟨areaIndex (0,1,9),true,(66907/500000)⟩⟩,
   .regular ⟨.polynomial 66,[3, 305, 22, 307, 21],⟨areaIndex (1,2,7),true,(1709/10000)⟩⟩, .regular ⟨.polynomial 69,[23, 28, 321, 2, 288],⟨areaIndex (2,5,9),true,(6401/25000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(6401/25000)⟩, ⟨areaIndex (1,2,7),true,(1709/10000)⟩, ⟨areaIndex (0,1,9),true,(66907/500000)⟩,
   ⟨areaIndex (2,4,5),true,(77779/200000)⟩, ⟨areaIndex (2,3,4),true,(470577/1000000)⟩, ⟨areaIndex (1,2,4),true,(128997/250000)⟩,
   ⟨areaIndex (0,4,9),true,(48267/62500)⟩, ⟨areaIndex (0,7,8),false,(51141/250000)⟩, ⟨areaIndex (0,3,8),false,(18549/125000)⟩,
   ⟨areaIndex (0,3,9),true,(363733/500000)⟩, ⟨areaIndex (4,5,8),false,(266351/1000000)⟩, ⟨areaIndex (4,5,7),false,(172623/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 70,[309, 0, 29, 307, 23],⟨areaIndex (2,7,9),true,(53313/500000)⟩⟩, .regular ⟨.polynomial 11,[330, 16, 10, 300, 18],⟨areaIndex (3,8,9),true,(240563/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[56, 301, 38, 307, 9],⟨areaIndex (2,3,7),true,(216047/1000000)⟩⟩, .regular ⟨.polynomial 71,[39, 2, 328, 0, 38],⟨areaIndex (0,2,7),true,(155531/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[40, 29, 329, 31, 39],⟨areaIndex (0,4,7),true,(19227/50000)⟩⟩, .regular ⟨.polynomial 12,[41, 30, 330, 32, 21],⟨areaIndex (3,7,9),true,(291511/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 302, 39, 314, 20],⟨areaIndex (2,8,9),true,(167573/1000000)⟩⟩, .regular ⟨.polynomial 72,[336, 305, 47, 306, 14],⟨areaIndex (3,4,8),true,(182979/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[313, 6, 1, 307, 27],⟨areaIndex (2,3,8),true,(5549/25000)⟩⟩, .regular ⟨.polynomial 51,[11, 38, 15, 331, 297],⟨areaIndex (0,2,9),true,(26627/200000)⟩⟩,
   .regular ⟨.polynomial 52,[309, 0, 315, 19, 1, 335, 44],⟨areaIndex (2,3,7),true,(219977/1000000)⟩⟩, .regular ⟨.polynomial 22,[318, 329, 316, 331, 39, 330, 301],⟨areaIndex (5,7,8),true,(137059/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(137059/1000000)⟩, ⟨areaIndex (2,3,7),true,(219977/1000000)⟩, ⟨areaIndex (0,2,9),true,(26627/200000)⟩,
   ⟨areaIndex (2,3,8),true,(5549/25000)⟩, ⟨areaIndex (3,4,8),true,(182979/1000000)⟩, ⟨areaIndex (2,8,9),true,(167573/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(291511/1000000)⟩, ⟨areaIndex (0,4,7),true,(19227/50000)⟩, ⟨areaIndex (0,2,7),true,(155531/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(216047/1000000)⟩, ⟨areaIndex (3,8,9),true,(240563/1000000)⟩, ⟨areaIndex (2,7,9),true,(53313/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 53,[51, 320, 330, 57, 341, 17, 34],⟨areaIndex (0,1,8),true,(115459/500000)⟩⟩, .regular ⟨.polynomial 54,[49, 321, 312, 58, 342, 322, 35],⟨areaIndex (0,7,8),true,(31291/200000)⟩⟩,
   .regular ⟨.polynomial 67,[50, 43, 339, 18, 23, 323, 49],⟨areaIndex (0,2,4),true,(640031/1000000)⟩⟩, .regular ⟨.polynomial 55,[314, 44, 13, 324, 9, 323, 37],⟨areaIndex (7,8,9),true,(33463/250000)⟩⟩,
   .regular ⟨.polynomial 56,[324, 10, 312, 5, 45, 315, 28],⟨areaIndex (2,8,9),true,(177397/1000000)⟩⟩, .regular ⟨.polynomial 63,[53, 313, 342, 9, 26, 315, 52],⟨areaIndex (0,4,8),true,(40339/125000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 347, 336],⟨areaIndex (0,1,3),true,(208459/500000)⟩⟩, .regular ⟨.polynomial 76,[4, 346, 42],⟨areaIndex (0,2,5),true,(40357/200000)⟩⟩,
   .regular ⟨.polynomial 64,[28, 2, 12],⟨areaIndex (0,3,4),true,(357299/1000000)⟩⟩, .regular ⟨.polynomial 27,[350, 7, 320],⟨areaIndex (0,3,7),true,(68491/200000)⟩⟩,
   .regular ⟨.polynomial 28,[0, 314, 347],⟨areaIndex (3,7,9),false,(175841/500000)⟩⟩, .regular ⟨.polynomial 77,[350, 5, 33],⟨areaIndex (0,5,8),true,(149361/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(149361/1000000)⟩, ⟨areaIndex (3,7,9),false,(175841/500000)⟩, ⟨areaIndex (0,3,7),true,(68491/200000)⟩,
   ⟨areaIndex (0,3,4),true,(357299/1000000)⟩, ⟨areaIndex (0,2,5),true,(40357/200000)⟩, ⟨areaIndex (0,1,3),true,(208459/500000)⟩,
   ⟨areaIndex (0,4,8),true,(40339/125000)⟩, ⟨areaIndex (2,8,9),true,(177397/1000000)⟩, ⟨areaIndex (7,8,9),true,(33463/250000)⟩,
   ⟨areaIndex (0,2,4),true,(640031/1000000)⟩, ⟨areaIndex (0,7,8),true,(31291/200000)⟩, ⟨areaIndex (0,1,8),true,(115459/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 78,[19, 349, 49],⟨areaIndex (0,4,9),true,(197789/250000)⟩⟩, .regular ⟨.polynomial 68,[11, 350, 9],⟨areaIndex (0,8,9),true,(383307/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[27, 345, 15],⟨areaIndex (1,2,3),true,(483877/1000000)⟩⟩, .regular ⟨.polynomial 32,[18, 335, 19],⟨areaIndex (2,3,4),true,(497939/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[336, 11, 324],⟨areaIndex (2,4,9),true,(363397/1000000)⟩⟩, .regular ⟨.polynomial 35,[336, 334, 17],⟨areaIndex (2,5,8),true,(323059/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[22, 329, 328],⟨areaIndex (3,4,7),true,(368979/1000000)⟩⟩, .regular ⟨.polynomial 58,[0, 25, 49],⟨areaIndex (3,4,9),true,(288069/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[330, 328, 16],⟨areaIndex (4,7,9),true,(79963/250000)⟩⟩, .regular ⟨.polynomial 60,[6],⟨areaIndex (1,2,5),true,(483877/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(502061/1000000)⟩⟩, .regular ⟨.polynomial 40,[38],⟨areaIndex (2,3,4),false,(122221/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(122221/200000)⟩, ⟨areaIndex (2,4,5),false,(502061/1000000)⟩, ⟨areaIndex (1,2,5),true,(483877/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(79963/250000)⟩, ⟨areaIndex (3,4,9),true,(288069/1000000)⟩, ⟨areaIndex (3,4,7),true,(368979/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(323059/1000000)⟩, ⟨areaIndex (2,4,9),true,(363397/1000000)⟩, ⟨areaIndex (2,3,4),true,(497939/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(483877/1000000)⟩, ⟨areaIndex (0,8,9),true,(383307/1000000)⟩, ⟨areaIndex (0,4,9),true,(197789/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[330, 25, 14, 32, 363, 39, 339],⟨areaIndex (4,5,7),true,(51693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,7,9, true⟩,[54, 336, 23, 366, 362, 14],⟨areaIndex (7,8,9),false,(32411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[330, 32, 363, 16, 17, 13],⟨areaIndex (0,4,7),true,(193209/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[331, 33, 364, 17, 330, 7],⟨areaIndex (4,7,9),false,(179599/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[331, 7, 365, 1, 19, 332],⟨areaIndex (0,3,7),false,(95039/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[332, 8, 366, 2, 332],⟨areaIndex (0,4,7),false,(93457/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[333, 9, 367, 3, 51, 10],⟨areaIndex (3,7,9),true,(36851/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[334, 339, 17, 25, 334],⟨areaIndex (0,4,8),false,(40383/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[9, 7, 351, 353, 29, 24],⟨areaIndex (0,2,7),true,(31187/200000)⟩⟩, .regular ⟨.polynomial 0,[344, 29],⟨areaIndex (0,3,9),true,(366851/500000)⟩⟩,
   .regular ⟨.polynomial 79,[1, 32, 351],⟨areaIndex (0,2,8),true,(40539/100000)⟩⟩, .regular ⟨.polynomial 44,[6, 33, 346],⟨areaIndex (0,3,8),false,(130701/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,8),false,(130701/1000000)⟩, ⟨areaIndex (0,2,8),true,(40539/100000)⟩, ⟨areaIndex (0,3,9),true,(366851/500000)⟩,
   ⟨areaIndex (0,2,7),true,(31187/200000)⟩, ⟨areaIndex (0,4,8),false,(40383/100000)⟩, ⟨areaIndex (3,7,9),true,(36851/125000)⟩,
   ⟨areaIndex (0,4,7),false,(93457/200000)⟩, ⟨areaIndex (0,3,7),false,(95039/250000)⟩, ⟨areaIndex (4,7,9),false,(179599/500000)⟩,
   ⟨areaIndex (0,4,7),true,(193209/500000)⟩, ⟨areaIndex (7,8,9),false,(32411/200000)⟩, ⟨areaIndex (4,5,7),true,(51693/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 44,[7, 377, 347],⟨areaIndex (0,7,8),false,(48539/250000)⟩⟩, .regular ⟨.polynomial 48,[358, 356, 12],⟨areaIndex (2,4,5),true,(98193/250000)⟩⟩,
   .regular ⟨.polynomial 69,[16, 21, 372, 0, 339],⟨areaIndex (2,5,9),true,(27371/100000)⟩⟩, .regular ⟨.polynomial 70,[360, 0, 22, 358, 16],⟨areaIndex (2,7,9),true,(23603/200000)⟩⟩,
   .regular ⟨.polynomial 11,[381, 9, 6, 351, 11],⟨areaIndex (3,8,9),true,(25161/100000)⟩⟩, .regular ⟨.polynomial 74,[8, 352, 31, 358, 4],⟨areaIndex (2,3,7),true,(119363/500000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 2, 379, 0, 31],⟨areaIndex (0,2,7),true,(2782/15625)⟩⟩, .regular ⟨.polynomial 12,[33, 22, 380, 24, 32],⟨areaIndex (0,4,7),true,(204517/500000)⟩⟩,
   .regular ⟨.polynomial 12,[34, 23, 381, 25, 14],⟨areaIndex (3,7,9),true,(153921/500000)⟩⟩, .regular ⟨.polynomial 14,[362, 0, 5, 356, 19],⟨areaIndex (2,3,7),true,(24439/100000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 354, 32, 366, 14],⟨areaIndex (2,8,9),true,(2838/15625)⟩⟩, .regular ⟨.polynomial 72,[388, 357, 41, 358, 10],⟨areaIndex (3,4,8),true,(49781/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(49781/250000)⟩, ⟨areaIndex (2,8,9),true,(2838/15625)⟩, ⟨areaIndex (2,3,7),true,(24439/100000)⟩,
   ⟨areaIndex (3,7,9),true,(153921/500000)⟩, ⟨areaIndex (0,4,7),true,(204517/500000)⟩, ⟨areaIndex (0,2,7),true,(2782/15625)⟩,
   ⟨areaIndex (2,3,7),true,(119363/500000)⟩, ⟨areaIndex (3,8,9),true,(25161/100000)⟩, ⟨areaIndex (2,7,9),true,(23603/200000)⟩,
   ⟨areaIndex (2,5,9),true,(27371/100000)⟩, ⟨areaIndex (2,4,5),true,(98193/250000)⟩, ⟨areaIndex (0,7,8),false,(48539/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 80,[389, 48, 36, 359, 11],⟨areaIndex (3,5,8),true,(68597/500000)⟩⟩, .regular ⟨.polynomial 75,[366, 8, 2, 360, 23],⟨areaIndex (2,3,8),true,(62157/250000)⟩⟩,
   .regular ⟨.polynomial 81,[6, 380, 360, 43, 44, 381, 13],⟨areaIndex (1,3,4),true,(110041/200000)⟩⟩, .regular ⟨.polynomial 21,[13, 382, 370, 0, 372, 383, 353],⟨areaIndex (4,5,7),true,(207669/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[42, 372, 363, 49, 393, 373, 28],⟨areaIndex (0,7,8),true,(163671/1000000)⟩⟩, .regular ⟨.polynomial 55,[364, 36, 12, 374, 8, 373, 29],⟨areaIndex (7,8,9),true,(70221/500000)⟩⟩,
   .regular ⟨.polynomial 82,[44, 7, 391, 4, 20, 371, 43],⟨areaIndex (0,2,8),true,(436637/1000000)⟩⟩, .regular ⟨.polynomial 63,[45, 363, 392, 7, 21, 365, 44],⟨areaIndex (0,4,8),true,(337239/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[1, 397, 6],⟨areaIndex (0,2,3),true,(155653/200000)⟩⟩, .regular ⟨.polynomial 64,[21, 1, 9],⟨areaIndex (0,3,4),true,(202831/500000)⟩⟩,
   .regular ⟨.polynomial 27,[399, 5, 369],⟨areaIndex (0,3,7),true,(349671/1000000)⟩⟩, .regular ⟨.polynomial 28,[0, 396, 14],⟨areaIndex (0,3,9),true,(750513/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(750513/1000000)⟩, ⟨areaIndex (0,3,7),true,(349671/1000000)⟩, ⟨areaIndex (0,3,4),true,(202831/500000)⟩,
   ⟨areaIndex (0,2,3),true,(155653/200000)⟩, ⟨areaIndex (0,4,8),true,(337239/1000000)⟩, ⟨areaIndex (0,2,8),true,(436637/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(70221/500000)⟩, ⟨areaIndex (0,7,8),true,(163671/1000000)⟩, ⟨areaIndex (4,5,7),true,(207669/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(110041/200000)⟩, ⟨areaIndex (2,3,8),true,(62157/250000)⟩, ⟨areaIndex (3,5,8),true,(68597/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 78,[16, 397, 39],⟨areaIndex (0,4,9),true,(410943/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 381, 13],⟨areaIndex (2,3,4),true,(33797/62500)⟩⟩,
   .regular ⟨.polynomial 84,[12, 44, 13],⟨areaIndex (2,3,5),true,(708881/1000000)⟩⟩, .regular ⟨.polynomial 33,[384, 382, 11],⟨areaIndex (2,4,5),true,(393669/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[16, 375, 374],⟨areaIndex (3,4,7),true,(96281/250000)⟩⟩, .regular ⟨.polynomial 58,[0, 20, 37],⟨areaIndex (3,4,9),true,(41721/125000)⟩⟩,
   .regular ⟨.polynomial 37,[376, 374, 12],⟨areaIndex (4,7,9),true,(163221/500000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (3,4,5),false,(291119/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6],⟨areaIndex (2,4,5),false,(28703/62500)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,3,4),false,(606331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[376, 24, 11, 27, 409, 6, 385],⟨areaIndex (4,5,7),true,(211043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[42, 382, 18, 412, 14, 25],⟨areaIndex (2,3,8),true,(125089/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(125089/500000)⟩, ⟨areaIndex (4,5,7),true,(211043/1000000)⟩, ⟨areaIndex (2,3,4),false,(606331/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(28703/62500)⟩, ⟨areaIndex (3,4,5),false,(291119/1000000)⟩, ⟨areaIndex (4,7,9),true,(163221/500000)⟩,
   ⟨areaIndex (3,4,9),true,(41721/125000)⟩, ⟨areaIndex (3,4,7),true,(96281/250000)⟩, ⟨areaIndex (2,4,5),true,(393669/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(708881/1000000)⟩, ⟨areaIndex (2,3,4),true,(33797/62500)⟩, ⟨areaIndex (0,4,9),true,(410943/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[376, 27, 409, 13, 14, 11],⟨areaIndex (0,4,7),true,(103259/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[377, 28, 410, 14, 376, 7],⟨areaIndex (4,7,9),false,(34573/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, false⟩,[377, 7, 411, 1, 16, 378],⟨areaIndex (0,3,7),false,(5768/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[378, 8, 412, 2, 378],⟨areaIndex (0,4,7),false,(92139/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[379, 9, 413, 3, 16, 10],⟨areaIndex (3,7,9),true,(9801/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[7, 29, 397, 5, 7],⟨areaIndex (2,3,8),false,(314207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[9, 7, 397, 399, 8, 10],⟨areaIndex (3,4,7),false,(209857/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[0, 389, 390, 31, 20, 6],⟨areaIndex (0,7,8),true,(169/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,9, false⟩,[1, 390, 391, 32, 20, 19, 417],⟨areaIndex (0,8,9),true,(400197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,4, true⟩,[2, 391, 392, 33, 2],⟨areaIndex (3,4,8),false,(116857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,7,9, false⟩,[3, 392, 393, 34, 5, 15],⟨areaIndex (7,8,9),true,(141827/1000000)⟩⟩, .regular ⟨.polynomial 44,[424, 3, 394],⟨areaIndex (0,3,7),true,(71/200)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(71/200)⟩, ⟨areaIndex (7,8,9),true,(141827/1000000)⟩, ⟨areaIndex (3,4,8),false,(116857/500000)⟩,
   ⟨areaIndex (0,8,9),true,(400197/1000000)⟩, ⟨areaIndex (0,7,8),true,(169/1000)⟩, ⟨areaIndex (3,4,7),false,(209857/500000)⟩,
   ⟨areaIndex (2,3,8),false,(314207/1000000)⟩, ⟨areaIndex (3,7,9),true,(9801/31250)⟩, ⟨areaIndex (0,4,7),false,(92139/200000)⟩,
   ⟨areaIndex (0,3,7),false,(5768/15625)⟩, ⟨areaIndex (4,7,9),false,(34573/100000)⟩, ⟨areaIndex (0,4,7),true,(103259/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 44,[9, 425, 395],⟨areaIndex (0,7,8),false,(11447/62500)⟩⟩, .regular ⟨.polynomial 85,[389, 1, 422],⟨areaIndex (3,7,9),false,(339137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[390, 427, 5],⟨areaIndex (3,8,9),false,(14697/50000)⟩⟩, .regular ⟨.polynomial 2,[14, 424, 20],⟨areaIndex (0,4,9),true,(416239/500000)⟩⟩,
   .regular ⟨.polynomial 86,[8, 425, 5],⟨areaIndex (0,8,9),true,(403827/1000000)⟩⟩, .regular ⟨.polynomial 87,[399, 397, 6],⟨areaIndex (4,7,9),true,(327827/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 427, 6, 2, 394],⟨areaIndex (0,4,7),true,(423377/1000000)⟩⟩, .regular ⟨.polynomial 88,[0, 399, 3, 401, 17],⟨areaIndex (0,4,8),true,(16891/50000)⟩⟩,
   .regular ⟨.polynomial 89,[8, 402, 1, 403, 7],⟨areaIndex (3,4,7),true,(9881/25000)⟩⟩, .regular ⟨.polynomial 12,[9, 3, 430, 0, 17],⟨areaIndex (3,7,9),true,(332401/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[9, 8, 431, 405, 10],⟨areaIndex (7,8,9),false,(30121/200000)⟩⟩, .regular ⟨.polynomial 91,[406, 5, 1, 405, 16],⟨areaIndex (7,8,9),true,(36573/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(36573/250000)⟩, ⟨areaIndex (7,8,9),false,(30121/200000)⟩, ⟨areaIndex (3,7,9),true,(332401/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(9881/25000)⟩, ⟨areaIndex (0,4,8),true,(16891/50000)⟩, ⟨areaIndex (0,4,7),true,(423377/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(327827/1000000)⟩, ⟨areaIndex (0,8,9),true,(403827/1000000)⟩, ⟨areaIndex (0,4,9),true,(416239/500000)⟩,
   ⟨areaIndex (3,8,9),false,(14697/50000)⟩, ⟨areaIndex (3,7,9),false,(339137/1000000)⟩, ⟨areaIndex (0,7,8),false,(11447/62500)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 72,[437, 406, 4, 407, 11],⟨areaIndex (3,4,8),true,(218759/1000000)⟩⟩, .regular ⟨.polynomial 72,[12, 15, 438, 407, 408],⟨areaIndex (0,4,8),false,(367271/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[439, 2, 9, 409, 11],⟨areaIndex (0,7,8),true,(43513/250000)⟩⟩, .regular ⟨.polynomial 92,[440, 3, 10, 410, 14],⟨areaIndex (3,8,9),true,(34917/125000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 5, 1, 408, 11],⟨areaIndex (4,7,8),false,(96889/1000000)⟩⟩, .regular ⟨.polynomial 94,[421, 412, 418, 4, 0],⟨areaIndex (2,3,8),true,(59849/200000)⟩⟩,
   .regular ⟨.polynomial 95,[0, 410, 422, 2, 20],⟨areaIndex (2,8,9),true,(23023/100000)⟩⟩, .regular ⟨.polynomial 75,[420, 3, 0, 414, 8],⟨areaIndex (2,3,8),true,(314661/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(314661/1000000)⟩, ⟨areaIndex (2,8,9),true,(23023/100000)⟩, ⟨areaIndex (2,3,8),true,(59849/200000)⟩,
   ⟨areaIndex (4,7,8),false,(96889/1000000)⟩, ⟨areaIndex (3,8,9),true,(34917/125000)⟩, ⟨areaIndex (0,7,8),true,(43513/250000)⟩,
   ⟨areaIndex (0,4,8),false,(367271/1000000)⟩, ⟨areaIndex (3,4,8),true,(218759/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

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
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  exact false_of_endpoints (l := 0) (u := 26)
    (index := areaIndex (2,3,8)) (low := (314661/1000000))
    (high := (314207/1000000)) hb34
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmpStage0
