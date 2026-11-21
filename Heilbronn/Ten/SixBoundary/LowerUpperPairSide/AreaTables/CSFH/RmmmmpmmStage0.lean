module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((206651/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(107659/125000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(42787/50000)), ((119863/1000000),(73427/125000)), ((21133/200000),(17303/25000)), ((12157/40000),(385741/500000)), ((71/100),(1)), ((119863/1000000),(600651/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(771462452157/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(230905851813/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(140197921/1250000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (771462452157/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (230905851813/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (480781457/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (140197921/1250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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

def terms1 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (0,2,3) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,3) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,3,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 2 0 3 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 0 3 8 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 7 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 3 4 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 1 2 3 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 9 0 2 3 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,3,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,7,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,2,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,5,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (4,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (0,8,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (1,2,3) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,2,4) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (2,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 0 3 4 7 8 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 8 9 2 3 4 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def terms48 : SignedPoly := [((-1),[(4,5,7),(1,4,7)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(1,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 1) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation49 : Relation := .fan (0,2,4) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,7) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 3 5 7 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (2,3,8,9)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 7 0 3 8 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,3,4,7)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 15],⟨areaIndex (0,7,8),false,(72699/250000)⟩⟩, .regular ⟨.polynomial 1,[7, 9],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 42, 23],⟨areaIndex (0,2,7),false,(259323/500000)⟩⟩, .regular ⟨.polynomial 3,[10, 42, 23],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 43, 37],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 5,[50, 38, 48, 44, 11],⟨areaIndex (0,2,8),true,(10279/40000)⟩⟩,
   .regular ⟨.polynomial 5,[2, 12, 49, 45, 51],⟨areaIndex (0,8,9),false,(143947/250000)⟩⟩, .regular ⟨.polynomial 6,[49, 40, 46, 42, 13],⟨areaIndex (0,4,8),true,(487/4000)⟩⟩,
   .regular ⟨.polynomial 7,[56, 30, 52, 40, 15],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩, .regular ⟨.polynomial 8,[50, 29, 48, 31, 16],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[49, 29, 48, 30, 17],⟨areaIndex (3,8,9),true,(22711/100000)⟩⟩, .regular ⟨.polynomial 10,[51, 29, 47, 32, 8],⟨areaIndex (3,4,7),true,(12507/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(12507/125000)⟩, ⟨areaIndex (3,8,9),true,(22711/100000)⟩, ⟨areaIndex (3,5,8),true,(101599/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(101599/1000000)⟩, ⟨areaIndex (0,4,8),true,(487/4000)⟩, ⟨areaIndex (0,8,9),false,(143947/250000)⟩,
   ⟨areaIndex (0,2,8),true,(10279/40000)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩,
   ⟨areaIndex (0,2,7),false,(259323/500000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(72699/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[52, 20, 46, 23, 11],⟨areaIndex (3,7,9),true,(118969/1000000)⟩⟩, .regular ⟨.polynomial 12,[34, 21, 28, 0, 11],⟨areaIndex (2,7,9),true,(13157/125000)⟩⟩,
   .regular ⟨.polynomial 13,[34, 23, 29, 4, 12],⟨areaIndex (2,5,8),true,(188991/1000000)⟩⟩, .regular ⟨.polynomial 14,[28, 24, 5, 25, 13],⟨areaIndex (4,5,8),true,(9663/100000)⟩⟩,
   .regular ⟨.polynomial 15,[29, 24, 5, 26, 14],⟨areaIndex (4,8,9),true,(31791/200000)⟩⟩, .regular ⟨.polynomial 16,[52, 25, 51, 0, 10],⟨areaIndex (4,7,9),true,(137767/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[57, 49, 7, 66, 51, 50, 24],⟨areaIndex (1,2,8),true,(17089/125000)⟩⟩, .regular ⟨.polynomial 18,[58, 35, 52, 42, 57, 36, 14],⟨areaIndex (0,2,4),true,(10137/25000)⟩⟩,
   .regular ⟨.polynomial 19,[28, 0, 53, 38, 54, 37, 20],⟨areaIndex (0,7,8),true,(3749/40000)⟩⟩, .regular ⟨.polynomial 20,[63, 29, 33, 0, 59, 31, 26],⟨areaIndex (3,7,8),true,(47543/500000)⟩⟩,
   .regular ⟨.polynomial 21,[54, 31, 51, 37, 13, 0, 24],⟨areaIndex (1,7,8),true,(95647/1000000)⟩⟩, .regular ⟨.polynomial 22,[68, 31, 43, 57, 62, 9, 19],⟨areaIndex (3,7,9),true,(38669/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(38669/200000)⟩, ⟨areaIndex (1,7,8),true,(95647/1000000)⟩, ⟨areaIndex (3,7,8),true,(47543/500000)⟩,
   ⟨areaIndex (0,7,8),true,(3749/40000)⟩, ⟨areaIndex (0,2,4),true,(10137/25000)⟩, ⟨areaIndex (1,2,8),true,(17089/125000)⟩,
   ⟨areaIndex (4,7,9),true,(137767/1000000)⟩, ⟨areaIndex (4,8,9),true,(31791/200000)⟩, ⟨areaIndex (4,5,8),true,(9663/100000)⟩,
   ⟨areaIndex (2,5,8),true,(188991/1000000)⟩, ⟨areaIndex (2,7,9),true,(13157/125000)⟩, ⟨areaIndex (3,7,9),true,(118969/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[31, 62, 25],⟨areaIndex (0,2,9),false,(329229/500000)⟩⟩, .regular ⟨.polynomial 24,[31, 59, 1],⟨areaIndex (0,3,7),false,(62599/125000)⟩⟩,
   .regular ⟨.polynomial 25,[65, 32, 15],⟨areaIndex (0,8,9),false,(467027/1000000)⟩⟩, .regular ⟨.polynomial 26,[19, 6, 37],⟨areaIndex (0,4,7),true,(12339/40000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 62, 36],⟨areaIndex (0,8,9),true,(11189/40000)⟩⟩, .regular ⟨.polynomial 28,[10, 55, 46],⟨areaIndex (1,2,4),true,(40339/125000)⟩⟩,
   .regular ⟨.polynomial 29,[56, 33, 13],⟨areaIndex (1,8,9),false,(12847/20000)⟩⟩, .regular ⟨.polynomial 30,[52, 49, 19],⟨areaIndex (2,3,4),true,(35757/125000)⟩⟩,
   .regular ⟨.polynomial 31,[53, 47, 10],⟨areaIndex (2,3,8),true,(140543/500000)⟩⟩, .regular ⟨.polynomial 32,[50, 18, 17],⟨areaIndex (2,4,5),true,(378621/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[49, 20, 42],⟨areaIndex (2,8,9),true,(36407/125000)⟩⟩, .regular ⟨.polynomial 34,[19, 45, 44],⟨areaIndex (4,5,7),true,(28263/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(28263/100000)⟩, ⟨areaIndex (2,8,9),true,(36407/125000)⟩, ⟨areaIndex (2,4,5),true,(378621/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(140543/500000)⟩, ⟨areaIndex (2,3,4),true,(35757/125000)⟩, ⟨areaIndex (1,8,9),false,(12847/20000)⟩,
   ⟨areaIndex (1,2,4),true,(40339/125000)⟩, ⟨areaIndex (0,8,9),true,(11189/40000)⟩, ⟨areaIndex (0,4,7),true,(12339/40000)⟩,
   ⟨areaIndex (0,8,9),false,(467027/1000000)⟩, ⟨areaIndex (0,3,7),false,(62599/125000)⟩, ⟨areaIndex (0,2,9),false,(329229/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 9] ⟨areaIndex (0,2,9),true,(158289/1000000)⟩, .regular ⟨.polynomial 36,[69],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 37,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (2,4,5),false,(89243/125000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,3,4),false,(621379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[48, 8, 80, 35, 48],⟨areaIndex (0,2,8),false,(6457/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[49, 9, 81, 36, 5, 48],⟨areaIndex (0,8,9),false,(439999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[50, 10, 82, 37, 84, 65],⟨areaIndex (3,5,8),true,(101817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[51, 11, 83, 38, 82, 63],⟨areaIndex (3,8,9),true,(45747/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[19, 23, 24, 84, 82, 59, 9],⟨areaIndex (4,5,8),true,(25643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[52, 1, 17, 85, 91, 9],⟨areaIndex (0,2,8),true,(16583/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[53, 2, 18, 86, 89, 82],⟨areaIndex (0,4,8),true,(121853/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(121853/1000000)⟩, ⟨areaIndex (0,2,8),true,(16583/62500)⟩, ⟨areaIndex (4,5,8),true,(25643/200000)⟩,
   ⟨areaIndex (3,8,9),true,(45747/200000)⟩, ⟨areaIndex (3,5,8),true,(101817/1000000)⟩, ⟨areaIndex (0,8,9),false,(439999/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(6457/12500)⟩, ⟨areaIndex (2,3,4),false,(621379/1000000)⟩, ⟨areaIndex (2,4,5),false,(89243/125000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(158289/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[54, 3, 19, 87, 55, 67],⟨areaIndex (2,3,8),false,(1431/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[55, 4, 20, 88, 24, 50],⟨areaIndex (2,8,9),false,(25539/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[56, 5, 21, 89, 56],⟨areaIndex (3,8,9),false,(103603/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[56, 33, 85, 23, 99, 21, 82],⟨areaIndex (1,2,7),true,(14659/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[57, 35, 23, 4, 99, 55],⟨areaIndex (1,4,8),false,(17179/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[10, 61, 87, 32, 100, 0, 56],⟨areaIndex (1,4,7),false,(584693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[11, 62, 88, 33, 92, 9],⟨areaIndex (3,7,9),true,(195033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[24, 63, 79, 32, 85, 68, 67],⟨areaIndex (3,4,7),true,(119929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 0, 74, 77, 16, 17],⟨areaIndex (4,5,7),false,(109207/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[8, 35, 72, 78, 58, 6],⟨areaIndex (3,7,9),false,(71679/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[8, 66, 44, 73, 103, 97, 96],⟨areaIndex (0,3,7),true,(311853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[9, 67, 45, 74, 12, 30],⟨areaIndex (0,7,8),true,(2481/25000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2481/25000)⟩, ⟨areaIndex (0,3,7),true,(311853/1000000)⟩, ⟨areaIndex (3,7,9),false,(71679/200000)⟩,
   ⟨areaIndex (4,5,7),false,(109207/200000)⟩, ⟨areaIndex (3,4,7),true,(119929/1000000)⟩, ⟨areaIndex (3,7,9),true,(195033/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(584693/1000000)⟩, ⟨areaIndex (1,4,8),false,(17179/40000)⟩, ⟨areaIndex (1,2,7),true,(14659/125000)⟩,
   ⟨areaIndex (3,8,9),false,(103603/250000)⟩, ⟨areaIndex (2,8,9),false,(25539/50000)⟩, ⟨areaIndex (2,3,8),false,(1431/3125)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[10, 68, 46, 75, 28, 73, 72],⟨areaIndex (3,4,7),true,(2563/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 70, 71, 15, 31, 23, 9],⟨areaIndex (1,2,8),true,(179807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[5, 71, 72, 16, 89, 8],⟨areaIndex (1,4,8),false,(367523/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 78],⟨areaIndex (0,2,3),true,(69909/100000)⟩⟩,
   .regular ⟨.polynomial 1,[42, 72],⟨areaIndex (0,3,9),true,(86867/125000)⟩⟩, .regular ⟨.polynomial 39,[71, 99, 10],⟨areaIndex (0,3,7),false,(15597/31250)⟩⟩,
   .regular ⟨.polynomial 40,[6, 100, 74],⟨areaIndex (0,8,9),true,(7131/25000)⟩⟩, .regular ⟨.polynomial 41,[15, 95, 88],⟨areaIndex (1,2,3),true,(37909/125000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 94, 85],⟨areaIndex (1,2,4),true,(365807/1000000)⟩⟩, .regular ⟨.polynomial 43,[90, 87, 8],⟨areaIndex (2,3,4),true,(6283/20000)⟩⟩,
   .regular ⟨.polynomial 44,[24, 80, 79],⟨areaIndex (4,5,7),true,(62843/200000)⟩⟩, .regular ⟨.polynomial 6,[113, 4, 110, 106, 77],⟨areaIndex (0,4,8),true,(122639/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(122639/1000000)⟩, ⟨areaIndex (4,5,7),true,(62843/200000)⟩, ⟨areaIndex (2,3,4),true,(6283/20000)⟩,
   ⟨areaIndex (1,2,4),true,(365807/1000000)⟩, ⟨areaIndex (1,2,3),true,(37909/125000)⟩, ⟨areaIndex (0,8,9),true,(7131/25000)⟩,
   ⟨areaIndex (0,3,7),false,(15597/31250)⟩, ⟨areaIndex (0,3,9),true,(86867/125000)⟩, ⟨areaIndex (0,2,3),true,(69909/100000)⟩,
   ⟨areaIndex (1,4,8),false,(367523/1000000)⟩, ⟨areaIndex (1,2,8),true,(179807/1000000)⟩, ⟨areaIndex (3,4,7),true,(2563/20000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 9,[111, 91, 7, 39, 79],⟨areaIndex (3,8,9),true,(229031/1000000)⟩⟩, .regular ⟨.polynomial 45,[117, 87, 110, 95, 33],⟨areaIndex (0,3,5),true,(25629/250000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 82, 108, 52, 16],⟨areaIndex (0,7,8),true,(26399/250000)⟩⟩, .regular ⟨.polynomial 12,[96, 83, 90, 20, 73],⟨areaIndex (2,7,9),true,(71513/500000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 85, 91, 32, 74],⟨areaIndex (2,5,8),true,(38027/200000)⟩⟩, .regular ⟨.polynomial 15,[90, 85, 4, 87, 75],⟨areaIndex (4,8,9),true,(159909/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[113, 86, 112, 0, 35],⟨areaIndex (4,7,9),true,(36097/200000)⟩⟩, .regular ⟨.polynomial 46,[89, 14, 87, 121, 0, 118, 13],⟨areaIndex (4,8,9),true,(184019/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[122, 88, 92, 5, 15, 90, 85],⟨areaIndex (3,7,8),true,(96439/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 89, 48, 115, 120, 5, 23],⟨areaIndex (0,2,8),true,(291459/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 90, 49, 116, 121, 6, 40],⟨areaIndex (3,7,9),true,(101109/500000)⟩⟩, .regular ⟨.polynomial 47,[13, 91, 101, 10, 104, 3, 33],⟨areaIndex (3,4,7),true,(33101/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33101/250000)⟩, ⟨areaIndex (3,7,9),true,(101109/500000)⟩, ⟨areaIndex (0,2,8),true,(291459/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(96439/1000000)⟩, ⟨areaIndex (4,8,9),true,(184019/1000000)⟩, ⟨areaIndex (4,7,9),true,(36097/200000)⟩,
   ⟨areaIndex (4,8,9),true,(159909/1000000)⟩, ⟨areaIndex (2,5,8),true,(38027/200000)⟩, ⟨areaIndex (2,7,9),true,(71513/500000)⟩,
   ⟨areaIndex (0,7,8),true,(26399/250000)⟩, ⟨areaIndex (0,3,5),true,(25629/250000)⟩, ⟨areaIndex (3,8,9),true,(229031/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[91, 19, 85],⟨areaIndex (0,2,9),false,(328761/500000)⟩⟩, .regular ⟨.polynomial 24,[91, 119, 2],⟨areaIndex (0,3,7),false,(491919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 11, 96],⟨areaIndex (0,4,7),true,(64247/200000)⟩⟩, .regular ⟨.polynomial 27,[12, 121, 95],⟨areaIndex (0,8,9),true,(72899/250000)⟩⟩,
   .regular ⟨.polynomial 30,[109, 106, 4],⟨areaIndex (2,3,4),true,(79601/250000)⟩⟩, .regular ⟨.polynomial 31,[110, 104, 8],⟨areaIndex (2,3,8),true,(282439/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[107, 13, 44],⟨areaIndex (2,4,5),true,(8227/20000)⟩⟩, .regular ⟨.polynomial 33,[106, 15, 99],⟨areaIndex (2,8,9),true,(164513/500000)⟩⟩,
   .support 35 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [0, 49] ⟨areaIndex (0,2,9),true,(187509/1000000)⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [22, 39] ⟨areaIndex (1,4,5),true,(67313/500000)⟩,
   .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(37909/125000)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(170399/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(170399/250000)⟩, ⟨areaIndex (1,2,5),true,(37909/125000)⟩, ⟨areaIndex (1,4,5),true,(67313/500000)⟩,
   ⟨areaIndex (0,2,9),true,(187509/1000000)⟩, ⟨areaIndex (2,8,9),true,(164513/500000)⟩, ⟨areaIndex (2,4,5),true,(8227/20000)⟩,
   ⟨areaIndex (2,3,8),true,(282439/1000000)⟩, ⟨areaIndex (2,3,4),true,(79601/250000)⟩, ⟨areaIndex (0,8,9),true,(72899/250000)⟩,
   ⟨areaIndex (0,4,7),true,(64247/200000)⟩, ⟨areaIndex (0,3,7),false,(491919/1000000)⟩, ⟨areaIndex (0,2,9),false,(328761/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(11773/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[104, 7, 136, 15, 104],⟨areaIndex (0,2,8),false,(515207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[105, 8, 137, 16, 5, 104],⟨areaIndex (0,8,9),false,(54469/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[106, 9, 138, 17, 25, 121],⟨areaIndex (3,5,8),true,(6561/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[107, 10, 139, 18, 35, 119],⟨areaIndex (3,8,9),true,(230087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 20, 26, 140, 138, 115, 30],⟨areaIndex (4,5,8),true,(134821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[108, 1, 14, 141, 144, 137],⟨areaIndex (0,4,8),true,(24709/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[109, 2, 15, 142, 110, 122],⟨areaIndex (2,3,8),false,(55561/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[110, 3, 16, 143, 19, 105],⟨areaIndex (2,8,9),false,(101467/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[111, 4, 17, 144, 111],⟨areaIndex (3,8,9),false,(402541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[111, 27, 140, 19, 154, 37, 137],⟨areaIndex (1,2,7),true,(60913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 115, 141, 32, 154, 44, 110],⟨areaIndex (1,4,7),false,(568453/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(568453/1000000)⟩, ⟨areaIndex (1,2,7),true,(60913/500000)⟩, ⟨areaIndex (3,8,9),false,(402541/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(101467/200000)⟩, ⟨areaIndex (2,3,8),false,(55561/125000)⟩, ⟨areaIndex (0,4,8),true,(24709/200000)⟩,
   ⟨areaIndex (4,5,8),true,(134821/1000000)⟩, ⟨areaIndex (3,8,9),true,(230087/1000000)⟩, ⟨areaIndex (3,5,8),true,(6561/62500)⟩,
   ⟨areaIndex (0,8,9),false,(54469/125000)⟩, ⟨areaIndex (0,2,8),false,(515207/1000000)⟩, ⟨areaIndex (2,3,4),false,(11773/20000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 116, 142, 33, 143, 28],⟨areaIndex (4,7,9),true,(18739/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 25, 127, 130, 13, 70],⟨areaIndex (4,5,7),false,(128643/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 29, 125, 131, 111, 4],⟨areaIndex (3,7,9),false,(176393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 119, 35, 126, 47, 150, 46],⟨areaIndex (0,3,7),true,(78611/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[7, 120, 36, 127, 30, 24],⟨areaIndex (0,7,8),true,(334/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[8, 121, 37, 128, 24, 126, 125],⟨areaIndex (3,4,7),true,(67159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[4, 123, 124, 12, 45, 19, 7],⟨areaIndex (1,2,8),true,(99357/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[5, 124, 125, 13, 21, 7],⟨areaIndex (1,4,8),false,(169323/500000)⟩⟩,
   .regular ⟨.polynomial 0,[3, 131],⟨areaIndex (0,2,3),true,(70673/100000)⟩⟩, .regular ⟨.polynomial 1,[36, 125],⟨areaIndex (0,3,9),true,(696289/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 15, 135],⟨areaIndex (0,2,4),true,(127001/250000)⟩⟩, .regular ⟨.polynomial 40,[6, 153, 127],⟨areaIndex (0,8,9),true,(3661/12500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(3661/12500)⟩, ⟨areaIndex (0,2,4),true,(127001/250000)⟩, ⟨areaIndex (0,3,9),true,(696289/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(70673/100000)⟩, ⟨areaIndex (1,4,8),false,(169323/500000)⟩, ⟨areaIndex (1,2,8),true,(99357/500000)⟩,
   ⟨areaIndex (3,4,7),true,(67159/500000)⟩, ⟨areaIndex (0,7,8),true,(334/3125)⟩, ⟨areaIndex (0,3,7),true,(78611/250000)⟩,
   ⟨areaIndex (3,7,9),false,(176393/500000)⟩, ⟨areaIndex (4,5,7),false,(128643/250000)⟩, ⟨areaIndex (4,7,9),true,(18739/100000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 41,[13, 148, 141],⟨areaIndex (1,2,3),true,(153913/500000)⟩⟩, .regular ⟨.polynomial 42,[6, 147, 138],⟨areaIndex (1,2,4),true,(192357/500000)⟩⟩,
   .regular ⟨.polynomial 43,[143, 140, 8],⟨areaIndex (2,3,4),true,(160159/500000)⟩⟩, .regular ⟨.polynomial 50,[23, 42, 132],⟨areaIndex (3,5,7),true,(58883/200000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 134, 133],⟨areaIndex (4,5,7),true,(320821/1000000)⟩⟩, .regular ⟨.polynomial 6,[167, 5, 164, 160, 131],⟨areaIndex (0,4,8),true,(7733/62500)⟩⟩,
   .regular ⟨.polynomial 9,[165, 145, 8, 36, 133],⟨areaIndex (3,8,9),true,(57629/250000)⟩⟩, .regular ⟨.polynomial 51,[8, 141, 164, 4, 31],⟨areaIndex (0,3,4),true,(113019/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[174, 150, 54, 33, 132],⟨areaIndex (0,2,5),true,(96581/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 143, 166, 151, 33],⟨areaIndex (0,3,5),true,(10787/100000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 138, 164, 49, 19],⟨areaIndex (0,7,8),true,(21663/200000)⟩⟩, .regular ⟨.polynomial 12,[152, 139, 146, 48, 129],⟨areaIndex (2,7,9),true,(73297/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(73297/500000)⟩, ⟨areaIndex (0,7,8),true,(21663/200000)⟩, ⟨areaIndex (0,3,5),true,(10787/100000)⟩,
   ⟨areaIndex (0,2,5),true,(96581/1000000)⟩, ⟨areaIndex (0,3,4),true,(113019/1000000)⟩, ⟨areaIndex (3,8,9),true,(57629/250000)⟩,
   ⟨areaIndex (0,4,8),true,(7733/62500)⟩, ⟨areaIndex (4,5,7),true,(320821/1000000)⟩, ⟨areaIndex (3,5,7),true,(58883/200000)⟩,
   ⟨areaIndex (2,3,4),true,(160159/500000)⟩, ⟨areaIndex (1,2,4),true,(192357/500000)⟩, ⟨areaIndex (1,2,3),true,(153913/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[42, 141, 147, 32, 130],⟨areaIndex (2,5,8),true,(24047/125000)⟩⟩, .regular ⟨.polynomial 46,[143, 15, 141, 5, 24, 172, 47],⟨areaIndex (4,8,9),true,(188431/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 151, 143, 11, 34, 152, 38],⟨areaIndex (3,7,8),true,(491/5000)⟩⟩, .regular ⟨.polynomial 22,[18, 143, 45, 169, 174, 3, 24],⟨areaIndex (0,2,8),true,(59881/200000)⟩⟩,
   .regular ⟨.polynomial 22,[19, 144, 46, 170, 175, 4, 38],⟨areaIndex (3,7,9),true,(25627/125000)⟩⟩, .regular ⟨.polynomial 47,[14, 145, 155, 10, 158, 3, 32],⟨areaIndex (3,4,7),true,(27103/200000)⟩⟩,
   .regular ⟨.polynomial 23,[145, 20, 139],⟨areaIndex (0,2,9),false,(656169/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 40, 47],⟨areaIndex (0,2,9),true,(192679/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[146, 174, 3],⟨areaIndex (0,3,7),false,(489121/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 10, 151],⟨areaIndex (0,4,7),true,(325043/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 176, 150],⟨areaIndex (0,8,9),true,(58863/200000)⟩⟩, .regular ⟨.polynomial 30,[164, 161, 5],⟨areaIndex (2,3,4),true,(64303/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(64303/200000)⟩, ⟨areaIndex (0,8,9),true,(58863/200000)⟩, ⟨areaIndex (0,4,7),true,(325043/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(489121/1000000)⟩, ⟨areaIndex (0,2,9),true,(192679/1000000)⟩, ⟨areaIndex (0,2,9),false,(656169/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(27103/200000)⟩, ⟨areaIndex (3,7,9),true,(25627/125000)⟩, ⟨areaIndex (0,2,8),true,(59881/200000)⟩,
   ⟨areaIndex (3,7,8),true,(491/5000)⟩, ⟨areaIndex (4,8,9),true,(188431/1000000)⟩, ⟨areaIndex (2,5,8),true,(24047/125000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 31,[165, 159, 9],⟨areaIndex (2,3,8),true,(1421/5000)⟩⟩, .regular ⟨.polynomial 55,[41, 53, 18],⟨areaIndex (2,3,9),true,(57527/500000)⟩⟩,
   .regular ⟨.polynomial 32,[163, 13, 44],⟨areaIndex (2,4,5),true,(420197/1000000)⟩⟩, .regular ⟨.polynomial 33,[162, 15, 155],⟨areaIndex (2,8,9),true,(166297/500000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [23, 40] ⟨areaIndex (1,4,5),true,(142549/1000000)⟩, .regular ⟨.polynomial 36,[28],⟨areaIndex (1,2,5),true,(153913/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(135697/200000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(579803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[159, 7, 191, 16, 159],⟨areaIndex (0,2,8),false,(256723/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[160, 8, 192, 17, 13, 159],⟨areaIndex (0,8,9),false,(54207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[161, 9, 193, 18, 24, 176],⟨areaIndex (3,5,8),true,(106887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[162, 10, 194, 19, 37, 9],⟨areaIndex (3,8,9),true,(46839/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(46839/200000)⟩, ⟨areaIndex (3,5,8),true,(106887/1000000)⟩, ⟨areaIndex (0,8,9),false,(54207/125000)⟩,
   ⟨areaIndex (0,2,8),false,(256723/500000)⟩, ⟨areaIndex (2,3,4),false,(579803/1000000)⟩, ⟨areaIndex (2,4,5),false,(135697/200000)⟩,
   ⟨areaIndex (1,2,5),true,(153913/500000)⟩, ⟨areaIndex (1,4,5),true,(142549/1000000)⟩, ⟨areaIndex (2,8,9),true,(166297/500000)⟩,
   ⟨areaIndex (2,4,5),true,(420197/1000000)⟩, ⟨areaIndex (2,3,9),true,(57527/500000)⟩, ⟨areaIndex (2,3,8),true,(1421/5000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 195, 193, 170, 31],⟨areaIndex (4,5,8),true,(136317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[163, 1, 14, 196, 29, 192],⟨areaIndex (0,4,8),true,(62127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[164, 2, 15, 197, 165, 12],⟨areaIndex (2,3,8),false,(219403/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[165, 3, 16, 198, 20, 160],⟨areaIndex (2,8,9),false,(126493/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[166, 4, 17, 199, 166],⟨areaIndex (3,8,9),false,(199911/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[166, 52, 195, 19, 209, 39, 192],⟨areaIndex (1,2,7),true,(7739/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 170, 196, 31, 209, 46, 165],⟨areaIndex (1,4,7),false,(280343/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 171, 197, 32, 198, 29],⟨areaIndex (4,7,9),true,(94621/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 182, 185, 13, 125],⟨areaIndex (4,5,7),false,(509911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 180, 186, 166, 4],⟨areaIndex (3,7,9),false,(175399/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 174, 34, 181, 49, 205, 48],⟨areaIndex (0,3,7),true,(316693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[7, 175, 35, 182, 31, 24],⟨areaIndex (0,7,8),true,(13641/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(13641/125000)⟩, ⟨areaIndex (0,3,7),true,(316693/1000000)⟩, ⟨areaIndex (3,7,9),false,(175399/500000)⟩,
   ⟨areaIndex (4,5,7),false,(509911/1000000)⟩, ⟨areaIndex (4,7,9),true,(94621/500000)⟩, ⟨areaIndex (1,4,7),false,(280343/500000)⟩,
   ⟨areaIndex (1,2,7),true,(7739/62500)⟩, ⟨areaIndex (3,8,9),false,(199911/500000)⟩, ⟨areaIndex (2,8,9),false,(126493/250000)⟩,
   ⟨areaIndex (2,3,8),false,(219403/500000)⟩, ⟨areaIndex (0,4,8),true,(62127/500000)⟩, ⟨areaIndex (4,5,8),true,(136317/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 177, 178, 11, 46, 18, 6],⟨areaIndex (1,2,8),true,(40993/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 178, 179, 12, 20, 6],⟨areaIndex (1,4,8),false,(330167/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 185],⟨areaIndex (0,2,3),true,(354489/500000)⟩⟩, .regular ⟨.polynomial 1,[36, 179],⟨areaIndex (0,3,9),true,(13961/20000)⟩⟩,
   .regular ⟨.polynomial 49,[36, 14, 189],⟨areaIndex (0,2,4),true,(516659/1000000)⟩⟩, .regular ⟨.polynomial 40,[5, 207, 181],⟨areaIndex (0,8,9),true,(36891/125000)⟩⟩,
   .regular ⟨.polynomial 41,[12, 202, 195],⟨areaIndex (1,2,3),true,(4841/15625)⟩⟩, .regular ⟨.polynomial 42,[6, 201, 192],⟨areaIndex (1,2,4),true,(78193/200000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 41, 185],⟨areaIndex (3,5,7),true,(298087/1000000)⟩⟩, .regular ⟨.polynomial 44,[20, 187, 186],⟨areaIndex (4,5,7),true,(322317/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 4, 217, 213, 184],⟨areaIndex (0,4,8),true,(124371/1000000)⟩⟩, .regular ⟨.polynomial 9,[218, 33, 7, 34, 186],⟨areaIndex (3,8,9),true,(234757/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(234757/1000000)⟩, ⟨areaIndex (0,4,8),true,(124371/1000000)⟩, ⟨areaIndex (4,5,7),true,(322317/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(298087/1000000)⟩, ⟨areaIndex (1,2,4),true,(78193/200000)⟩, ⟨areaIndex (1,2,3),true,(4841/15625)⟩,
   ⟨areaIndex (0,8,9),true,(36891/125000)⟩, ⟨areaIndex (0,2,4),true,(516659/1000000)⟩, ⟨areaIndex (0,3,9),true,(13961/20000)⟩,
   ⟨areaIndex (0,2,3),true,(354489/500000)⟩, ⟨areaIndex (1,4,8),false,(330167/1000000)⟩, ⟨areaIndex (1,2,8),true,(40993/200000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 51,[7, 194, 217, 36, 29],⟨areaIndex (0,3,4),true,(14361/125000)⟩⟩, .regular ⟨.polynomial 52,[227, 203, 51, 31, 185],⟨areaIndex (0,2,5),true,(98717/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 196, 219, 204, 31],⟨areaIndex (0,3,5),true,(108657/1000000)⟩⟩, .regular ⟨.polynomial 11,[16, 191, 217, 48, 17],⟨areaIndex (0,7,8),true,(13749/125000)⟩⟩,
   .regular ⟨.polynomial 12,[205, 192, 199, 47, 182],⟨areaIndex (2,7,9),true,(9249/62500)⟩⟩, .regular ⟨.polynomial 13,[40, 194, 200, 30, 183],⟨areaIndex (2,5,8),true,(194199/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[196, 14, 194, 5, 22, 225, 45],⟨areaIndex (4,8,9),true,(190551/1000000)⟩⟩, .regular ⟨.polynomial 53,[10, 204, 196, 43, 32, 205, 36],⟨areaIndex (3,7,8),true,(99579/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 196, 43, 222, 227, 3, 22],⟨areaIndex (0,2,8),true,(302533/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 197, 44, 223, 228, 4, 36],⟨areaIndex (3,7,9),true,(206697/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[46, 198, 208, 10, 211, 3, 30],⟨areaIndex (3,4,7),true,(137269/1000000)⟩⟩, .regular ⟨.polynomial 23,[198, 19, 192],⟨areaIndex (0,2,9),false,(81801/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),false,(81801/125000)⟩, ⟨areaIndex (3,4,7),true,(137269/1000000)⟩, ⟨areaIndex (3,7,9),true,(206697/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(302533/1000000)⟩, ⟨areaIndex (3,7,8),true,(99579/1000000)⟩, ⟨areaIndex (4,8,9),true,(190551/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(194199/1000000)⟩, ⟨areaIndex (2,7,9),true,(9249/62500)⟩, ⟨areaIndex (0,7,8),true,(13749/125000)⟩,
   ⟨areaIndex (0,3,5),true,(108657/1000000)⟩, ⟨areaIndex (0,2,5),true,(98717/1000000)⟩, ⟨areaIndex (0,3,4),true,(14361/125000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 54,[3, 38, 44],⟨areaIndex (0,2,9),true,(201471/1000000)⟩⟩, .regular ⟨.polynomial 24,[199, 227, 3],⟨areaIndex (0,3,7),false,(6093/12500)⟩⟩,
   .regular ⟨.polynomial 26,[15, 10, 204],⟨areaIndex (0,4,7),true,(327363/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 229, 203],⟨areaIndex (0,8,9),true,(36999/125000)⟩⟩,
   .regular ⟨.polynomial 30,[217, 214, 5],⟨areaIndex (2,3,4),true,(323269/1000000)⟩⟩, .regular ⟨.polynomial 31,[218, 212, 9],⟨areaIndex (2,3,8),true,(285579/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[39, 50, 18],⟨areaIndex (2,3,9),true,(25709/200000)⟩⟩, .regular ⟨.polynomial 32,[216, 13, 42],⟨areaIndex (2,4,5),true,(105879/250000)⟩⟩,
   .regular ⟨.polynomial 33,[215, 15, 208],⟨areaIndex (2,8,9),true,(10437/31250)⟩⟩, .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [23, 38] ⟨areaIndex (1,4,5),true,(145661/1000000)⟩,
   .regular ⟨.polynomial 36,[27],⟨areaIndex (1,2,5),true,(4841/15625)⟩⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(676731/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(676731/1000000)⟩, ⟨areaIndex (1,2,5),true,(4841/15625)⟩, ⟨areaIndex (1,4,5),true,(145661/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(10437/31250)⟩, ⟨areaIndex (2,4,5),true,(105879/250000)⟩, ⟨areaIndex (2,3,9),true,(25709/200000)⟩,
   ⟨areaIndex (2,3,8),true,(285579/1000000)⟩, ⟨areaIndex (2,3,4),true,(323269/1000000)⟩, ⟨areaIndex (0,8,9),true,(36999/125000)⟩,
   ⟨areaIndex (0,4,7),true,(327363/1000000)⟩, ⟨areaIndex (0,3,7),false,(6093/12500)⟩, ⟨areaIndex (0,2,9),true,(201471/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(144121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[212, 7, 244, 16, 212],⟨areaIndex (0,2,8),false,(512067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[213, 8, 245, 17, 13, 212],⟨areaIndex (0,8,9),false,(431519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[214, 9, 246, 18, 24, 229],⟨areaIndex (3,5,8),true,(53653/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[215, 10, 247, 19, 36, 9],⟨areaIndex (3,8,9),true,(237247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 248, 246, 223, 31],⟨areaIndex (4,5,8),true,(8547/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[216, 1, 14, 249, 29, 245],⟨areaIndex (0,4,8),true,(125197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[217, 2, 15, 250, 218, 12],⟨areaIndex (2,3,8),false,(217657/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[218, 3, 16, 251, 20, 213],⟨areaIndex (2,8,9),false,(504667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[219, 4, 17, 252, 219],⟨areaIndex (3,8,9),false,(79629/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[219, 50, 248, 19, 262, 38, 245],⟨areaIndex (1,2,7),true,(31121/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 223, 249, 31, 262, 45, 218],⟨areaIndex (1,4,7),false,(278603/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(278603/500000)⟩, ⟨areaIndex (1,2,7),true,(31121/250000)⟩, ⟨areaIndex (3,8,9),false,(79629/200000)⟩,
   ⟨areaIndex (2,8,9),false,(504667/1000000)⟩, ⟨areaIndex (2,3,8),false,(217657/500000)⟩, ⟨areaIndex (0,4,8),true,(125197/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(8547/62500)⟩, ⟨areaIndex (3,8,9),true,(237247/1000000)⟩, ⟨areaIndex (3,5,8),true,(53653/500000)⟩,
   ⟨areaIndex (0,8,9),false,(431519/1000000)⟩, ⟨areaIndex (0,2,8),false,(512067/1000000)⟩, ⟨areaIndex (2,3,4),false,(144121/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 224, 250, 32, 251, 29],⟨areaIndex (4,7,9),true,(47659/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 235, 238, 13, 178],⟨areaIndex (4,5,7),false,(63469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 233, 239, 219, 4],⟨areaIndex (3,7,9),false,(6991/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 227, 34, 234, 48, 258, 47],⟨areaIndex (0,3,7),true,(31801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[7, 228, 35, 235, 31, 24],⟨areaIndex (0,7,8),true,(13787/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 230, 231, 11, 45, 18, 6],⟨areaIndex (1,2,8),true,(207239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[4, 231, 232, 12, 20, 6],⟨areaIndex (1,4,8),false,(326411/1000000)⟩⟩, .regular ⟨.polynomial 0,[2, 238],⟨areaIndex (0,2,3),true,(355073/500000)⟩⟩,
   .regular ⟨.polynomial 1,[36, 232],⟨areaIndex (0,3,9),true,(699429/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 14, 242],⟨areaIndex (0,2,4),true,(52073/100000)⟩⟩,
   .regular ⟨.polynomial 40,[5, 260, 234],⟨areaIndex (0,8,9),true,(37037/125000)⟩⟩, .regular ⟨.polynomial 41,[12, 255, 248],⟨areaIndex (1,2,3),true,(77621/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(77621/250000)⟩, ⟨areaIndex (0,8,9),true,(37037/125000)⟩, ⟨areaIndex (0,2,4),true,(52073/100000)⟩,
   ⟨areaIndex (0,3,9),true,(699429/1000000)⟩, ⟨areaIndex (0,2,3),true,(355073/500000)⟩, ⟨areaIndex (1,4,8),false,(326411/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(207239/1000000)⟩, ⟨areaIndex (0,7,8),true,(13787/125000)⟩, ⟨areaIndex (0,3,7),true,(31801/100000)⟩,
   ⟨areaIndex (3,7,9),false,(6991/20000)⟩, ⟨areaIndex (4,5,7),false,(63469/125000)⟩, ⟨areaIndex (4,7,9),true,(47659/250000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[6, 254, 245],⟨areaIndex (1,2,4),true,(393239/1000000)⟩⟩, .regular ⟨.polynomial 50,[21, 41, 238],⟨areaIndex (3,5,7),true,(59977/200000)⟩⟩,
   .regular ⟨.polynomial 44,[20, 240, 239],⟨areaIndex (4,5,7),true,(5043/15625)⟩⟩, .regular ⟨.polynomial 6,[50, 4, 270, 266, 237],⟨areaIndex (0,4,8),true,(62621/500000)⟩⟩,
   .regular ⟨.polynomial 9,[271, 33, 7, 34, 239],⟨areaIndex (3,8,9),true,(237689/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 247, 270, 36, 29],⟨areaIndex (0,3,4),true,(57993/500000)⟩⟩,
   .regular ⟨.polynomial 52,[280, 256, 51, 31, 238],⟨areaIndex (0,2,5),true,(99181/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 249, 272, 257, 31],⟨areaIndex (0,3,5),true,(109003/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[16, 244, 270, 48, 17],⟨areaIndex (0,7,8),true,(55551/500000)⟩⟩, .regular ⟨.polynomial 12,[258, 245, 252, 47, 235],⟨areaIndex (2,7,9),true,(74409/500000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 247, 253, 30, 236],⟨areaIndex (2,5,8),true,(48773/250000)⟩⟩, .regular ⟨.polynomial 46,[249, 14, 247, 5, 22, 278, 45],⟨areaIndex (4,8,9),true,(191947/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(191947/1000000)⟩, ⟨areaIndex (2,5,8),true,(48773/250000)⟩, ⟨areaIndex (2,7,9),true,(74409/500000)⟩,
   ⟨areaIndex (0,7,8),true,(55551/500000)⟩, ⟨areaIndex (0,3,5),true,(109003/1000000)⟩, ⟨areaIndex (0,2,5),true,(99181/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(57993/500000)⟩, ⟨areaIndex (3,8,9),true,(237689/1000000)⟩, ⟨areaIndex (0,4,8),true,(62621/500000)⟩,
   ⟨areaIndex (4,5,7),true,(5043/15625)⟩, ⟨areaIndex (3,5,7),true,(59977/200000)⟩, ⟨areaIndex (1,2,4),true,(393239/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 53,[10, 257, 249, 43, 32, 258, 36],⟨areaIndex (3,7,8),true,(100383/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 249, 43, 275, 280, 3, 22],⟨areaIndex (0,2,8),true,(4758/15625)⟩⟩,
   .regular ⟨.polynomial 22,[18, 250, 44, 276, 281, 4, 36],⟨areaIndex (3,7,9),true,(51967/250000)⟩⟩, .regular ⟨.polynomial 47,[46, 251, 261, 10, 264, 3, 30],⟨areaIndex (3,4,7),true,(27749/200000)⟩⟩,
   .regular ⟨.polynomial 23,[251, 19, 245],⟨areaIndex (0,2,9),false,(653029/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 38, 44],⟨areaIndex (0,2,9),true,(206977/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 280, 3],⟨areaIndex (0,3,7),false,(486269/1000000)⟩⟩, .regular ⟨.polynomial 26,[15, 10, 257],⟨areaIndex (0,4,7),true,(5146/15625)⟩⟩,
   .regular ⟨.polynomial 27,[11, 282, 256],⟨areaIndex (0,8,9),true,(148551/500000)⟩⟩, .regular ⟨.polynomial 30,[270, 267, 5],⟨areaIndex (2,3,4),true,(64949/200000)⟩⟩,
   .regular ⟨.polynomial 31,[271, 265, 9],⟨areaIndex (2,3,8),true,(286383/1000000)⟩⟩, .regular ⟨.polynomial 55,[39, 50, 18],⟨areaIndex (2,3,9),true,(136359/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,9),true,(136359/1000000)⟩, ⟨areaIndex (2,3,8),true,(286383/1000000)⟩, ⟨areaIndex (2,3,4),true,(64949/200000)⟩,
   ⟨areaIndex (0,8,9),true,(148551/500000)⟩, ⟨areaIndex (0,4,7),true,(5146/15625)⟩, ⟨areaIndex (0,3,7),false,(486269/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(206977/1000000)⟩, ⟨areaIndex (0,2,9),false,(653029/1000000)⟩, ⟨areaIndex (3,4,7),true,(27749/200000)⟩,
   ⟨areaIndex (3,7,9),true,(51967/250000)⟩, ⟨areaIndex (0,2,8),true,(4758/15625)⟩, ⟨areaIndex (3,7,8),true,(100383/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 32,[269, 13, 42],⟨areaIndex (2,4,5),true,(106211/250000)⟩⟩, .regular ⟨.polynomial 33,[268, 15, 261],⟨areaIndex (2,8,9),true,(167409/500000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [23, 38] ⟨areaIndex (1,4,5),true,(29391/200000)⟩, .regular ⟨.polynomial 36,[27],⟨areaIndex (1,2,5),true,(77621/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(135051/200000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(143789/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[265, 7, 297, 16, 265],⟨areaIndex (0,2,8),false,(511263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[266, 8, 298, 17, 13, 265],⟨areaIndex (0,8,9),false,(430233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[267, 9, 299, 18, 24, 282],⟨areaIndex (3,5,8),true,(21503/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[268, 10, 300, 19, 36, 9],⟨areaIndex (3,8,9),true,(7473/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 301, 299, 276, 31],⟨areaIndex (4,5,8),true,(6847/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[269, 1, 14, 302, 29, 298],⟨areaIndex (0,4,8),true,(62887/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(62887/500000)⟩, ⟨areaIndex (4,5,8),true,(6847/50000)⟩, ⟨areaIndex (3,8,9),true,(7473/31250)⟩,
   ⟨areaIndex (3,5,8),true,(21503/200000)⟩, ⟨areaIndex (0,8,9),false,(430233/1000000)⟩, ⟨areaIndex (0,2,8),false,(511263/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(143789/250000)⟩, ⟨areaIndex (2,4,5),false,(135051/200000)⟩, ⟨areaIndex (1,2,5),true,(77621/250000)⟩,
   ⟨areaIndex (1,4,5),true,(29391/200000)⟩, ⟨areaIndex (2,8,9),true,(167409/500000)⟩, ⟨areaIndex (2,4,5),true,(106211/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[270, 2, 15, 303, 271, 12],⟨areaIndex (2,3,8),false,(86627/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[271, 3, 16, 304, 20, 266],⟨areaIndex (2,8,9),false,(5037/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[272, 4, 17, 305, 272],⟨areaIndex (3,8,9),false,(79407/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[272, 50, 301, 19, 315, 38, 298],⟨areaIndex (1,2,7),true,(31181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 276, 302, 31, 315, 45, 271],⟨areaIndex (1,4,7),false,(277693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 277, 303, 32, 304, 29],⟨areaIndex (4,7,9),true,(47877/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 288, 291, 13, 231],⟨areaIndex (4,5,7),false,(506363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 286, 292, 272, 4],⟨areaIndex (3,7,9),false,(174373/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 280, 34, 287, 48, 311, 47],⟨areaIndex (0,3,7),true,(318913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 282, 283, 10, 44, 17, 5],⟨areaIndex (1,2,8),true,(208157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 283, 284, 11, 19, 5],⟨areaIndex (1,4,8),false,(324389/1000000)⟩⟩, .regular ⟨.polynomial 0,[38, 290],⟨areaIndex (0,2,3),true,(88869/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(88869/125000)⟩, ⟨areaIndex (1,4,8),false,(324389/1000000)⟩, ⟨areaIndex (1,2,8),true,(208157/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(318913/1000000)⟩, ⟨areaIndex (3,7,9),false,(174373/500000)⟩, ⟨areaIndex (4,5,7),false,(506363/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(47877/250000)⟩, ⟨areaIndex (1,4,7),false,(277693/500000)⟩, ⟨areaIndex (1,2,7),true,(31181/250000)⟩,
   ⟨areaIndex (3,8,9),false,(79407/200000)⟩, ⟨areaIndex (2,8,9),false,(5037/10000)⟩, ⟨areaIndex (2,3,8),false,(86627/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 1,[35, 284],⟨areaIndex (0,3,9),true,(700233/1000000)⟩⟩, .regular ⟨.polynomial 49,[35, 13, 294],⟨areaIndex (0,2,4),true,(261643/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 306, 299],⟨areaIndex (1,2,3),true,(77681/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 305, 296],⟨areaIndex (1,2,4),true,(394157/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 39, 289],⟨areaIndex (3,5,7),true,(150449/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 291, 290],⟨areaIndex (4,5,7),true,(16147/50000)⟩⟩,
   .regular ⟨.polynomial 9,[321, 30, 5, 31, 289],⟨areaIndex (3,8,9),true,(47879/200000)⟩⟩, .regular ⟨.polynomial 51,[5, 297, 320, 33, 26],⟨areaIndex (0,3,4),true,(23359/200000)⟩⟩,
   .regular ⟨.polynomial 52,[330, 306, 48, 28, 288],⟨areaIndex (0,2,5),true,(49681/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 299, 322, 307, 28],⟨areaIndex (0,3,5),true,(54633/500000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 294, 320, 45, 14],⟨areaIndex (0,7,8),true,(111813/1000000)⟩⟩, .regular ⟨.polynomial 12,[308, 295, 302, 44, 285],⟨areaIndex (2,7,9),true,(747/5000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(747/5000)⟩, ⟨areaIndex (0,7,8),true,(111813/1000000)⟩, ⟨areaIndex (0,3,5),true,(54633/500000)⟩,
   ⟨areaIndex (0,2,5),true,(49681/500000)⟩, ⟨areaIndex (0,3,4),true,(23359/200000)⟩, ⟨areaIndex (3,8,9),true,(47879/200000)⟩,
   ⟨areaIndex (4,5,7),true,(16147/50000)⟩, ⟨areaIndex (3,5,7),true,(150449/500000)⟩, ⟨areaIndex (1,2,4),true,(394157/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(77681/250000)⟩, ⟨areaIndex (0,2,4),true,(261643/500000)⟩, ⟨areaIndex (0,3,9),true,(700233/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 13,[37, 297, 303, 27, 286],⟨areaIndex (2,5,8),true,(39119/200000)⟩⟩, .regular ⟨.polynomial 46,[299, 12, 297, 5, 19, 328, 42],⟨areaIndex (4,8,9),true,(48221/250000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 307, 299, 40, 29, 308, 33],⟨areaIndex (3,7,8),true,(50487/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 299, 40, 325, 330, 3, 19],⟨areaIndex (0,2,8),true,(305799/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 300, 41, 326, 331, 4, 33],⟨areaIndex (3,7,9),true,(208593/1000000)⟩⟩, .regular ⟨.polynomial 47,[43, 301, 311, 10, 314, 3, 27],⟨areaIndex (3,4,7),true,(34943/250000)⟩⟩,
   .regular ⟨.polynomial 23,[301, 17, 295],⟨areaIndex (0,2,9),false,(26089/40000)⟩⟩, .regular ⟨.polynomial 54,[3, 35, 41],⟨areaIndex (0,2,9),true,(13149/62500)⟩⟩,
   .regular ⟨.polynomial 24,[302, 330, 3],⟨areaIndex (0,3,7),false,(60693/125000)⟩⟩, .regular ⟨.polynomial 26,[33, 10, 307],⟨areaIndex (0,4,7),true,(330587/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 332, 306],⟨areaIndex (0,8,9),true,(297813/1000000)⟩⟩, .regular ⟨.polynomial 30,[320, 317, 5],⟨areaIndex (2,3,4),true,(81443/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(81443/250000)⟩, ⟨areaIndex (0,8,9),true,(297813/1000000)⟩, ⟨areaIndex (0,4,7),true,(330587/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(60693/125000)⟩, ⟨areaIndex (0,2,9),true,(13149/62500)⟩, ⟨areaIndex (0,2,9),false,(26089/40000)⟩,
   ⟨areaIndex (3,4,7),true,(34943/250000)⟩, ⟨areaIndex (3,7,9),true,(208593/1000000)⟩, ⟨areaIndex (0,2,8),true,(305799/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(50487/500000)⟩, ⟨areaIndex (4,8,9),true,(48221/250000)⟩, ⟨areaIndex (2,5,8),true,(39119/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 31,[321, 315, 9],⟨areaIndex (2,3,8),true,(143487/500000)⟩⟩, .regular ⟨.polynomial 55,[36, 47, 18],⟨areaIndex (2,3,9),true,(70539/500000)⟩⟩,
   .regular ⟨.polynomial 32,[319, 13, 39],⟨areaIndex (2,4,5),true,(85107/200000)⟩⟩, .regular ⟨.polynomial 33,[318, 15, 311],⟨areaIndex (2,8,9),true,(1677/5000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [22, 35] ⟨areaIndex (1,4,5),true,(4613/31250)⟩, .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(77681/250000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(168557/250000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(114893/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[315, 7, 347, 16, 315],⟨areaIndex (0,2,8),false,(31917/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[316, 8, 348, 17, 13, 315],⟨areaIndex (0,8,9),false,(85871/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[317, 9, 349, 18, 24, 332],⟨areaIndex (3,5,8),true,(13459/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[318, 10, 350, 19, 34, 9],⟨areaIndex (3,8,9),true,(7511/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(7511/31250)⟩, ⟨areaIndex (3,5,8),true,(13459/125000)⟩, ⟨areaIndex (0,8,9),false,(85871/200000)⟩,
   ⟨areaIndex (0,2,8),false,(31917/62500)⟩, ⟨areaIndex (2,3,4),false,(114893/200000)⟩, ⟨areaIndex (2,4,5),false,(168557/250000)⟩,
   ⟨areaIndex (1,2,5),true,(77681/250000)⟩, ⟨areaIndex (1,4,5),true,(4613/31250)⟩, ⟨areaIndex (2,8,9),true,(1677/5000)⟩,
   ⟨areaIndex (2,4,5),true,(85107/200000)⟩, ⟨areaIndex (2,3,9),true,(70539/500000)⟩, ⟨areaIndex (2,3,8),true,(143487/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 351, 349, 326, 30],⟨areaIndex (4,5,8),true,(68521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[319, 1, 14, 352, 29, 348],⟨areaIndex (0,4,8),true,(25237/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[320, 2, 15, 353, 321, 12],⟨areaIndex (2,3,8),false,(431773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[321, 3, 16, 354, 20, 316],⟨areaIndex (2,8,9),false,(503123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[322, 4, 17, 355, 322],⟨areaIndex (3,8,9),false,(99081/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[322, 47, 351, 19, 365, 37, 348],⟨areaIndex (1,2,7),true,(124821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 326, 352, 31, 365, 43, 321],⟨areaIndex (1,4,7),false,(110851/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 327, 353, 32, 354, 29],⟨areaIndex (4,7,9),true,(96051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 338, 341, 13, 281],⟨areaIndex (4,5,7),false,(252733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 336, 342, 322, 4],⟨areaIndex (3,7,9),false,(348237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 330, 34, 337, 46, 361, 45],⟨areaIndex (0,3,7),true,(319469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 332, 333, 10, 43, 17, 5],⟨areaIndex (1,2,8),true,(208579/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(208579/1000000)⟩, ⟨areaIndex (0,3,7),true,(319469/1000000)⟩, ⟨areaIndex (3,7,9),false,(348237/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(252733/500000)⟩, ⟨areaIndex (4,7,9),true,(96051/500000)⟩, ⟨areaIndex (1,4,7),false,(110851/200000)⟩,
   ⟨areaIndex (1,2,7),true,(124821/1000000)⟩, ⟨areaIndex (3,8,9),false,(99081/250000)⟩, ⟨areaIndex (2,8,9),false,(503123/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(431773/1000000)⟩, ⟨areaIndex (0,4,8),true,(25237/200000)⟩, ⟨areaIndex (4,5,8),true,(68521/500000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 333, 334, 11, 19, 5],⟨areaIndex (1,4,8),false,(323143/1000000)⟩⟩, .regular ⟨.polynomial 0,[38, 340],⟨areaIndex (0,2,3),true,(711663/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 334],⟨areaIndex (0,3,9),true,(87603/125000)⟩⟩, .regular ⟨.polynomial 49,[35, 13, 344],⟨areaIndex (0,2,4),true,(65623/125000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 356, 349],⟨areaIndex (1,2,3),true,(310821/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 355, 346],⟨areaIndex (1,2,4),true,(394579/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 39, 339],⟨areaIndex (3,5,7),true,(150823/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 341, 340],⟨areaIndex (4,5,7),true,(161521/500000)⟩⟩,
   .regular ⟨.polynomial 9,[371, 30, 5, 31, 339],⟨areaIndex (3,8,9),true,(120271/500000)⟩⟩, .regular ⟨.polynomial 51,[5, 347, 370, 33, 26],⟨areaIndex (0,3,4),true,(117349/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[380, 356, 48, 28, 338],⟨areaIndex (0,2,5),true,(99471/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 349, 372, 357, 28],⟨areaIndex (0,3,5),true,(109447/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(109447/1000000)⟩, ⟨areaIndex (0,2,5),true,(99471/1000000)⟩, ⟨areaIndex (0,3,4),true,(117349/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(120271/500000)⟩, ⟨areaIndex (4,5,7),true,(161521/500000)⟩, ⟨areaIndex (3,5,7),true,(150823/500000)⟩,
   ⟨areaIndex (1,2,4),true,(394579/1000000)⟩, ⟨areaIndex (1,2,3),true,(310821/1000000)⟩, ⟨areaIndex (0,2,4),true,(65623/125000)⟩,
   ⟨areaIndex (0,3,9),true,(87603/125000)⟩, ⟨areaIndex (0,2,3),true,(711663/1000000)⟩, ⟨areaIndex (1,4,8),false,(323143/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 11,[13, 344, 370, 45, 14],⟨areaIndex (0,7,8),true,(112283/1000000)⟩⟩, .regular ⟨.polynomial 12,[358, 345, 352, 44, 335],⟨areaIndex (2,7,9),true,(468/3125)⟩⟩,
   .regular ⟨.polynomial 13,[37, 347, 353, 27, 336],⟨areaIndex (2,5,8),true,(195967/1000000)⟩⟩, .regular ⟨.polynomial 46,[349, 12, 347, 5, 19, 378, 42],⟨areaIndex (4,8,9),true,(38701/200000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 357, 349, 40, 29, 358, 33],⟨areaIndex (3,7,8),true,(20279/200000)⟩⟩, .regular ⟨.polynomial 22,[15, 349, 40, 375, 380, 3, 19],⟨areaIndex (0,2,8),true,(30669/100000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 350, 41, 376, 381, 4, 33],⟨areaIndex (3,7,9),true,(104569/500000)⟩⟩, .regular ⟨.polynomial 47,[43, 351, 361, 10, 364, 3, 27],⟨areaIndex (3,4,7),true,(140449/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[351, 17, 345],⟨areaIndex (0,2,9),false,(325817/500000)⟩⟩, .regular ⟨.polynomial 54,[3, 35, 41],⟨areaIndex (0,2,9),true,(42547/200000)⟩⟩,
   .regular ⟨.polynomial 24,[352, 380, 3],⟨areaIndex (0,3,7),false,(484999/1000000)⟩⟩, .regular ⟨.polynomial 26,[33, 10, 357],⟨areaIndex (0,4,7),true,(82867/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(82867/250000)⟩, ⟨areaIndex (0,3,7),false,(484999/1000000)⟩, ⟨areaIndex (0,2,9),true,(42547/200000)⟩,
   ⟨areaIndex (0,2,9),false,(325817/500000)⟩, ⟨areaIndex (3,4,7),true,(140449/1000000)⟩, ⟨areaIndex (3,7,9),true,(104569/500000)⟩,
   ⟨areaIndex (0,2,8),true,(30669/100000)⟩, ⟨areaIndex (3,7,8),true,(20279/200000)⟩, ⟨areaIndex (4,8,9),true,(38701/200000)⟩,
   ⟨areaIndex (2,5,8),true,(195967/1000000)⟩, ⟨areaIndex (2,7,9),true,(468/3125)⟩, ⟨areaIndex (0,7,8),true,(112283/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 27,[11, 382, 356],⟨areaIndex (0,8,9),true,(298283/1000000)⟩⟩, .regular ⟨.polynomial 30,[370, 367, 5],⟨areaIndex (2,3,4),true,(326449/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[371, 365, 9],⟨areaIndex (2,3,8),true,(57479/200000)⟩⟩, .regular ⟨.polynomial 55,[36, 47, 18],⟨areaIndex (2,3,9),true,(144169/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[369, 13, 39],⟨areaIndex (2,4,5),true,(426009/1000000)⟩⟩, .regular ⟨.polynomial 33,[368, 15, 361],⟨areaIndex (2,8,9),true,(4197/12500)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [22, 35] ⟨areaIndex (1,4,5),true,(148019/1000000)⟩, .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(310821/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(673551/1000000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(573991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[365, 7, 397, 16, 365],⟨areaIndex (0,2,8),false,(510251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[366, 8, 398, 17, 13, 365],⟨areaIndex (0,8,9),false,(214369/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(214369/500000)⟩, ⟨areaIndex (0,2,8),false,(510251/1000000)⟩, ⟨areaIndex (2,3,4),false,(573991/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(673551/1000000)⟩, ⟨areaIndex (1,2,5),true,(310821/1000000)⟩, ⟨areaIndex (1,4,5),true,(148019/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(4197/12500)⟩, ⟨areaIndex (2,4,5),true,(426009/1000000)⟩, ⟨areaIndex (2,3,9),true,(144169/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(57479/200000)⟩, ⟨areaIndex (2,3,4),true,(326449/1000000)⟩, ⟨areaIndex (0,8,9),true,(298283/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[367, 9, 399, 18, 24, 382],⟨areaIndex (3,5,8),true,(107783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[368, 10, 400, 19, 34, 9],⟨areaIndex (3,8,9),true,(60299/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 401, 399, 376, 30],⟨areaIndex (4,5,8),true,(137111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[369, 1, 14, 402, 29, 398],⟨areaIndex (0,4,8),true,(1976/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[370, 2, 15, 403, 371, 12],⟨areaIndex (2,3,8),false,(107719/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[371, 3, 16, 404, 20, 366],⟨areaIndex (2,8,9),false,(62839/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[372, 4, 17, 405, 372],⟨areaIndex (3,8,9),false,(197927/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[372, 47, 401, 19, 415, 37, 398],⟨areaIndex (1,2,7),true,(62433/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 376, 402, 31, 415, 43, 371],⟨areaIndex (1,4,7),false,(69187/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 377, 403, 32, 404, 29],⟨areaIndex (4,7,9),true,(192513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 388, 391, 13, 331],⟨areaIndex (4,5,7),false,(504869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 386, 392, 372, 4],⟨areaIndex (3,7,9),false,(347899/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(347899/1000000)⟩, ⟨areaIndex (4,5,7),false,(504869/1000000)⟩, ⟨areaIndex (4,7,9),true,(192513/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(69187/125000)⟩, ⟨areaIndex (1,2,7),true,(62433/500000)⟩, ⟨areaIndex (3,8,9),false,(197927/500000)⟩,
   ⟨areaIndex (2,8,9),false,(62839/125000)⟩, ⟨areaIndex (2,3,8),false,(107719/250000)⟩, ⟨areaIndex (0,4,8),true,(1976/15625)⟩,
   ⟨areaIndex (4,5,8),true,(137111/1000000)⟩, ⟨areaIndex (3,8,9),true,(60299/250000)⟩, ⟨areaIndex (3,5,8),true,(107783/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 380, 34, 387, 46, 411, 45],⟨areaIndex (0,3,7),true,(63979/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 382, 383, 10, 43, 17, 5],⟨areaIndex (1,2,8),true,(104401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 383, 384, 11, 19, 5],⟨areaIndex (1,4,8),false,(80579/250000)⟩⟩, .regular ⟨.polynomial 0,[38, 390],⟨areaIndex (0,2,3),true,(712133/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 384],⟨areaIndex (0,3,9),true,(140249/200000)⟩⟩, .regular ⟨.polynomial 49,[35, 13, 394],⟨areaIndex (0,2,4),true,(263077/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 406, 399],⟨areaIndex (1,2,3),true,(155433/500000)⟩⟩, .regular ⟨.polynomial 42,[5, 405, 396],⟨areaIndex (1,2,4),true,(197401/500000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 39, 389],⟨areaIndex (3,5,7),true,(151089/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 391, 390],⟨areaIndex (4,5,7),true,(323111/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[421, 30, 5, 31, 389],⟨areaIndex (3,8,9),true,(60333/250000)⟩⟩, .regular ⟨.polynomial 51,[5, 397, 420, 33, 26],⟨areaIndex (0,3,4),true,(58861/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(58861/500000)⟩, ⟨areaIndex (3,8,9),true,(60333/250000)⟩, ⟨areaIndex (4,5,7),true,(323111/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(151089/500000)⟩, ⟨areaIndex (1,2,4),true,(197401/500000)⟩, ⟨areaIndex (1,2,3),true,(155433/500000)⟩,
   ⟨areaIndex (0,2,4),true,(263077/500000)⟩, ⟨areaIndex (0,3,9),true,(140249/200000)⟩, ⟨areaIndex (0,2,3),true,(712133/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(80579/250000)⟩, ⟨areaIndex (1,2,8),true,(104401/500000)⟩, ⟨areaIndex (0,3,7),true,(63979/200000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 52,[430, 406, 48, 28, 388],⟨areaIndex (0,2,5),true,(49769/500000)⟩⟩, .regular ⟨.polynomial 45,[0, 399, 422, 407, 28],⟨areaIndex (0,3,5),true,(109567/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 394, 420, 45, 14],⟨areaIndex (0,7,8),true,(56309/500000)⟩⟩, .regular ⟨.polynomial 12,[408, 395, 402, 44, 385],⟨areaIndex (2,7,9),true,(15003/100000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 397, 403, 27, 386],⟨areaIndex (2,5,8),true,(196231/1000000)⟩⟩, .regular ⟨.polynomial 46,[399, 12, 397, 5, 19, 428, 42],⟨areaIndex (4,8,9),true,(96977/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 407, 399, 40, 29, 408, 33],⟨areaIndex (3,7,8),true,(101679/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 399, 40, 425, 430, 3, 19],⟨areaIndex (0,2,8),true,(153649/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 400, 41, 426, 431, 4, 33],⟨areaIndex (3,7,9),true,(104761/500000)⟩⟩, .regular ⟨.polynomial 47,[43, 401, 411, 10, 414, 3, 27],⟨areaIndex (3,4,7),true,(70459/500000)⟩⟩,
   .regular ⟨.polynomial 23,[401, 17, 395],⟨areaIndex (0,2,9),false,(651213/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 35, 41],⟨areaIndex (0,2,9),true,(2679/12500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(2679/12500)⟩, ⟨areaIndex (0,2,9),false,(651213/1000000)⟩, ⟨areaIndex (3,4,7),true,(70459/500000)⟩,
   ⟨areaIndex (3,7,9),true,(104761/500000)⟩, ⟨areaIndex (0,2,8),true,(153649/500000)⟩, ⟨areaIndex (3,7,8),true,(101679/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(96977/500000)⟩, ⟨areaIndex (2,5,8),true,(196231/1000000)⟩, ⟨areaIndex (2,7,9),true,(15003/100000)⟩,
   ⟨areaIndex (0,7,8),true,(56309/500000)⟩, ⟨areaIndex (0,3,5),true,(109567/1000000)⟩, ⟨areaIndex (0,2,5),true,(49769/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 24,[402, 430, 3],⟨areaIndex (0,3,7),false,(96923/200000)⟩⟩, .regular ⟨.polynomial 26,[33, 10, 407],⟨areaIndex (0,4,7),true,(166041/500000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 432, 406],⟨areaIndex (0,8,9),true,(149309/500000)⟩⟩, .regular ⟨.polynomial 30,[420, 417, 5],⟨areaIndex (2,3,4),true,(163459/500000)⟩⟩,
   .regular ⟨.polynomial 31,[421, 415, 9],⟨areaIndex (2,3,8),true,(287679/1000000)⟩⟩, .regular ⟨.polynomial 55,[36, 47, 18],⟨areaIndex (2,3,9),true,(18277/125000)⟩⟩,
   .regular ⟨.polynomial 32,[419, 13, 39],⟨areaIndex (2,4,5),true,(213171/500000)⟩⟩, .regular ⟨.polynomial 33,[418, 15, 411],⟨areaIndex (2,8,9),true,(33603/100000)⟩⟩,
   .support 48 ⟨areaIndex (4,5,7), areaIndex (1,4,7), areaIndex (1,4,5), (1023/1000)⟩ [22, 35] ⟨areaIndex (1,4,5),true,(148291/1000000)⟩, .regular ⟨.polynomial 36,[26],⟨areaIndex (1,2,5),true,(155433/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(336541/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(286829/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(286829/500000)⟩, ⟨areaIndex (2,4,5),false,(336541/500000)⟩, ⟨areaIndex (1,2,5),true,(155433/500000)⟩,
   ⟨areaIndex (1,4,5),true,(148291/1000000)⟩, ⟨areaIndex (2,8,9),true,(33603/100000)⟩, ⟨areaIndex (2,4,5),true,(213171/500000)⟩,
   ⟨areaIndex (2,3,9),true,(18277/125000)⟩, ⟨areaIndex (2,3,8),true,(287679/1000000)⟩, ⟨areaIndex (2,3,4),true,(163459/500000)⟩,
   ⟨areaIndex (0,8,9),true,(149309/500000)⟩, ⟨areaIndex (0,4,7),true,(166041/500000)⟩, ⟨areaIndex (0,3,7),false,(96923/200000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[415, 7, 447, 16, 415],⟨areaIndex (0,2,8),false,(509967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[416, 8, 448, 17, 13, 415],⟨areaIndex (0,8,9),false,(428321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[417, 9, 449, 18, 24, 432],⟨areaIndex (3,5,8),true,(6741/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[418, 10, 450, 19, 34, 9],⟨areaIndex (3,8,9),true,(24177/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[15, 21, 25, 451, 449, 426, 30],⟨areaIndex (4,5,8),true,(137159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[419, 1, 14, 452, 29, 448],⟨areaIndex (0,4,8),true,(1979/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[420, 2, 15, 453, 421, 12],⟨areaIndex (2,3,8),false,(86051/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[421, 3, 16, 454, 20, 416],⟨areaIndex (2,8,9),false,(502419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[422, 4, 17, 455, 422],⟨areaIndex (3,8,9),false,(395519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[422, 47, 451, 19, 465, 37, 448],⟨areaIndex (1,2,7),true,(12489/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 426, 452, 31, 465, 43, 421],⟨areaIndex (1,4,7),false,(69123/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 427, 453, 32, 454, 29],⟨areaIndex (4,7,9),true,(96399/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(96399/500000)⟩, ⟨areaIndex (1,4,7),false,(69123/125000)⟩, ⟨areaIndex (1,2,7),true,(12489/100000)⟩,
   ⟨areaIndex (3,8,9),false,(395519/1000000)⟩, ⟨areaIndex (2,8,9),false,(502419/1000000)⟩, ⟨areaIndex (2,3,8),false,(86051/200000)⟩,
   ⟨areaIndex (0,4,8),true,(1979/15625)⟩, ⟨areaIndex (4,5,8),true,(137159/1000000)⟩, ⟨areaIndex (3,8,9),true,(24177/100000)⟩,
   ⟨areaIndex (3,5,8),true,(6741/62500)⟩, ⟨areaIndex (0,8,9),false,(428321/1000000)⟩, ⟨areaIndex (0,2,8),false,(509967/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[12, 26, 438, 441, 13, 381],⟨areaIndex (4,5,7),false,(252227/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[6, 30, 436, 442, 422, 4],⟨areaIndex (3,7,9),false,(173831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[6, 430, 34, 437, 46, 461, 45],⟨areaIndex (0,3,7),true,(320193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 432, 433, 10, 43, 17, 5],⟨areaIndex (1,2,8),true,(26117/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,4, false⟩,[3, 433, 434, 11, 19, 5],⟨areaIndex (1,4,8),false,(40219/125000)⟩⟩, .regular ⟨.polynomial 0,[38, 440],⟨areaIndex (0,2,3),true,(178117/250000)⟩⟩,
   .regular ⟨.polynomial 1,[35, 434],⟨areaIndex (0,3,9),true,(701529/1000000)⟩⟩, .regular ⟨.polynomial 49,[35, 13, 444],⟨areaIndex (0,2,4),true,(263477/500000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 456, 449],⟨areaIndex (1,2,3),true,(31089/100000)⟩⟩, .regular ⟨.polynomial 42,[5, 455, 446],⟨areaIndex (1,2,4),true,(49367/125000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 39, 439],⟨areaIndex (3,5,7),true,(60507/200000)⟩⟩, .regular ⟨.polynomial 44,[18, 441, 440],⟨areaIndex (4,5,7),true,(323159/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(323159/1000000)⟩, ⟨areaIndex (3,5,7),true,(60507/200000)⟩, ⟨areaIndex (1,2,4),true,(49367/125000)⟩,
   ⟨areaIndex (1,2,3),true,(31089/100000)⟩, ⟨areaIndex (0,2,4),true,(263477/500000)⟩, ⟨areaIndex (0,3,9),true,(701529/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(178117/250000)⟩, ⟨areaIndex (1,4,8),false,(40219/125000)⟩, ⟨areaIndex (1,2,8),true,(26117/125000)⟩,
   ⟨areaIndex (0,3,7),true,(320193/1000000)⟩, ⟨areaIndex (3,7,9),false,(173831/500000)⟩, ⟨areaIndex (4,5,7),false,(252227/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 9,[471, 30, 5, 31, 439],⟨areaIndex (3,8,9),true,(241861/1000000)⟩⟩, .regular ⟨.polynomial 51,[5, 447, 470, 33, 26],⟨areaIndex (0,3,4),true,(117979/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[480, 456, 48, 28, 438],⟨areaIndex (0,2,5),true,(99581/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 449, 472, 457, 28],⟨areaIndex (0,3,5),true,(109649/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 444, 470, 45, 14],⟨areaIndex (0,7,8),true,(112851/1000000)⟩⟩, .regular ⟨.polynomial 12,[458, 445, 452, 44, 435],⟨areaIndex (2,7,9),true,(150221/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[37, 447, 453, 27, 436],⟨areaIndex (2,5,8),true,(24551/125000)⟩⟩, .regular ⟨.polynomial 46,[449, 12, 447, 5, 19, 478, 42],⟨areaIndex (4,8,9),true,(97133/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 457, 449, 40, 29, 458, 33],⟨areaIndex (3,7,8),true,(50937/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 449, 40, 475, 480, 3, 19],⟨areaIndex (0,2,8),true,(76931/250000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 450, 41, 476, 481, 4, 33],⟨areaIndex (3,7,9),true,(104893/500000)⟩⟩, .regular ⟨.polynomial 47,[43, 451, 461, 10, 464, 3, 27],⟨areaIndex (3,4,7),true,(141243/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(141243/1000000)⟩, ⟨areaIndex (3,7,9),true,(104893/500000)⟩, ⟨areaIndex (0,2,8),true,(76931/250000)⟩,
   ⟨areaIndex (3,7,8),true,(50937/500000)⟩, ⟨areaIndex (4,8,9),true,(97133/500000)⟩, ⟨areaIndex (2,5,8),true,(24551/125000)⟩,
   ⟨areaIndex (2,7,9),true,(150221/1000000)⟩, ⟨areaIndex (0,7,8),true,(112851/1000000)⟩, ⟨areaIndex (0,3,5),true,(109649/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(99581/1000000)⟩, ⟨areaIndex (0,3,4),true,(117979/1000000)⟩, ⟨areaIndex (3,8,9),true,(241861/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[451, 17, 445],⟨areaIndex (0,2,9),false,(650929/1000000)⟩⟩, .regular ⟨.polynomial 54,[3, 35, 41],⟨areaIndex (0,2,9),true,(215433/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[452, 480, 3],⟨areaIndex (0,3,7),false,(484351/1000000)⟩⟩, .regular ⟨.polynomial 26,[33, 10, 457],⟨areaIndex (0,4,7),true,(332507/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[11, 482, 456],⟨areaIndex (0,8,9),true,(298851/1000000)⟩⟩, .regular ⟨.polynomial 30,[470, 467, 5],⟨areaIndex (2,3,4),true,(327243/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[471, 465, 9],⟨areaIndex (2,3,8),true,(143937/500000)⟩⟩, .regular ⟨.polynomial 55,[36, 47, 18],⟨areaIndex (2,3,9),true,(36909/250000)⟩⟩,
   .regular ⟨.polynomial 32,[469, 13, 39],⟨areaIndex (2,4,5),true,(426567/1000000)⟩⟩, .regular ⟨.polynomial 33,[468, 15, 461],⟨areaIndex (2,8,9),true,(336221/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[25],⟨areaIndex (1,2,5),true,(31089/100000)⟩⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(672757/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(672757/1000000)⟩, ⟨areaIndex (1,2,5),true,(31089/100000)⟩, ⟨areaIndex (2,8,9),true,(336221/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(426567/1000000)⟩, ⟨areaIndex (2,3,9),true,(36909/250000)⟩, ⟨areaIndex (2,3,8),true,(143937/500000)⟩,
   ⟨areaIndex (2,3,4),true,(327243/1000000)⟩, ⟨areaIndex (0,8,9),true,(298851/1000000)⟩, ⟨areaIndex (0,4,7),true,(332507/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(484351/1000000)⟩, ⟨areaIndex (0,2,9),true,(215433/1000000)⟩, ⟨areaIndex (0,2,9),false,(650929/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 38,[3],⟨areaIndex (2,3,4),false,(573433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[464, 6, 496, 15, 464],⟨areaIndex (0,2,8),false,(127443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[465, 7, 497, 16, 12, 464],⟨areaIndex (0,8,9),false,(428033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[466, 8, 498, 17, 23, 481],⟨areaIndex (3,5,8),true,(107907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[467, 9, 499, 18, 33, 8],⟨areaIndex (3,8,9),true,(242163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[14, 20, 24, 500, 498, 475, 29],⟨areaIndex (4,5,8),true,(17149/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,4, true⟩,[468, 1, 13, 501, 28, 497],⟨areaIndex (0,4,8),true,(31697/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[469, 2, 14, 502, 470, 11],⟨areaIndex (2,3,8),false,(6716/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[470, 3, 15, 503, 19, 465],⟨areaIndex (2,8,9),false,(502221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[471, 4, 16, 504, 471],⟨areaIndex (3,8,9),false,(197643/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[471, 46, 500, 18, 514, 36, 497],⟨areaIndex (1,2,7),true,(15613/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,4, false⟩,[8, 475, 501, 30, 514, 42, 470],⟨areaIndex (1,4,7),false,(69079/125000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(69079/125000)⟩, ⟨areaIndex (1,2,7),true,(15613/125000)⟩, ⟨areaIndex (3,8,9),false,(197643/500000)⟩,
   ⟨areaIndex (2,8,9),false,(502221/1000000)⟩, ⟨areaIndex (2,3,8),false,(6716/15625)⟩, ⟨areaIndex (0,4,8),true,(31697/250000)⟩,
   ⟨areaIndex (4,5,8),true,(17149/125000)⟩, ⟨areaIndex (3,8,9),true,(242163/1000000)⟩, ⟨areaIndex (3,5,8),true,(107907/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(428033/1000000)⟩, ⟨areaIndex (0,2,8),false,(127443/250000)⟩, ⟨areaIndex (2,3,4),false,(573433/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[9, 476, 502, 31, 503, 28],⟨areaIndex (4,7,9),true,(48249/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[12, 25, 487, 490, 12],⟨areaIndex (3,4,7),false,(387433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[13, 26, 488, 491, 14, 431],⟨areaIndex (4,5,7),false,(63021/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[7, 30, 486, 492, 472, 5],⟨areaIndex (3,7,9),false,(347497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[7, 480, 34, 487, 46, 511, 45],⟨areaIndex (0,3,7),true,(320397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 482, 483, 11, 43, 18, 6],⟨areaIndex (1,2,8),true,(104511/500000)⟩⟩,
   .regular ⟨.polynomial 0,[37, 489],⟨areaIndex (0,2,3),true,(712701/1000000)⟩⟩, .regular ⟨.polynomial 1,[34, 483],⟨areaIndex (0,3,9),true,(175431/250000)⟩⟩,
   .regular ⟨.polynomial 49,[34, 13, 493],⟨areaIndex (0,2,4),true,(65939/125000)⟩⟩, .regular ⟨.polynomial 41,[10, 505, 498],⟨areaIndex (1,2,3),true,(38863/125000)⟩⟩,
   .regular ⟨.polynomial 42,[4, 504, 495],⟨areaIndex (1,2,4),true,(197511/500000)⟩⟩, .regular ⟨.polynomial 50,[19, 38, 488],⟨areaIndex (3,5,7),true,(302781/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(302781/1000000)⟩, ⟨areaIndex (1,2,4),true,(197511/500000)⟩, ⟨areaIndex (1,2,3),true,(38863/125000)⟩,
   ⟨areaIndex (0,2,4),true,(65939/125000)⟩, ⟨areaIndex (0,3,9),true,(175431/250000)⟩, ⟨areaIndex (0,2,3),true,(712701/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(104511/500000)⟩, ⟨areaIndex (0,3,7),true,(320397/1000000)⟩, ⟨areaIndex (3,7,9),false,(347497/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(63021/125000)⟩, ⟨areaIndex (3,4,7),false,(387433/1000000)⟩, ⟨areaIndex (4,7,9),true,(48249/250000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 44,[18, 490, 489],⟨areaIndex (4,5,7),true,(40399/125000)⟩⟩, .regular ⟨.polynomial 9,[520, 29, 5, 30, 488],⟨areaIndex (3,8,9),true,(121113/500000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 496, 519, 32, 26],⟨areaIndex (0,3,4),true,(59079/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 491, 517, 42, 11],⟨areaIndex (0,7,8),true,(113011/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[505, 493, 499, 4, 482],⟨areaIndex (2,5,7),true,(19653/100000)⟩⟩, .regular ⟨.polynomial 12,[506, 493, 500, 42, 483],⟨areaIndex (2,7,9),true,(9397/62500)⟩⟩,
   .regular ⟨.polynomial 13,[35, 495, 501, 26, 484],⟨areaIndex (2,5,8),true,(19653/100000)⟩⟩, .regular ⟨.polynomial 46,[497, 11, 495, 4, 18, 526, 40],⟨areaIndex (4,8,9),true,(97241/500000)⟩⟩,
   .regular ⟨.polynomial 53,[8, 505, 497, 38, 28, 506, 32],⟨areaIndex (3,7,8),true,(102009/1000000)⟩⟩, .regular ⟨.polynomial 57,[528, 3, 40, 510, 13, 504, 23],⟨areaIndex (0,2,7),true,(270781/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 498, 39, 524, 529, 4, 18],⟨areaIndex (0,2,8),true,(15401/50000)⟩⟩, .regular ⟨.polynomial 22,[16, 499, 40, 525, 530, 5, 33],⟨areaIndex (3,7,9),true,(13123/62500)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(13123/62500)⟩, ⟨areaIndex (0,2,8),true,(15401/50000)⟩, ⟨areaIndex (0,2,7),true,(270781/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(102009/1000000)⟩, ⟨areaIndex (4,8,9),true,(97241/500000)⟩, ⟨areaIndex (2,5,8),true,(19653/100000)⟩,
   ⟨areaIndex (2,7,9),true,(9397/62500)⟩, ⟨areaIndex (2,5,7),true,(19653/100000)⟩, ⟨areaIndex (0,7,8),true,(113011/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(59079/500000)⟩, ⟨areaIndex (3,8,9),true,(121113/500000)⟩, ⟨areaIndex (4,5,7),true,(40399/125000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 47,[42, 500, 510, 10, 513, 4, 27],⟨areaIndex (3,4,7),true,(70733/500000)⟩⟩, .regular ⟨.polynomial 24,[499, 527, 1],⟨areaIndex (0,3,7),false,(484169/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 10, 504],⟨areaIndex (0,4,7),true,(332799/1000000)⟩⟩, .regular ⟨.polynomial 27,[11, 529, 503],⟨areaIndex (0,8,9),true,(299011/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[524, 28, 26],⟨areaIndex (1,3,4),false,(169413/200000)⟩⟩, .regular ⟨.polynomial 30,[518, 515, 4],⟨areaIndex (2,3,4),true,(163733/500000)⟩⟩,
   .regular ⟨.polynomial 31,[519, 513, 9],⟨areaIndex (2,3,8),true,(288009/1000000)⟩⟩, .regular ⟨.polynomial 55,[35, 45, 17],⟨areaIndex (2,3,9),true,(148623/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[517, 13, 38],⟨areaIndex (2,4,5),true,(213361/500000)⟩⟩, .regular ⟨.polynomial 59,[519, 15, 32],⟨areaIndex (2,4,9),true,(109087/250000)⟩⟩,
   .regular ⟨.polynomial 33,[517, 16, 510],⟨areaIndex (2,8,9),true,(10511/31250)⟩⟩, .regular ⟨.polynomial 36,[25],⟨areaIndex (1,2,5),true,(38863/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(38863/125000)⟩, ⟨areaIndex (2,8,9),true,(10511/31250)⟩, ⟨areaIndex (2,4,9),true,(109087/250000)⟩,
   ⟨areaIndex (2,4,5),true,(213361/500000)⟩, ⟨areaIndex (2,3,9),true,(148623/1000000)⟩, ⟨areaIndex (2,3,8),true,(288009/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(163733/500000)⟩, ⟨areaIndex (1,3,4),false,(169413/200000)⟩, ⟨areaIndex (0,8,9),true,(299011/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(332799/1000000)⟩, ⟨areaIndex (0,3,7),false,(484169/1000000)⟩, ⟨areaIndex (3,4,7),true,(70733/500000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 38,[6],⟨areaIndex (2,4,5),false,(336267/500000)⟩⟩, .regular ⟨.polynomial 38,[4],⟨areaIndex (2,3,4),false,(286639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[513, 7, 545, 15, 30, 6],⟨areaIndex (3,8,9),true,(60609/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[13, 18, 23, 546, 544, 521, 26],⟨areaIndex (4,5,8),true,(27443/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[514, 1, 12, 547, 515, 8],⟨areaIndex (2,3,8),false,(214763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[515, 2, 13, 548, 515],⟨areaIndex (3,8,9),false,(197563/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[515, 41, 544, 15, 558, 31, 541],⟨areaIndex (1,2,7),true,(124913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[5, 18, 529, 532, 6, 472],⟨areaIndex (4,5,7),false,(125993/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,3, true⟩,[3, 23, 527, 533, 3],⟨areaIndex (2,3,7),false,(234517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[4, 24, 528, 534, 514, 3],⟨areaIndex (3,7,9),false,(347383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[2, 523, 524, 6, 35, 10, 3],⟨areaIndex (1,2,8),true,(104539/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(104539/500000)⟩, ⟨areaIndex (3,7,9),false,(347383/1000000)⟩, ⟨areaIndex (2,3,7),false,(234517/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(125993/250000)⟩, ⟨areaIndex (1,2,7),true,(124913/1000000)⟩, ⟨areaIndex (3,8,9),false,(197563/500000)⟩,
   ⟨areaIndex (2,3,8),false,(214763/500000)⟩, ⟨areaIndex (4,5,8),true,(27443/200000)⟩, ⟨areaIndex (3,8,9),true,(60609/250000)⟩,
   ⟨areaIndex (2,3,4),false,(286639/500000)⟩, ⟨areaIndex (2,4,5),false,(336267/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(712701/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(270781/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(175431/250000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(124913/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(104539/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,3,4),false,(169413/200000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (2,3,4),false,(286639/500000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),false,(234517/1000000)⟩, ⟨areaIndex (2,3,8),false,(214763/500000)⟩, ⟨areaIndex (2,3,9),true,(148623/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(109087/250000)⟩,
   ⟨areaIndex (2,5,7),true,(19653/100000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(9397/62500)⟩,
   ⟨areaIndex (2,8,9),true,(10511/31250)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(13123/62500)⟩, ⟨areaIndex (3,7,9),false,(347383/1000000)⟩, ⟨areaIndex (3,8,9),false,(197563/500000)⟩,
   ⟨areaIndex (4,5,7),true,(40399/125000)⟩, ⟨areaIndex (4,5,8),true,(27443/200000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hsub : exported.all (state42.contains) = true := by decide +kernel
  intro e he
  exact hb43 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpmmStage0
