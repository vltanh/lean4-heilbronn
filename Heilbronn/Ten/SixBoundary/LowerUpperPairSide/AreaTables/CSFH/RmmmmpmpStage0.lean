module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmmmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpmpStage0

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
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(771462452157/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(230905851813/500000000000)⟩, ⟨areaIndex (2,3,5),false,(480781457/500000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(175828636357/200000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(151046353/200000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(140197921/1250000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (140788110957/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (175828636357/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (151046353/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨0,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,0,1,3,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨7,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,3,4,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 1 2 4 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 9 1 3 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 3 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 3 8 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 4 0 7 8 9

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 7 0 3 8 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 4 7 1 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 4 8 0 1 2 3

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 7 8 0 3 4 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 8 1 2 3 5

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 7 9 0 2 3 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (0,2,3,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,8,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(2,8,9),(0,8,9)]), ((1023/1000),[(2,8,9)]), ((1023/1000),[(0,2,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,3) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,3,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (0,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,4,9) 7

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,4,5) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,0,4,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,2,3,7,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 3 2 7 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 0 3 4 7 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 5 1 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 9 0 1 2 4

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 7 9 0 1 3 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 8 9 2 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,2,3,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,2,8,9)

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .affine (1,2,3,7)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (2,3,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (2,3,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 18],⟨areaIndex (0,7,8),false,(72699/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 11],⟨areaIndex (3,7,8),false,(187287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 45, 25],⟨areaIndex (0,2,7),false,(259323/500000)⟩⟩, .regular ⟨.polynomial 3,[10, 45, 25],⟨areaIndex (0,2,8),false,(259323/500000)⟩⟩,
   .regular ⟨.polynomial 4,[9, 46, 40],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 43, 56, 51, 11],⟨areaIndex (0,1,9),true,(6433/62500)⟩⟩,
   .regular ⟨.polynomial 6,[55, 42, 52, 48, 11],⟨areaIndex (0,2,8),true,(10279/40000)⟩⟩, .regular ⟨.polynomial 7,[52, 43, 49, 45, 12],⟨areaIndex (0,4,8),true,(487/4000)⟩⟩,
   .regular ⟨.polynomial 8,[60, 33, 56, 43, 15],⟨areaIndex (1,2,4),true,(116531/1000000)⟩⟩, .regular ⟨.polynomial 9,[61, 33, 56, 44, 16],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 32, 3, 45, 17],⟨areaIndex (1,2,8),true,(109631/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 33, 53, 35, 18],⟨areaIndex (3,5,8),true,(101599/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(101599/1000000)⟩, ⟨areaIndex (1,2,8),true,(109631/1000000)⟩, ⟨areaIndex (1,2,5),true,(101599/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(116531/1000000)⟩, ⟨areaIndex (0,4,8),true,(487/4000)⟩, ⟨areaIndex (0,2,8),true,(10279/40000)⟩,
   ⟨areaIndex (0,1,9),true,(6433/62500)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,2,8),false,(259323/500000)⟩,
   ⟨areaIndex (0,2,7),false,(259323/500000)⟩, ⟨areaIndex (3,7,8),false,(187287/1000000)⟩, ⟨areaIndex (0,7,8),false,(72699/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[54, 33, 53, 34, 19],⟨areaIndex (3,8,9),true,(22711/100000)⟩⟩, .regular ⟨.polynomial 13,[48, 30, 45, 38, 15],⟨areaIndex (1,3,4),true,(101417/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 34, 53, 37, 11],⟨areaIndex (3,4,7),true,(12507/125000)⟩⟩, .regular ⟨.polynomial 15,[58, 25, 52, 29, 14],⟨areaIndex (3,7,9),true,(118969/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 26, 34, 0, 14],⟨areaIndex (2,7,9),true,(13157/125000)⟩⟩, .regular ⟨.polynomial 17,[59, 43, 53, 47, 12],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩,
   .regular ⟨.polynomial 18,[40, 29, 36, 6, 16],⟨areaIndex (2,5,8),true,(188991/1000000)⟩⟩, .regular ⟨.polynomial 19,[35, 30, 7, 31, 17],⟨areaIndex (4,5,8),true,(9663/100000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 30, 7, 32, 18],⟨areaIndex (4,8,9),true,(31791/200000)⟩⟩, .regular ⟨.polynomial 21,[12, 63, 50, 70, 10, 66, 30],⟨areaIndex (2,4,8),true,(5317/50000)⟩⟩,
   .regular ⟨.polynomial 22,[8, 58, 38, 16, 51, 63, 26],⟨areaIndex (1,3,8),true,(29701/200000)⟩⟩, .regular ⟨.polynomial 23,[65, 51, 59, 9, 64, 52, 18],⟨areaIndex (0,1,4),true,(354291/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(354291/1000000)⟩, ⟨areaIndex (1,3,8),true,(29701/200000)⟩, ⟨areaIndex (2,4,8),true,(5317/50000)⟩,
   ⟨areaIndex (4,8,9),true,(31791/200000)⟩, ⟨areaIndex (4,5,8),true,(9663/100000)⟩, ⟨areaIndex (2,5,8),true,(188991/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(31251/250000)⟩, ⟨areaIndex (2,7,9),true,(13157/125000)⟩, ⟨areaIndex (3,7,9),true,(118969/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(12507/125000)⟩, ⟨areaIndex (1,3,4),true,(101417/500000)⟩, ⟨areaIndex (3,8,9),true,(22711/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 43, 60, 49, 65, 2, 19],⟨areaIndex (0,2,4),true,(427781/1000000)⟩⟩, .regular ⟨.polynomial 25,[35, 0, 61, 45, 62, 3, 25],⟨areaIndex (0,7,8),true,(98021/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[68, 9, 62, 49, 67, 44, 21],⟨areaIndex (0,2,7),true,(241553/1000000)⟩⟩, .regular ⟨.polynomial 27,[62, 40, 59, 47, 17, 12, 29],⟨areaIndex (1,4,7),true,(150141/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[80, 44, 63, 20, 77, 57, 37],⟨areaIndex (2,4,8),true,(32493/250000)⟩⟩, .regular ⟨.polynomial 29,[74, 39, 44, 3, 70, 41, 33],⟨areaIndex (3,7,8),true,(4777/50000)⟩⟩,
   .regular ⟨.polynomial 30,[65, 41, 62, 48, 20, 0, 32],⟨areaIndex (1,7,8),true,(19139/200000)⟩⟩, .regular ⟨.polynomial 31,[80, 41, 53, 68, 73, 14, 27],⟨areaIndex (3,7,9),true,(38669/200000)⟩⟩,
   .regular ⟨.polynomial 32,[39, 73, 33],⟨areaIndex (0,2,9),false,(329229/500000)⟩⟩, .regular ⟨.polynomial 33,[75, 7, 3],⟨areaIndex (0,3,7),true,(286561/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[39, 71, 2],⟨areaIndex (0,3,7),false,(62599/125000)⟩⟩, .regular ⟨.polynomial 35,[77, 40, 22],⟨areaIndex (0,8,9),false,(467027/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(467027/1000000)⟩, ⟨areaIndex (0,3,7),false,(62599/125000)⟩, ⟨areaIndex (0,3,7),true,(286561/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(329229/500000)⟩, ⟨areaIndex (3,7,9),true,(38669/200000)⟩, ⟨areaIndex (1,7,8),true,(19139/200000)⟩,
   ⟨areaIndex (3,7,8),true,(4777/50000)⟩, ⟨areaIndex (2,4,8),true,(32493/250000)⟩, ⟨areaIndex (1,4,7),true,(150141/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(241553/1000000)⟩, ⟨areaIndex (0,7,8),true,(98021/1000000)⟩, ⟨areaIndex (0,2,4),true,(427781/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[10, 73, 46],⟨areaIndex (0,8,9),true,(284021/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 64, 47],⟨areaIndex (1,8,9),true,(56339/200000)⟩⟩,
   .regular ⟨.polynomial 38,[61, 58, 23],⟨areaIndex (2,3,4),true,(35757/125000)⟩⟩, .regular ⟨.polynomial 39,[57, 22, 49],⟨areaIndex (2,8,9),true,(36407/125000)⟩⟩,
   .regular ⟨.polynomial 40,[20, 52, 51],⟨areaIndex (4,5,7),true,(28263/100000)⟩⟩, .support 41 ⟨areaIndex (2,8,9), areaIndex (0,8,9), areaIndex (0,2,9), (1023/1000)⟩ [1, 5] ⟨areaIndex (0,2,9),true,(158289/1000000)⟩,
   .regular ⟨.polynomial 42,[77],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 43,[60],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[5],⟨areaIndex (2,4,5),false,(89243/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[53, 74, 37, 27, 94, 80, 6],⟨areaIndex (2,3,8),true,(331271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[54, 75, 38, 28, 19, 80, 66],⟨areaIndex (2,7,8),true,(27823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[55, 76, 39, 29, 13, 78, 32],⟨areaIndex (3,7,8),true,(118003/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(118003/1000000)⟩, ⟨areaIndex (2,7,8),true,(27823/250000)⟩, ⟨areaIndex (2,3,8),true,(331271/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(89243/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(158289/1000000)⟩, ⟨areaIndex (4,5,7),true,(28263/100000)⟩, ⟨areaIndex (2,8,9),true,(36407/125000)⟩,
   ⟨areaIndex (2,3,4),true,(35757/125000)⟩, ⟨areaIndex (1,8,9),true,(56339/200000)⟩, ⟨areaIndex (0,8,9),true,(284021/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[55, 2, 90, 41, 55],⟨areaIndex (0,2,8),false,(3731/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[56, 3, 91, 42, 7, 54],⟨areaIndex (0,8,9),false,(197823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[57, 4, 92, 43, 91, 71],⟨areaIndex (3,8,9),true,(837/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[16, 3, 25, 93, 91, 68, 10],⟨areaIndex (4,5,8),true,(25643/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[57, 20, 89, 18, 104, 87, 85],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,2, false⟩,[58, 2, 16, 95, 102, 11],⟨areaIndex (0,2,8),true,(67279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[59, 3, 17, 96, 106, 89, 87],⟨areaIndex (1,2,8),true,(160113/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[60, 4, 18, 97, 62, 76],⟨areaIndex (2,3,8),false,(453059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[61, 5, 19, 98, 23, 57],⟨areaIndex (2,8,9),false,(254853/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[62, 6, 20, 99, 62],⟨areaIndex (3,8,9),false,(102529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,8, false⟩,[8, 68, 95, 32, 8],⟨areaIndex (0,7,8),false,(104823/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[9, 69, 96, 33, 17, 19],⟨areaIndex (2,7,9),true,(105669/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(105669/1000000)⟩, ⟨areaIndex (0,7,8),false,(104823/500000)⟩, ⟨areaIndex (3,8,9),false,(102529/250000)⟩,
   ⟨areaIndex (2,8,9),false,(254853/500000)⟩, ⟨areaIndex (2,3,8),false,(453059/1000000)⟩, ⟨areaIndex (1,2,8),true,(160113/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(67279/250000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (4,5,8),true,(25643/200000)⟩,
   ⟨areaIndex (3,8,9),true,(837/3125)⟩, ⟨areaIndex (0,8,9),false,(197823/500000)⟩, ⟨areaIndex (0,2,8),false,(3731/8000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[10, 70, 97, 34, 101, 9],⟨areaIndex (3,7,9),true,(28261/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, true⟩,[11, 71, 98, 35, 99, 40],⟨areaIndex (4,7,9),true,(100247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[65, 1, 89, 93, 91, 78, 41],⟨areaIndex (4,7,8),true,(101713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,3,9, false⟩,[7, 15, 16, 86, 64, 5],⟨areaIndex (3,7,9),false,(168879/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[19, 12, 45, 35, 116, 40, 114],⟨areaIndex (0,1,8),true,(162167/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[65, 3, 5, 85, 10, 94, 27],⟨areaIndex (1,7,8),true,(133189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,3, true⟩,[9, 76, 6, 19, 115, 108, 107],⟨areaIndex (0,3,7),true,(166941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,8, true⟩,[10, 77, 7, 20, 13, 30],⟨areaIndex (0,7,8),true,(111117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[11, 78, 8, 21, 29, 84, 83],⟨areaIndex (3,4,7),true,(4007/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,8, false⟩,[12, 79, 9, 22, 23, 18],⟨areaIndex (3,7,8),true,(29731/250000)⟩⟩,
   .regular ⟨.polynomial 0,[2, 23],⟨areaIndex (0,2,3),true,(729259/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 81],⟨areaIndex (0,3,9),true,(359387/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(359387/500000)⟩, ⟨areaIndex (0,2,3),true,(729259/1000000)⟩, ⟨areaIndex (3,7,8),true,(29731/250000)⟩,
   ⟨areaIndex (3,4,7),true,(4007/31250)⟩, ⟨areaIndex (0,7,8),true,(111117/1000000)⟩, ⟨areaIndex (0,3,7),true,(166941/500000)⟩,
   ⟨areaIndex (1,7,8),true,(133189/1000000)⟩, ⟨areaIndex (0,1,8),true,(162167/1000000)⟩, ⟨areaIndex (3,7,9),false,(168879/500000)⟩,
   ⟨areaIndex (4,7,8),true,(101713/1000000)⟩, ⟨areaIndex (4,7,9),true,(100247/500000)⟩, ⟨areaIndex (3,7,9),true,(28261/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[9, 82],⟨areaIndex (0,4,9),true,(701563/1000000)⟩⟩, .regular ⟨.polynomial 46,[26, 84],⟨areaIndex (2,3,5),true,(355571/500000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 116, 51],⟨areaIndex (0,1,3),true,(50459/125000)⟩⟩, .regular ⟨.polynomial 48,[80, 112, 14],⟨areaIndex (0,3,7),false,(468049/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 113, 86],⟨areaIndex (0,8,9),true,(297117/1000000)⟩⟩, .regular ⟨.polynomial 50,[24, 108, 100],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 51,[50, 105, 16],⟨areaIndex (1,4,9),true,(88727/200000)⟩⟩, .regular ⟨.polynomial 52,[102, 99, 10],⟨areaIndex (2,3,4),true,(19639/62500)⟩⟩,
   .regular ⟨.polynomial 53,[51, 61, 28],⟨areaIndex (2,4,5),true,(223589/500000)⟩⟩, .regular ⟨.polynomial 7,[126, 4, 123, 8, 86],⟨areaIndex (0,4,8),true,(5009/40000)⟩⟩,
   .regular ⟨.polynomial 54,[4, 1, 39, 2, 38],⟨areaIndex (1,2,4),true,(245047/1000000)⟩⟩, .regular ⟨.polynomial 11,[127, 37, 125, 9, 90],⟨areaIndex (3,5,8),true,(108847/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(108847/1000000)⟩, ⟨areaIndex (1,2,4),true,(245047/1000000)⟩, ⟨areaIndex (0,4,8),true,(5009/40000)⟩,
   ⟨areaIndex (2,4,5),true,(223589/500000)⟩, ⟨areaIndex (2,3,4),true,(19639/62500)⟩, ⟨areaIndex (1,4,9),true,(88727/200000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(297117/1000000)⟩, ⟨areaIndex (0,3,7),false,(468049/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(50459/125000)⟩, ⟨areaIndex (2,3,5),true,(355571/500000)⟩, ⟨areaIndex (0,4,9),true,(701563/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 12,[126, 105, 12, 38, 91],⟨areaIndex (3,8,9),true,(55411/200000)⟩⟩, .regular ⟨.polynomial 13,[7, 102, 117, 5, 41],⟨areaIndex (1,3,4),true,(120413/500000)⟩⟩,
   .regular ⟨.polynomial 15,[19, 96, 123, 16, 22],⟨areaIndex (0,7,8),true,(124677/1000000)⟩⟩, .regular ⟨.polynomial 55,[118, 40, 21, 110, 85],⟨areaIndex (1,2,7),true,(607/5000)⟩⟩,
   .regular ⟨.polynomial 16,[111, 98, 41, 27, 86],⟨areaIndex (2,7,9),true,(180529/1000000)⟩⟩, .regular ⟨.polynomial 56,[7, 99, 12, 26, 30],⟨areaIndex (4,8,9),true,(199701/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 101, 43, 6, 88],⟨areaIndex (2,5,8),true,(229177/1000000)⟩⟩, .regular ⟨.polynomial 57,[45, 101, 44, 6, 34],⟨areaIndex (3,7,8),true,(15117/125000)⟩⟩,
   .regular ⟨.polynomial 58,[19, 102, 129, 2, 42],⟨areaIndex (4,7,9),true,(211849/1000000)⟩⟩, .regular ⟨.polynomial 59,[46, 21, 103, 22, 4, 135, 17],⟨areaIndex (2,8,9),true,(351681/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[31, 22, 104, 139, 1, 136, 18],⟨areaIndex (4,8,9),true,(110289/500000)⟩⟩, .regular ⟨.polynomial 23,[137, 16, 18, 9, 23, 124, 37],⟨areaIndex (0,1,4),true,(87613/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(87613/200000)⟩, ⟨areaIndex (4,8,9),true,(110289/500000)⟩, ⟨areaIndex (2,8,9),true,(351681/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(211849/1000000)⟩, ⟨areaIndex (3,7,8),true,(15117/125000)⟩, ⟨areaIndex (2,5,8),true,(229177/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(199701/1000000)⟩, ⟨areaIndex (2,7,9),true,(180529/1000000)⟩, ⟨areaIndex (1,2,7),true,(607/5000)⟩,
   ⟨areaIndex (0,7,8),true,(124677/1000000)⟩, ⟨areaIndex (1,3,4),true,(120413/500000)⟩, ⟨areaIndex (3,8,9),true,(55411/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 61,[10, 5, 112, 53, 125, 22, 51],⟨areaIndex (1,3,8),true,(206283/1000000)⟩⟩, .regular ⟨.polynomial 26,[139, 8, 20, 120, 25, 50, 39],⟨areaIndex (0,2,7),true,(60673/200000)⟩⟩,
   .regular ⟨.polynomial 62,[150, 5, 15, 135, 2, 9, 104],⟨areaIndex (1,7,9),true,(138287/1000000)⟩⟩, .regular ⟨.polynomial 63,[24, 109, 2, 136, 141, 0, 35],⟨areaIndex (0,1,8),true,(25753/125000)⟩⟩,
   .regular ⟨.polynomial 31,[29, 110, 54, 137, 142, 11, 36],⟨areaIndex (0,2,8),true,(341719/1000000)⟩⟩, .regular ⟨.polynomial 31,[30, 111, 55, 138, 143, 12, 52],⟨areaIndex (3,7,9),true,(6187/25000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 112, 122, 17, 125, 7, 45],⟨areaIndex (3,4,7),true,(148129/1000000)⟩⟩, .regular ⟨.polynomial 65,[2, 145, 57],⟨areaIndex (0,2,3),true,(76599/100000)⟩⟩,
   .regular ⟨.polynomial 32,[111, 32, 105],⟨areaIndex (0,2,9),false,(158421/250000)⟩⟩, .regular ⟨.polynomial 66,[4, 55, 11],⟨areaIndex (0,2,9),true,(148877/500000)⟩⟩,
   .regular ⟨.polynomial 36,[19, 143, 116],⟨areaIndex (0,8,9),true,(310677/1000000)⟩⟩, .regular ⟨.polynomial 67,[19, 138, 130],⟨areaIndex (1,2,3),true,(1537/5000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(1537/5000)⟩, ⟨areaIndex (0,8,9),true,(310677/1000000)⟩, ⟨areaIndex (0,2,9),true,(148877/500000)⟩,
   ⟨areaIndex (0,2,9),false,(158421/250000)⟩, ⟨areaIndex (0,2,3),true,(76599/100000)⟩, ⟨areaIndex (3,4,7),true,(148129/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(6187/25000)⟩, ⟨areaIndex (0,2,8),true,(341719/1000000)⟩, ⟨areaIndex (0,1,8),true,(25753/125000)⟩,
   ⟨areaIndex (1,7,9),true,(138287/1000000)⟩, ⟨areaIndex (0,2,7),true,(60673/200000)⟩, ⟨areaIndex (1,3,8),true,(206283/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 38,[131, 128, 5],⟨areaIndex (2,3,4),true,(334129/1000000)⟩⟩, .regular ⟨.polynomial 68,[53, 62, 17],⟨areaIndex (2,3,7),false,(220831/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 21, 8],⟨areaIndex (2,3,9),true,(103589/500000)⟩⟩, .regular ⟨.polynomial 39,[64, 22, 121],⟨areaIndex (2,8,9),true,(384821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[120, 141, 30, 12, 8, 4, 3],⟨areaIndex (2,3,8),true,(185581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[121, 142, 31, 13, 15, 25, 133],⟨areaIndex (2,7,8),true,(123613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,9, true⟩,[121, 1, 156, 13, 8, 119],⟨areaIndex (0,8,9),false,(86457/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[122, 2, 157, 14, 43, 4],⟨areaIndex (3,8,9),true,(32117/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[121, 0, 9, 158, 11, 117],⟨areaIndex (2,8,9),false,(245489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[122, 1, 10, 159, 122],⟨areaIndex (3,8,9),false,(19173/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, false⟩,[3, 128, 155, 31, 12, 6],⟨areaIndex (2,7,9),true,(183557/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[4, 129, 156, 32, 161, 1],⟨areaIndex (3,7,8),false,(152211/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(152211/1000000)⟩, ⟨areaIndex (2,7,9),true,(183557/1000000)⟩, ⟨areaIndex (3,8,9),false,(19173/50000)⟩,
   ⟨areaIndex (2,8,9),false,(245489/500000)⟩, ⟨areaIndex (3,8,9),true,(32117/100000)⟩, ⟨areaIndex (0,8,9),false,(86457/250000)⟩,
   ⟨areaIndex (2,7,8),true,(123613/1000000)⟩, ⟨areaIndex (2,3,8),true,(185581/500000)⟩, ⟨areaIndex (2,8,9),true,(384821/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(103589/500000)⟩, ⟨areaIndex (2,3,7),false,(220831/1000000)⟩, ⟨areaIndex (2,3,4),true,(334129/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,3,9, true⟩,[5, 130, 157, 33, 48, 4],⟨areaIndex (3,7,9),true,(279661/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(279661/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def zeroTest : BaryTest := ⟨(2,9,8), 7,3,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (2,8,9),false,(245489/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(183557/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(123613/1000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (3,7,8),false,(152211/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(279661/1000000)⟩]

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hsub : zeroInputs.all (state10.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-728682089/245489000000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpmpStage0
