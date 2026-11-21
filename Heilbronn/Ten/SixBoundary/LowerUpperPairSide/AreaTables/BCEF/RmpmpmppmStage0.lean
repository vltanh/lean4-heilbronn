module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((226167/500000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((117341/500000),(907/1000)), ((370533/1000000),(907/1000)), ((125449/200000),(1)), ((119863/1000000),(737189/1000000))]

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
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(440560824563/500000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(478966469/500000000)⟩,
   ⟨areaIndex (1,5,9),false,(194444438271/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(84946721533/250000000000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (440560824563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478966469/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194444438271/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (84946721533/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 3 0 2 4 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 2 4 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 3 5 1 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 7 9 0 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,2,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,3,4,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def terms18 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation22 : Relation := .fan (0,1,9) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (0,2,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,2,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (2,3,4) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,7) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 4 0 3 5 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 3 5 0 2 4 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 4 8 1 2 3 5

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,3,5,8)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (3,4,7) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 2 5 1 3 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 45, 54, 47, 12],⟨areaIndex (0,5,9),true,(104903/1000000)⟩⟩, .regular ⟨.polynomial 1,[58, 33, 55, 36, 4],⟨areaIndex (0,1,3),true,(20061/100000)⟩⟩,
   .regular ⟨.polynomial 2,[37, 32, 36, 33, 6],⟨areaIndex (1,5,7),true,(1827/15625)⟩⟩, .regular ⟨.polynomial 3,[62, 31, 54, 44, 14],⟨areaIndex (1,2,5),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 27, 32, 29, 5],⟨areaIndex (2,3,7),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 5,[58, 22, 51, 33, 14],⟨areaIndex (2,3,8),true,(21847/200000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 34, 53, 2, 11],⟨areaIndex (0,2,5),true,(9381/100000)⟩⟩, .regular ⟨.polynomial 7,[59, 41, 32, 5, 57, 43, 15],⟨areaIndex (0,4,7),true,(50829/500000)⟩⟩,
   .regular ⟨.polynomial 8,[34, 42, 31, 44, 33, 43, 16],⟨areaIndex (4,5,7),true,(15599/100000)⟩⟩, .regular ⟨.polynomial 9,[32, 42, 30, 44, 31, 43, 17],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩,
   .regular ⟨.polynomial 10,[50, 27, 34, 45, 48, 29, 12],⟨areaIndex (1,4,8),true,(113011/1000000)⟩⟩, .regular ⟨.polynomial 11,[39, 53, 58, 31, 4, 27, 22],⟨areaIndex (5,7,9),true,(55697/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(55697/500000)⟩, ⟨areaIndex (1,4,8),true,(113011/1000000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (4,5,7),true,(15599/100000)⟩, ⟨areaIndex (0,4,7),true,(50829/500000)⟩, ⟨areaIndex (0,2,5),true,(9381/100000)⟩,
   ⟨areaIndex (2,3,8),true,(21847/200000)⟩, ⟨areaIndex (2,3,7),true,(25661/250000)⟩, ⟨areaIndex (1,2,5),true,(101599/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1827/15625)⟩, ⟨areaIndex (0,1,3),true,(20061/100000)⟩, ⟨areaIndex (0,5,9),true,(104903/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 4, 37],⟨areaIndex (0,2,4),true,(143829/500000)⟩⟩, .regular ⟨.polynomial 13,[52, 47, 8],⟨areaIndex (1,2,3),true,(72161/250000)⟩⟩,
   .regular ⟨.polynomial 14,[47, 3, 32],⟨areaIndex (1,3,4),true,(299011/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 39, 33],⟨areaIndex (2,3,4),true,(59047/200000)⟩⟩,
   .regular ⟨.polynomial 16,[41, 39, 7],⟨areaIndex (2,4,5),true,(34199/100000)⟩⟩, .regular ⟨.polynomial 17,[40, 38, 7],⟨areaIndex (2,5,8),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(72161/250000)⟩⟩, .regular ⟨.polynomial 19,[38],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 19,[48],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,4,5),false,(140953/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,3,4),false,(65801/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[33, 43, 65, 73, 69, 17, 38],⟨areaIndex (3,7,8),true,(3807/40000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(3807/40000)⟩, ⟨areaIndex (2,3,4),false,(65801/100000)⟩, ⟨areaIndex (2,4,5),false,(140953/200000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(72161/250000)⟩,
   ⟨areaIndex (2,5,8),true,(63413/200000)⟩, ⟨areaIndex (2,4,5),true,(34199/100000)⟩, ⟨areaIndex (2,3,4),true,(59047/200000)⟩,
   ⟨areaIndex (1,3,4),true,(299011/1000000)⟩, ⟨areaIndex (1,2,3),true,(72161/250000)⟩, ⟨areaIndex (0,2,4),true,(143829/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[33, 41, 67, 70, 80, 58, 21],⟨areaIndex (1,7,8),true,(11941/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[33, 20, 59, 64, 83, 12, 73],⟨areaIndex (0,4,7),true,(76651/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 21, 60, 65, 81, 75, 72],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[33, 48, 2, 66, 59, 54, 42],⟨areaIndex (3,7,9),true,(5879/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[32, 0, 58, 62, 85, 75, 27],⟨areaIndex (0,5,7),true,(23829/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 47, 53, 23, 37, 36],⟨areaIndex (1,2,8),false,(13093/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 47, 12, 24, 89, 28, 87],⟨areaIndex (0,1,8),true,(130617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 22, 54, 56, 15, 59],⟨areaIndex (2,3,7),true,(65269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 23, 55, 57, 9, 11],⟨areaIndex (3,4,7),false,(524729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 24, 56, 58, 13, 52],⟨areaIndex (3,5,7),false,(131071/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[34, 22, 54, 57, 93, 91, 88],⟨areaIndex (0,1,7),true,(112631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 48, 11, 53, 82, 79, 6],⟨areaIndex (0,5,8),true,(130599/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(130599/1000000)⟩, ⟨areaIndex (0,1,7),true,(112631/1000000)⟩, ⟨areaIndex (3,5,7),false,(131071/200000)⟩,
   ⟨areaIndex (3,4,7),false,(524729/1000000)⟩, ⟨areaIndex (2,3,7),true,(65269/500000)⟩, ⟨areaIndex (0,1,8),true,(130617/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(13093/20000)⟩, ⟨areaIndex (0,5,7),true,(23829/200000)⟩, ⟨areaIndex (3,7,9),true,(5879/50000)⟩,
   ⟨areaIndex (0,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(76651/500000)⟩, ⟨areaIndex (1,7,8),true,(11941/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 26, 12, 53, 64, 4],⟨areaIndex (2,3,8),true,(119311/1000000)⟩⟩, .regular ⟨.polynomial 21,[58, 13],⟨areaIndex (2,3,5),true,(27801/40000)⟩⟩,
   .regular ⟨.polynomial 22,[3, 80, 68],⟨areaIndex (0,1,9),true,(298631/1000000)⟩⟩, .regular ⟨.polynomial 23,[89, 13, 64],⟨areaIndex (0,2,4),true,(169651/500000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 13, 61],⟨areaIndex (0,2,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 25,[87, 5, 58],⟨areaIndex (0,3,5),true,(316599/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[81, 76, 10],⟨areaIndex (1,2,3),true,(158269/500000)⟩⟩, .regular ⟨.polynomial 27,[77, 73, 15],⟨areaIndex (1,3,9),true,(15179/50000)⟩⟩,
   .regular ⟨.polynomial 28,[7, 68, 62],⟨areaIndex (2,3,4),true,(305311/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 21, 35],⟨areaIndex (3,5,7),true,(7981/25000)⟩⟩,
   .regular ⟨.polynomial 1,[103, 2, 7, 81, 49],⟨areaIndex (0,1,3),true,(215199/1000000)⟩⟩, .regular ⟨.polynomial 4,[2, 70, 9, 72, 25],⟨areaIndex (2,3,7),true,(132003/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(132003/1000000)⟩, ⟨areaIndex (0,1,3),true,(215199/1000000)⟩, ⟨areaIndex (3,5,7),true,(7981/25000)⟩,
   ⟨areaIndex (2,3,4),true,(305311/1000000)⟩, ⟨areaIndex (1,3,9),true,(15179/50000)⟩, ⟨areaIndex (1,2,3),true,(158269/500000)⟩,
   ⟨areaIndex (0,3,5),true,(316599/1000000)⟩, ⟨areaIndex (0,2,8),true,(12157/40000)⟩, ⟨areaIndex (0,2,4),true,(169651/500000)⟩,
   ⟨areaIndex (0,1,9),true,(298631/1000000)⟩, ⟨areaIndex (2,3,5),true,(27801/40000)⟩, ⟨areaIndex (2,3,8),true,(119311/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[10, 24, 0, 65, 14],⟨areaIndex (2,3,8),true,(29917/250000)⟩⟩, .regular ⟨.polynomial 6,[106, 11, 7, 30, 54],⟨areaIndex (0,2,5),true,(15757/100000)⟩⟩,
   .regular ⟨.polynomial 31,[31, 4, 85, 73, 30],⟨areaIndex (1,5,7),true,(81869/500000)⟩⟩, .regular ⟨.polynomial 8,[34, 85, 74, 36, 76, 86, 59],⟨areaIndex (4,5,7),true,(167113/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[75, 85, 73, 87, 34, 86, 60],⟨areaIndex (5,7,8),true,(68083/500000)⟩⟩, .regular ⟨.polynomial 32,[11, 77, 70, 13, 99, 36, 30],⟨areaIndex (0,5,8),true,(141037/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 71, 78, 12, 13, 73, 34],⟨areaIndex (0,4,8),true,(6151/62500)⟩⟩, .regular ⟨.polynomial 34,[12, 69, 90, 79, 36, 73, 35],⟨areaIndex (1,4,8),true,(24839/200000)⟩⟩,
   .regular ⟨.polynomial 11,[18, 98, 14, 76, 6, 28, 67],⟨areaIndex (5,7,9),true,(63217/500000)⟩⟩, .regular ⟨.polynomial 35,[103, 2, 75],⟨areaIndex (0,3,4),true,(4444/15625)⟩⟩,
   .regular ⟨.polynomial 36,[104, 4, 75],⟨areaIndex (0,3,5),true,(327037/1000000)⟩⟩, .regular ⟨.polynomial 13,[98, 93, 11],⟨areaIndex (1,2,3),true,(318003/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(318003/1000000)⟩, ⟨areaIndex (0,3,5),true,(327037/1000000)⟩, ⟨areaIndex (0,3,4),true,(4444/15625)⟩,
   ⟨areaIndex (5,7,9),true,(63217/500000)⟩, ⟨areaIndex (1,4,8),true,(24839/200000)⟩, ⟨areaIndex (0,4,8),true,(6151/62500)⟩,
   ⟨areaIndex (0,5,8),true,(141037/1000000)⟩, ⟨areaIndex (5,7,8),true,(68083/500000)⟩, ⟨areaIndex (4,5,7),true,(167113/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(81869/500000)⟩, ⟨areaIndex (0,2,5),true,(15757/100000)⟩, ⟨areaIndex (2,3,8),true,(29917/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 14,[93, 4, 78],⟨areaIndex (1,3,4),true,(62039/200000)⟩⟩, .regular ⟨.polynomial 15,[12, 85, 79],⟨areaIndex (2,3,4),true,(76417/250000)⟩⟩,
   .regular ⟨.polynomial 16,[87, 85, 10],⟨areaIndex (2,4,5),true,(353113/1000000)⟩⟩, .regular ⟨.polynomial 17,[86, 84, 10],⟨areaIndex (2,5,8),true,(161083/500000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(318003/1000000)⟩⟩, .regular ⟨.polynomial 19,[27],⟨areaIndex (3,4,5),false,(12199/40000)⟩⟩,
   .regular ⟨.polynomial 20,[4],⟨areaIndex (2,4,5),false,(173583/250000)⟩⟩, .regular ⟨.polynomial 20,[4],⟨areaIndex (2,3,4),false,(646887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[78, 88, 110, 118, 114, 19, 83],⟨areaIndex (3,7,8),true,(96573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[78, 86, 15, 115, 34, 103, 18],⟨areaIndex (1,7,8),true,(25637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[78, 22, 104, 109, 128, 30, 12],⟨areaIndex (0,4,7),true,(160949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,5, true⟩,[79, 23, 105, 110, 128, 21, 12],⟨areaIndex (0,5,7),true,(26603/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(26603/200000)⟩, ⟨areaIndex (0,4,7),true,(160949/1000000)⟩, ⟨areaIndex (1,7,8),true,(25637/250000)⟩,
   ⟨areaIndex (3,7,8),true,(96573/1000000)⟩, ⟨areaIndex (2,3,4),false,(646887/1000000)⟩, ⟨areaIndex (2,4,5),false,(173583/250000)⟩,
   ⟨areaIndex (3,4,5),false,(12199/40000)⟩, ⟨areaIndex (1,2,5),true,(318003/1000000)⟩, ⟨areaIndex (2,5,8),true,(161083/500000)⟩,
   ⟨areaIndex (2,4,5),true,(353113/1000000)⟩, ⟨areaIndex (2,3,4),true,(76417/250000)⟩, ⟨areaIndex (1,3,4),true,(62039/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[80, 24, 106, 111, 41, 31, 118],⟨areaIndex (0,7,8),true,(6421/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[43, 94, 3, 112, 29, 100, 88],⟨areaIndex (3,7,9),true,(24583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[6, 92, 98, 25, 82, 81],⟨areaIndex (1,2,8),false,(326283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[55, 92, 11, 26, 134, 28, 132],⟨areaIndex (0,1,8),true,(27281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 24, 99, 101, 14, 38],⟨areaIndex (2,3,7),true,(67017/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 25, 100, 102, 9, 11],⟨areaIndex (3,4,7),false,(257223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 26, 101, 103, 58, 97],⟨areaIndex (3,5,7),false,(325787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[79, 22, 99, 102, 138, 136, 40],⟨areaIndex (0,1,7),true,(114703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[2, 93, 11, 98, 21, 124, 8],⟨areaIndex (0,5,8),true,(71271/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 28, 12, 98, 43, 4],⟨areaIndex (2,3,8),true,(122143/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[103, 13],⟨areaIndex (2,3,5),true,(696423/1000000)⟩⟩, .regular ⟨.polynomial 22,[3, 125, 113],⟨areaIndex (0,1,9),true,(300703/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(300703/1000000)⟩, ⟨areaIndex (2,3,5),true,(696423/1000000)⟩, ⟨areaIndex (2,3,8),true,(122143/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(71271/500000)⟩, ⟨areaIndex (0,1,7),true,(114703/1000000)⟩, ⟨areaIndex (3,5,7),false,(325787/500000)⟩,
   ⟨areaIndex (3,4,7),false,(257223/500000)⟩, ⟨areaIndex (2,3,7),true,(67017/500000)⟩, ⟨areaIndex (0,1,8),true,(27281/200000)⟩,
   ⟨areaIndex (1,2,8),false,(326283/500000)⟩, ⟨areaIndex (3,7,9),true,(24583/200000)⟩, ⟨areaIndex (0,7,8),true,(6421/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[134, 13, 109],⟨areaIndex (0,2,4),true,(346949/1000000)⟩⟩, .regular ⟨.polynomial 24,[135, 12, 106],⟨areaIndex (0,2,8),true,(15721/50000)⟩⟩,
   .regular ⟨.polynomial 25,[132, 5, 103],⟨areaIndex (0,3,5),true,(164271/500000)⟩⟩, .regular ⟨.polynomial 26,[126, 121, 10],⟨areaIndex (1,2,3),true,(160017/500000)⟩⟩,
   .regular ⟨.polynomial 27,[122, 118, 14],⟨areaIndex (1,3,9),true,(61783/200000)⟩⟩, .regular ⟨.polynomial 28,[7, 113, 107],⟨areaIndex (2,3,4),true,(308143/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[108, 21, 103],⟨areaIndex (3,4,7),true,(282573/1000000)⟩⟩, .regular ⟨.polynomial 29,[108, 22, 38],⟨areaIndex (3,5,7),true,(325739/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[149, 3, 8, 127, 95],⟨areaIndex (0,1,3),true,(217001/1000000)⟩⟩, .regular ⟨.polynomial 4,[3, 116, 10, 118, 26],⟨areaIndex (2,3,7),true,(134553/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[11, 25, 0, 111, 15],⟨areaIndex (2,3,8),true,(4897/40000)⟩⟩, .regular ⟨.polynomial 6,[152, 12, 8, 30, 100],⟨areaIndex (0,2,5),true,(42731/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(42731/250000)⟩, ⟨areaIndex (2,3,8),true,(4897/40000)⟩, ⟨areaIndex (2,3,7),true,(134553/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(217001/1000000)⟩, ⟨areaIndex (3,5,7),true,(325739/1000000)⟩, ⟨areaIndex (3,4,7),true,(282573/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(308143/1000000)⟩, ⟨areaIndex (1,3,9),true,(61783/200000)⟩, ⟨areaIndex (1,2,3),true,(160017/500000)⟩,
   ⟨areaIndex (0,3,5),true,(164271/500000)⟩, ⟨areaIndex (0,2,8),true,(15721/50000)⟩, ⟨areaIndex (0,2,4),true,(346949/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[31, 4, 131, 119, 76],⟨areaIndex (1,5,7),true,(3527/20000)⟩⟩, .regular ⟨.polynomial 8,[34, 131, 120, 36, 122, 132, 105],⟨areaIndex (4,5,7),true,(85051/500000)⟩⟩,
   .regular ⟨.polynomial 9,[121, 131, 119, 133, 34, 132, 106],⟨areaIndex (5,7,8),true,(2737/20000)⟩⟩, .regular ⟨.polynomial 32,[12, 123, 116, 14, 145, 36, 31],⟨areaIndex (0,5,8),true,(147877/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 123, 9, 35, 134, 37, 80],⟨areaIndex (1,4,7),true,(33417/200000)⟩⟩, .regular ⟨.polynomial 33,[16, 118, 125, 14, 15, 120, 81],⟨areaIndex (0,4,8),true,(101501/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 116, 137, 126, 37, 120, 82],⟨areaIndex (1,4,8),true,(31891/250000)⟩⟩, .regular ⟨.polynomial 11,[20, 145, 16, 123, 7, 29, 114],⟨areaIndex (5,7,9),true,(65307/500000)⟩⟩,
   .regular ⟨.polynomial 35,[150, 2, 122],⟨areaIndex (0,3,4),true,(287501/1000000)⟩⟩, .regular ⟨.polynomial 36,[151, 5, 122],⟨areaIndex (0,3,5),true,(333877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[145, 140, 12],⟨areaIndex (1,2,3),true,(320553/1000000)⟩⟩, .regular ⟨.polynomial 39,[146, 6, 132],⟨areaIndex (1,2,4),true,(70617/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(70617/200000)⟩, ⟨areaIndex (1,2,3),true,(320553/1000000)⟩, ⟨areaIndex (0,3,5),true,(333877/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(287501/1000000)⟩, ⟨areaIndex (5,7,9),true,(65307/500000)⟩, ⟨areaIndex (1,4,8),true,(31891/250000)⟩,
   ⟨areaIndex (0,4,8),true,(101501/1000000)⟩, ⟨areaIndex (1,4,7),true,(33417/200000)⟩, ⟨areaIndex (0,5,8),true,(147877/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(2737/20000)⟩, ⟨areaIndex (4,5,7),true,(85051/500000)⟩, ⟨areaIndex (1,5,7),true,(3527/20000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 14,[141, 5, 126],⟨areaIndex (1,3,4),true,(78391/250000)⟩⟩, .regular ⟨.polynomial 15,[14, 133, 127],⟨areaIndex (2,3,4),true,(12337/40000)⟩⟩,
   .regular ⟨.polynomial 16,[135, 133, 12],⟨areaIndex (2,4,5),true,(178051/500000)⟩⟩, .regular ⟨.polynomial 17,[134, 132, 12],⟨areaIndex (2,5,8),true,(6457/20000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(320553/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(27663/40000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(321949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[125, 135, 157, 165, 161, 20, 130],⟨areaIndex (3,7,8),true,(96943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[125, 133, 16, 162, 36, 150, 19],⟨areaIndex (1,7,8),true,(1041/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[125, 23, 151, 156, 175, 32, 12],⟨areaIndex (0,4,7),true,(162387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 24, 152, 157, 42, 32, 164],⟨areaIndex (0,7,8),true,(65543/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 140, 2, 158, 30, 146, 134],⟨areaIndex (3,7,9),true,(12377/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(12377/100000)⟩, ⟨areaIndex (0,7,8),true,(65543/500000)⟩, ⟨areaIndex (0,4,7),true,(162387/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(1041/10000)⟩, ⟨areaIndex (3,7,8),true,(96943/1000000)⟩, ⟨areaIndex (2,3,4),false,(321949/500000)⟩,
   ⟨areaIndex (2,4,5),false,(27663/40000)⟩, ⟨areaIndex (1,2,5),true,(320553/1000000)⟩, ⟨areaIndex (2,5,8),true,(6457/20000)⟩,
   ⟨areaIndex (2,4,5),true,(178051/500000)⟩, ⟨areaIndex (2,3,4),true,(12337/40000)⟩, ⟨areaIndex (1,3,4),true,(78391/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 138, 144, 25, 128, 127],⟨areaIndex (1,2,8),false,(651993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[101, 138, 9, 26, 180, 28, 178],⟨areaIndex (0,1,8),true,(68569/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 145, 147, 12, 39],⟨areaIndex (2,3,7),true,(135127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 146, 148, 103, 142],⟨areaIndex (3,5,7),false,(130111/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[124, 20, 144, 147, 183, 181, 40],⟨areaIndex (0,1,7),true,(57461/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 142, 42, 2],⟨areaIndex (2,3,8),true,(24619/200000)⟩⟩,
   .regular ⟨.polynomial 21,[147, 10],⟨areaIndex (2,3,5),true,(696793/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 169, 157],⟨areaIndex (0,1,9),true,(150461/500000)⟩⟩,
   .regular ⟨.polynomial 23,[178, 10, 153],⟨areaIndex (0,2,4),true,(348387/1000000)⟩⟩, .regular ⟨.polynomial 24,[179, 10, 150],⟨areaIndex (0,2,8),true,(158543/500000)⟩⟩,
   .regular ⟨.polynomial 40,[169, 13, 151],⟨areaIndex (1,2,8),true,(2901/10000)⟩⟩, .regular ⟨.polynomial 27,[165, 161, 11],⟨areaIndex (1,3,9),true,(30977/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(30977/100000)⟩, ⟨areaIndex (1,2,8),true,(2901/10000)⟩, ⟨areaIndex (0,2,8),true,(158543/500000)⟩,
   ⟨areaIndex (0,2,4),true,(348387/1000000)⟩, ⟨areaIndex (0,1,9),true,(150461/500000)⟩, ⟨areaIndex (2,3,5),true,(696793/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(24619/200000)⟩, ⟨areaIndex (0,1,7),true,(57461/500000)⟩, ⟨areaIndex (3,5,7),false,(130111/200000)⟩,
   ⟨areaIndex (2,3,7),true,(135127/1000000)⟩, ⟨areaIndex (0,1,8),true,(68569/500000)⟩, ⟨areaIndex (1,2,8),false,(651993/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 28,[6, 156, 150],⟨areaIndex (2,3,4),true,(61819/200000)⟩⟩, .regular ⟨.polynomial 37,[151, 17, 146],⟨areaIndex (3,4,7),true,(282943/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[151, 18, 35],⟨areaIndex (3,5,7),true,(326793/1000000)⟩⟩, .regular ⟨.polynomial 1,[192, 3, 7, 170, 138],⟨areaIndex (0,1,3),true,(217219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 159, 9, 161, 22],⟨areaIndex (2,3,7),true,(135267/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 21, 0, 154, 13],⟨areaIndex (2,3,8),true,(12317/100000)⟩⟩,
   .regular ⟨.polynomial 6,[195, 11, 32, 25, 143],⟨areaIndex (0,2,5),true,(43383/250000)⟩⟩, .regular ⟨.polynomial 31,[26, 4, 174, 162, 119],⟨areaIndex (1,5,7),true,(88819/500000)⟩⟩,
   .regular ⟨.polynomial 8,[29, 174, 163, 31, 165, 175, 148],⟨areaIndex (4,5,7),true,(85477/500000)⟩⟩, .regular ⟨.polynomial 9,[164, 174, 162, 176, 29, 175, 149],⟨areaIndex (5,7,8),true,(136941/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[36, 166, 159, 13, 188, 31, 27],⟨areaIndex (0,5,8),true,(74987/500000)⟩⟩, .regular ⟨.polynomial 38,[34, 166, 9, 30, 177, 32, 123],⟨areaIndex (1,4,7),true,(84331/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(84331/500000)⟩, ⟨areaIndex (0,5,8),true,(74987/500000)⟩, ⟨areaIndex (5,7,8),true,(136941/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(85477/500000)⟩, ⟨areaIndex (1,5,7),true,(88819/500000)⟩, ⟨areaIndex (0,2,5),true,(43383/250000)⟩,
   ⟨areaIndex (2,3,8),true,(12317/100000)⟩, ⟨areaIndex (2,3,7),true,(135267/1000000)⟩, ⟨areaIndex (0,1,3),true,(217219/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(326793/1000000)⟩, ⟨areaIndex (3,4,7),true,(282943/1000000)⟩, ⟨areaIndex (2,3,4),true,(61819/200000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[15, 161, 168, 38, 14, 163, 124],⟨areaIndex (0,4,8),true,(102469/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 162, 169, 180, 14, 164, 125],⟨areaIndex (1,4,8),true,(32023/250000)⟩⟩,
   .regular ⟨.polynomial 11,[19, 188, 40, 166, 7, 26, 157],⟨areaIndex (5,7,9),true,(16467/125000)⟩⟩, .regular ⟨.polynomial 35,[193, 2, 165],⟨areaIndex (0,3,4),true,(288469/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[194, 5, 165],⟨areaIndex (0,3,5),true,(167987/500000)⟩⟩, .regular ⟨.polynomial 13,[188, 183, 12],⟨areaIndex (1,2,3),true,(321267/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[189, 6, 175],⟨areaIndex (1,2,4),true,(177331/500000)⟩⟩, .regular ⟨.polynomial 14,[184, 5, 169],⟨areaIndex (1,3,4),true,(78523/250000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 176, 170],⟨areaIndex (2,3,4),true,(30917/100000)⟩⟩, .regular ⟨.polynomial 16,[178, 176, 12],⟨areaIndex (2,4,5),true,(178477/500000)⟩⟩,
   .regular ⟨.polynomial 17,[177, 175, 12],⟨areaIndex (2,5,8),true,(322941/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(321267/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(321267/1000000)⟩, ⟨areaIndex (2,5,8),true,(322941/1000000)⟩, ⟨areaIndex (2,4,5),true,(178477/500000)⟩,
   ⟨areaIndex (2,3,4),true,(30917/100000)⟩, ⟨areaIndex (1,3,4),true,(78523/250000)⟩, ⟨areaIndex (1,2,4),true,(177331/500000)⟩,
   ⟨areaIndex (1,2,3),true,(321267/1000000)⟩, ⟨areaIndex (0,3,5),true,(167987/500000)⟩, ⟨areaIndex (0,3,4),true,(288469/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(16467/125000)⟩, ⟨areaIndex (1,4,8),true,(32023/250000)⟩, ⟨areaIndex (0,4,8),true,(102469/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(69083/100000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(321523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[168, 178, 200, 208, 204, 20, 173],⟨areaIndex (3,7,8),true,(48521/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[168, 176, 16, 205, 34, 193, 19],⟨areaIndex (1,7,8),true,(104259/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[168, 23, 194, 199, 218, 31, 12],⟨areaIndex (0,4,7),true,(162709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[169, 24, 195, 200, 39, 31, 207],⟨areaIndex (0,7,8),true,(131631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 183, 2, 201, 30, 189, 177],⟨areaIndex (3,7,9),true,(123919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 181, 187, 25, 171, 170],⟨areaIndex (1,2,8),false,(651829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[144, 181, 9, 26, 223, 28, 221],⟨areaIndex (0,1,8),true,(34307/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 188, 190, 12, 38],⟨areaIndex (2,3,7),true,(135423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 189, 191, 146, 185],⟨areaIndex (3,5,7),false,(650279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[167, 20, 187, 190, 226, 224, 39],⟨areaIndex (0,1,7),true,(22989/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(22989/200000)⟩, ⟨areaIndex (3,5,7),false,(650279/1000000)⟩, ⟨areaIndex (2,3,7),true,(135423/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(34307/250000)⟩, ⟨areaIndex (1,2,8),false,(651829/1000000)⟩, ⟨areaIndex (3,7,9),true,(123919/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(131631/1000000)⟩, ⟨areaIndex (0,4,7),true,(162709/1000000)⟩, ⟨areaIndex (1,7,8),true,(104259/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(48521/500000)⟩, ⟨areaIndex (2,3,4),false,(321523/500000)⟩, ⟨areaIndex (2,4,5),false,(69083/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 185, 41, 2],⟨areaIndex (2,3,8),true,(2467/20000)⟩⟩, .regular ⟨.polynomial 21,[190, 10],⟨areaIndex (2,3,5),true,(174223/250000)⟩⟩,
   .regular ⟨.polynomial 22,[2, 212, 200],⟨areaIndex (0,1,9),true,(60189/200000)⟩⟩, .regular ⟨.polynomial 23,[221, 10, 196],⟨areaIndex (0,2,4),true,(348709/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[222, 10, 193],⟨areaIndex (0,2,8),true,(317631/1000000)⟩⟩, .regular ⟨.polynomial 40,[212, 13, 194],⟨areaIndex (1,2,8),true,(290259/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[208, 204, 11],⟨areaIndex (1,3,9),true,(309919/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 199, 193],⟨areaIndex (2,3,4),true,(6187/20000)⟩⟩,
   .regular ⟨.polynomial 37,[194, 17, 189],⟨areaIndex (3,4,7),true,(141521/500000)⟩⟩, .regular ⟨.polynomial 29,[194, 18, 35],⟨areaIndex (3,5,7),true,(326983/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[235, 3, 7, 213, 181],⟨areaIndex (0,1,3),true,(6789/31250)⟩⟩, .regular ⟨.polynomial 4,[3, 202, 9, 204, 22],⟨areaIndex (2,3,7),true,(6773/50000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(6773/50000)⟩, ⟨areaIndex (0,1,3),true,(6789/31250)⟩, ⟨areaIndex (3,5,7),true,(326983/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(141521/500000)⟩, ⟨areaIndex (2,3,4),true,(6187/20000)⟩, ⟨areaIndex (1,3,9),true,(309919/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(290259/1000000)⟩, ⟨areaIndex (0,2,8),true,(317631/1000000)⟩, ⟨areaIndex (0,2,4),true,(348709/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(60189/200000)⟩, ⟨areaIndex (2,3,5),true,(174223/250000)⟩, ⟨areaIndex (2,3,8),true,(2467/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[10, 21, 0, 197, 13],⟨areaIndex (2,3,8),true,(123371/1000000)⟩⟩, .regular ⟨.polynomial 6,[238, 11, 32, 25, 186],⟨areaIndex (0,2,5),true,(174463/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[26, 4, 217, 205, 162],⟨areaIndex (1,5,7),true,(177963/1000000)⟩⟩, .regular ⟨.polynomial 8,[29, 217, 206, 31, 208, 218, 191],⟨areaIndex (4,5,7),true,(171139/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[207, 217, 205, 219, 29, 218, 192],⟨areaIndex (5,7,8),true,(68477/500000)⟩⟩, .regular ⟨.polynomial 32,[36, 209, 202, 13, 231, 31, 27],⟨areaIndex (0,5,8),true,(30129/200000)⟩⟩,
   .regular ⟨.polynomial 38,[34, 209, 9, 30, 220, 32, 166],⟨areaIndex (1,4,7),true,(84531/500000)⟩⟩, .regular ⟨.polynomial 33,[15, 204, 211, 38, 14, 206, 167],⟨areaIndex (0,4,8),true,(102773/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[37, 205, 212, 223, 14, 207, 168],⟨areaIndex (1,4,8),true,(12827/100000)⟩⟩, .regular ⟨.polynomial 11,[19, 231, 40, 209, 7, 26, 200],⟨areaIndex (5,7,9),true,(33031/250000)⟩⟩,
   .regular ⟨.polynomial 35,[236, 2, 208],⟨areaIndex (0,3,4),true,(288773/1000000)⟩⟩, .regular ⟨.polynomial 36,[237, 5, 208],⟨areaIndex (0,3,5),true,(67329/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(67329/200000)⟩, ⟨areaIndex (0,3,4),true,(288773/1000000)⟩, ⟨areaIndex (5,7,9),true,(33031/250000)⟩,
   ⟨areaIndex (1,4,8),true,(12827/100000)⟩, ⟨areaIndex (0,4,8),true,(102773/1000000)⟩, ⟨areaIndex (1,4,7),true,(84531/500000)⟩,
   ⟨areaIndex (0,5,8),true,(30129/200000)⟩, ⟨areaIndex (5,7,8),true,(68477/500000)⟩, ⟨areaIndex (4,5,7),true,(171139/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(177963/1000000)⟩, ⟨areaIndex (0,2,5),true,(174463/1000000)⟩, ⟨areaIndex (2,3,8),true,(123371/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[231, 226, 12],⟨areaIndex (1,2,3),true,(16073/50000)⟩⟩, .regular ⟨.polynomial 39,[232, 6, 218],⟨areaIndex (1,2,4),true,(177531/500000)⟩⟩,
   .regular ⟨.polynomial 14,[227, 5, 212],⟨areaIndex (1,3,4),true,(31427/100000)⟩⟩, .regular ⟨.polynomial 15,[14, 219, 213],⟨areaIndex (2,3,4),true,(309371/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[221, 219, 12],⟨areaIndex (2,4,5),true,(357139/1000000)⟩⟩, .regular ⟨.polynomial 17,[220, 218, 12],⟨areaIndex (2,5,8),true,(161477/500000)⟩⟩,
   .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(16073/50000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(690629/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(642861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[211, 221, 243, 251, 247, 20, 216],⟨areaIndex (3,7,8),true,(97069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[211, 219, 16, 248, 34, 236, 19],⟨areaIndex (1,7,8),true,(13037/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[211, 23, 237, 242, 261, 31, 12],⟨areaIndex (0,4,7),true,(162793/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(162793/1000000)⟩, ⟨areaIndex (1,7,8),true,(13037/125000)⟩, ⟨areaIndex (3,7,8),true,(97069/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(642861/1000000)⟩, ⟨areaIndex (2,4,5),false,(690629/1000000)⟩, ⟨areaIndex (1,2,5),true,(16073/50000)⟩,
   ⟨areaIndex (2,5,8),true,(161477/500000)⟩, ⟨areaIndex (2,4,5),true,(357139/1000000)⟩, ⟨areaIndex (2,3,4),true,(309371/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(31427/100000)⟩, ⟨areaIndex (1,2,4),true,(177531/500000)⟩, ⟨areaIndex (1,2,3),true,(16073/50000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[212, 24, 238, 243, 39, 31, 250],⟨areaIndex (0,7,8),true,(65867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[41, 226, 2, 244, 30, 232, 220],⟨areaIndex (3,7,9),true,(123949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 224, 230, 25, 214, 213],⟨areaIndex (1,2,8),false,(651793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[187, 224, 9, 26, 266, 28, 264],⟨areaIndex (0,1,8),true,(3431/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 24, 231, 233, 12, 38],⟨areaIndex (2,3,7),true,(135503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 25, 232, 234, 189, 228],⟨areaIndex (3,5,7),false,(162551/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 20, 230, 233, 269, 267, 39],⟨areaIndex (0,1,7),true,(28737/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[1, 26, 9, 228, 41, 2],⟨areaIndex (2,3,8),true,(6171/50000)⟩⟩,
   .regular ⟨.polynomial 21,[233, 10],⟨areaIndex (2,3,5),true,(696919/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 255, 243],⟨areaIndex (0,1,9),true,(75237/250000)⟩⟩,
   .regular ⟨.polynomial 23,[264, 10, 239],⟨areaIndex (0,2,4),true,(348793/1000000)⟩⟩, .regular ⟨.polynomial 24,[265, 10, 236],⟨areaIndex (0,2,8),true,(158867/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(158867/500000)⟩, ⟨areaIndex (0,2,4),true,(348793/1000000)⟩, ⟨areaIndex (0,1,9),true,(75237/250000)⟩,
   ⟨areaIndex (2,3,5),true,(696919/1000000)⟩, ⟨areaIndex (2,3,8),true,(6171/50000)⟩, ⟨areaIndex (0,1,7),true,(28737/250000)⟩,
   ⟨areaIndex (3,5,7),false,(162551/250000)⟩, ⟨areaIndex (2,3,7),true,(135503/1000000)⟩, ⟨areaIndex (0,1,8),true,(3431/25000)⟩,
   ⟨areaIndex (1,2,8),false,(651793/1000000)⟩, ⟨areaIndex (3,7,9),true,(123949/1000000)⟩, ⟨areaIndex (0,7,8),true,(65867/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[255, 13, 237],⟨areaIndex (1,2,8),true,(36287/125000)⟩⟩, .regular ⟨.polynomial 27,[251, 247, 11],⟨areaIndex (1,3,9),true,(309949/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[6, 242, 236],⟨areaIndex (2,3,4),true,(15471/50000)⟩⟩, .regular ⟨.polynomial 37,[237, 17, 232],⟨areaIndex (3,4,7),true,(283069/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[237, 18, 35],⟨areaIndex (3,5,7),true,(327023/1000000)⟩⟩, .regular ⟨.polynomial 1,[278, 3, 7, 256, 224],⟨areaIndex (0,1,3),true,(54313/250000)⟩⟩,
   .regular ⟨.polynomial 4,[3, 245, 9, 247, 22],⟨areaIndex (2,3,7),true,(135513/1000000)⟩⟩, .regular ⟨.polynomial 30,[10, 21, 0, 240, 13],⟨areaIndex (2,3,8),true,(4937/40000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 3, 259, 247, 204],⟨areaIndex (1,5,7),true,(89023/500000)⟩⟩, .regular ⟨.polynomial 8,[28, 259, 248, 30, 250, 260, 233],⟨areaIndex (4,5,7),true,(42797/250000)⟩⟩,
   .regular ⟨.polynomial 9,[249, 259, 247, 261, 28, 260, 234],⟨areaIndex (5,7,8),true,(27391/200000)⟩⟩, .regular ⟨.polynomial 32,[35, 251, 244, 12, 273, 30, 26],⟨areaIndex (0,5,8),true,(6033/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(6033/40000)⟩, ⟨areaIndex (5,7,8),true,(27391/200000)⟩, ⟨areaIndex (4,5,7),true,(42797/250000)⟩,
   ⟨areaIndex (1,5,7),true,(89023/500000)⟩, ⟨areaIndex (2,3,8),true,(4937/40000)⟩, ⟨areaIndex (2,3,7),true,(135513/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(54313/250000)⟩, ⟨areaIndex (3,5,7),true,(327023/1000000)⟩, ⟨areaIndex (3,4,7),true,(283069/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(15471/50000)⟩, ⟨areaIndex (1,3,9),true,(309949/1000000)⟩, ⟨areaIndex (1,2,8),true,(36287/125000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[33, 251, 8, 29, 262, 31, 208],⟨areaIndex (1,4,7),true,(169169/1000000)⟩⟩, .regular ⟨.polynomial 33,[14, 246, 253, 37, 13, 248, 209],⟨areaIndex (0,4,8),true,(102861/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[36, 247, 254, 265, 13, 249, 210],⟨areaIndex (1,4,8),true,(25663/200000)⟩⟩, .regular ⟨.polynomial 35,[277, 1, 249],⟨areaIndex (0,3,4),true,(288861/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[278, 4, 249],⟨areaIndex (0,3,5),true,(13473/40000)⟩⟩, .regular ⟨.polynomial 13,[272, 267, 10],⟨areaIndex (1,2,3),true,(321513/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[273, 5, 259],⟨areaIndex (1,2,4),true,(355169/1000000)⟩⟩, .regular ⟨.polynomial 14,[268, 4, 253],⟨areaIndex (1,3,4),true,(62863/200000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 260, 254],⟨areaIndex (2,3,4),true,(12377/40000)⟩⟩, .regular ⟨.polynomial 16,[262, 260, 11],⟨areaIndex (2,4,5),true,(89297/250000)⟩⟩,
   .regular ⟨.polynomial 17,[261, 259, 11],⟨areaIndex (2,5,8),true,(64591/200000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(321513/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(321513/1000000)⟩, ⟨areaIndex (2,5,8),true,(64591/200000)⟩, ⟨areaIndex (2,4,5),true,(89297/250000)⟩,
   ⟨areaIndex (2,3,4),true,(12377/40000)⟩, ⟨areaIndex (1,3,4),true,(62863/200000)⟩, ⟨areaIndex (1,2,4),true,(355169/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(321513/1000000)⟩, ⟨areaIndex (0,3,5),true,(13473/40000)⟩, ⟨areaIndex (0,3,4),true,(288861/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(25663/200000)⟩, ⟨areaIndex (0,4,8),true,(102861/1000000)⟩, ⟨areaIndex (1,4,7),true,(169169/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 20,[3],⟨areaIndex (2,4,5),false,(27623/40000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,3,4),false,(160703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[252, 262, 284, 292, 288, 18, 257],⟨areaIndex (3,7,8),true,(97077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[252, 260, 15, 289, 32, 277, 18],⟨areaIndex (1,7,8),true,(20861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[252, 21, 278, 283, 302, 29, 12],⟨areaIndex (0,4,7),true,(2544/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[253, 22, 279, 284, 37, 29, 291],⟨areaIndex (0,7,8),true,(65877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 267, 2, 285, 28, 273, 261],⟨areaIndex (3,7,9),true,(24791/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[5, 265, 271, 23, 255, 254],⟨areaIndex (1,2,8),false,(81473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[228, 265, 9, 24, 307, 26, 305],⟨areaIndex (0,1,8),true,(68621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 23, 272, 274, 12, 36],⟨areaIndex (2,3,7),true,(33881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 24, 273, 275, 230, 269],⟨areaIndex (3,5,7),false,(81273/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 24, 8, 268, 38, 1],⟨areaIndex (2,3,8),true,(123439/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(123439/1000000)⟩, ⟨areaIndex (3,5,7),false,(81273/125000)⟩, ⟨areaIndex (2,3,7),true,(33881/250000)⟩,
   ⟨areaIndex (0,1,8),true,(68621/500000)⟩, ⟨areaIndex (1,2,8),false,(81473/125000)⟩, ⟨areaIndex (3,7,9),true,(24791/200000)⟩,
   ⟨areaIndex (0,7,8),true,(65877/500000)⟩, ⟨areaIndex (0,4,7),true,(2544/15625)⟩, ⟨areaIndex (1,7,8),true,(20861/200000)⟩,
   ⟨areaIndex (3,7,8),true,(97077/1000000)⟩, ⟨areaIndex (2,3,4),false,(160703/250000)⟩, ⟨areaIndex (2,4,5),false,(27623/40000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 21,[273, 9],⟨areaIndex (2,3,5),true,(696927/1000000)⟩⟩, .regular ⟨.polynomial 23,[303, 8, 278],⟨areaIndex (0,2,4),true,(21801/62500)⟩⟩,
   .regular ⟨.polynomial 24,[304, 8, 275],⟨areaIndex (0,2,8),true,(158877/500000)⟩⟩, .regular ⟨.polynomial 40,[294, 11, 276],⟨areaIndex (1,2,8),true,(58061/200000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 286, 9],⟨areaIndex (1,3,9),true,(61991/200000)⟩⟩, .regular ⟨.polynomial 28,[5, 281, 275],⟨areaIndex (2,3,4),true,(309439/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[276, 15, 271],⟨areaIndex (3,4,7),true,(283077/1000000)⟩⟩, .regular ⟨.polynomial 29,[276, 16, 32],⟨areaIndex (3,5,7),true,(40879/125000)⟩⟩,
   .regular ⟨.polynomial 4,[2, 283, 7, 285, 19],⟨areaIndex (2,3,7),true,(135527/1000000)⟩⟩, .regular ⟨.polynomial 30,[8, 18, 0, 278, 10],⟨areaIndex (2,3,8),true,(123441/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 2, 297, 285, 242],⟨areaIndex (1,5,7),true,(178069/1000000)⟩⟩, .regular ⟨.polynomial 8,[25, 297, 286, 27, 288, 298, 271],⟨areaIndex (4,5,7),true,(107/625)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(107/625)⟩, ⟨areaIndex (1,5,7),true,(178069/1000000)⟩, ⟨areaIndex (2,3,8),true,(123441/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(135527/1000000)⟩, ⟨areaIndex (3,5,7),true,(40879/125000)⟩, ⟨areaIndex (3,4,7),true,(283077/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(309439/1000000)⟩, ⟨areaIndex (1,3,9),true,(61991/200000)⟩, ⟨areaIndex (1,2,8),true,(58061/200000)⟩,
   ⟨areaIndex (0,2,8),true,(158877/500000)⟩, ⟨areaIndex (0,2,4),true,(21801/62500)⟩, ⟨areaIndex (2,3,5),true,(696927/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 9,[287, 297, 285, 299, 25, 298, 272],⟨areaIndex (5,7,8),true,(34239/250000)⟩⟩, .regular ⟨.polynomial 32,[32, 289, 282, 11, 311, 27, 23],⟨areaIndex (0,5,8),true,(150873/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 289, 7, 26, 300, 28, 246],⟨areaIndex (1,4,7),true,(84599/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 284, 291, 34, 12, 286, 247],⟨areaIndex (0,4,8),true,(102883/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 285, 292, 303, 12, 287, 248],⟨areaIndex (1,4,8),true,(128327/1000000)⟩⟩, .regular ⟨.polynomial 35,[315, 1, 287],⟨areaIndex (0,3,4),true,(288883/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[316, 4, 287],⟨areaIndex (0,3,5),true,(336873/1000000)⟩⟩, .regular ⟨.polynomial 13,[310, 305, 10],⟨areaIndex (1,2,3),true,(321527/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[311, 5, 297],⟨areaIndex (1,2,4),true,(177599/500000)⟩⟩, .regular ⟨.polynomial 14,[306, 4, 291],⟨areaIndex (1,3,4),true,(314327/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 298, 292],⟨areaIndex (2,3,4),true,(309441/1000000)⟩⟩, .regular ⟨.polynomial 16,[300, 298, 11],⟨areaIndex (2,4,5),true,(893/2500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(893/2500)⟩, ⟨areaIndex (2,3,4),true,(309441/1000000)⟩, ⟨areaIndex (1,3,4),true,(314327/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(177599/500000)⟩, ⟨areaIndex (1,2,3),true,(321527/1000000)⟩, ⟨areaIndex (0,3,5),true,(336873/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(288883/1000000)⟩, ⟨areaIndex (1,4,8),true,(128327/1000000)⟩, ⟨areaIndex (0,4,8),true,(102883/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(84599/500000)⟩, ⟨areaIndex (0,5,8),true,(150873/1000000)⟩, ⟨areaIndex (5,7,8),true,(34239/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 18,[4],⟨areaIndex (1,2,5),true,(321527/1000000)⟩⟩, .regular ⟨.polynomial 20,[2],⟨areaIndex (2,4,5),false,(690559/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[2],⟨areaIndex (2,3,4),false,(1607/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[289, 299, 321, 329, 325, 17, 294],⟨areaIndex (3,7,8),true,(97079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[289, 297, 14, 326, 69, 314, 17],⟨areaIndex (1,7,8),true,(104307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[289, 20, 315, 320, 339, 27, 11],⟨areaIndex (0,4,7),true,(81411/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[290, 21, 316, 321, 33, 27, 328],⟨areaIndex (0,7,8),true,(65879/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[35, 304, 2, 322, 26, 310, 298],⟨areaIndex (3,7,9),true,(30989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 20, 307, 309, 9, 31],⟨areaIndex (2,3,7),true,(135531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[7, 21, 308, 310, 265, 304],⟨areaIndex (3,5,7),false,(325089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[0, 21, 6, 303, 33, 1],⟨areaIndex (2,3,8),true,(24689/200000)⟩⟩, .regular ⟨.polynomial 21,[308, 7],⟨areaIndex (2,3,5),true,(696929/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(696929/1000000)⟩, ⟨areaIndex (2,3,8),true,(24689/200000)⟩, ⟨areaIndex (3,5,7),false,(325089/500000)⟩,
   ⟨areaIndex (2,3,7),true,(135531/1000000)⟩, ⟨areaIndex (3,7,9),true,(30989/250000)⟩, ⟨areaIndex (0,7,8),true,(65879/500000)⟩,
   ⟨areaIndex (0,4,7),true,(81411/500000)⟩, ⟨areaIndex (1,7,8),true,(104307/1000000)⟩, ⟨areaIndex (3,7,8),true,(97079/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(1607/2500)⟩, ⟨areaIndex (2,4,5),false,(690559/1000000)⟩, ⟨areaIndex (1,2,5),true,(321527/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[338, 6, 313],⟨areaIndex (0,2,4),true,(174411/500000)⟩⟩, .regular ⟨.polynomial 24,[339, 6, 310],⟨areaIndex (0,2,8),true,(158879/500000)⟩⟩,
   .regular ⟨.polynomial 40,[329, 9, 311],⟨areaIndex (1,2,8),true,(290307/1000000)⟩⟩, .regular ⟨.polynomial 27,[325, 321, 7],⟨areaIndex (1,3,9),true,(77489/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 316, 310],⟨areaIndex (2,3,4),true,(61889/200000)⟩⟩, .regular ⟨.polynomial 37,[311, 13, 306],⟨areaIndex (3,4,7),true,(283079/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[311, 14, 29],⟨areaIndex (3,5,7),true,(65407/200000)⟩⟩, .regular ⟨.polynomial 31,[18, 0, 330, 318, 275],⟨areaIndex (1,5,7),true,(7123/40000)⟩⟩,
   .regular ⟨.polynomial 8,[20, 330, 319, 22, 321, 331, 304],⟨areaIndex (4,5,7),true,(42801/250000)⟩⟩, .regular ⟨.polynomial 32,[26, 321, 314, 8, 343, 21, 18],⟨areaIndex (0,5,8),true,(30177/200000)⟩⟩,
   .regular ⟨.polynomial 38,[24, 321, 4, 21, 332, 22, 278],⟨areaIndex (1,4,7),true,(33841/200000)⟩⟩, .regular ⟨.polynomial 33,[10, 316, 323, 28, 9, 318, 279],⟨areaIndex (0,4,8),true,(102889/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(102889/1000000)⟩, ⟨areaIndex (1,4,7),true,(33841/200000)⟩, ⟨areaIndex (0,5,8),true,(30177/200000)⟩,
   ⟨areaIndex (4,5,7),true,(42801/250000)⟩, ⟨areaIndex (1,5,7),true,(7123/40000)⟩, ⟨areaIndex (3,5,7),true,(65407/200000)⟩,
   ⟨areaIndex (3,4,7),true,(283079/1000000)⟩, ⟨areaIndex (2,3,4),true,(61889/200000)⟩, ⟨areaIndex (1,3,9),true,(77489/250000)⟩,
   ⟨areaIndex (1,2,8),true,(290307/1000000)⟩, ⟨areaIndex (0,2,8),true,(158879/500000)⟩, ⟨areaIndex (0,2,4),true,(174411/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 10,[27, 317, 324, 335, 9, 319, 280],⟨areaIndex (1,4,8),true,(12833/100000)⟩⟩, .regular ⟨.polynomial 35,[347, 1, 319],⟨areaIndex (0,3,4),true,(288889/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[348, 4, 319],⟨areaIndex (0,3,5),true,(67377/200000)⟩⟩, .regular ⟨.polynomial 39,[342, 4, 328],⟨areaIndex (1,2,4),true,(71041/200000)⟩⟩,
   .regular ⟨.polynomial 14,[337, 3, 322],⟨areaIndex (1,3,4),true,(31433/100000)⟩⟩, .regular ⟨.polynomial 16,[330, 328, 8],⟨areaIndex (2,4,5),true,(89301/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13],⟨areaIndex (2,4,5),false,(138111/200000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,3,4),false,(160699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[317, 325, 10, 354, 97, 342, 12],⟨areaIndex (1,7,8),true,(26077/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[317, 24, 343, 348, 367, 20, 7],⟨areaIndex (0,4,7),true,(20353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 13, 333, 335, 17, 22],⟨areaIndex (2,3,7),true,(33883/250000)⟩⟩, .regular ⟨.polynomial 23,[361, 1, 336],⟨areaIndex (0,2,4),true,(43603/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(43603/125000)⟩, ⟨areaIndex (2,3,7),true,(33883/250000)⟩, ⟨areaIndex (0,4,7),true,(20353/125000)⟩,
   ⟨areaIndex (1,7,8),true,(26077/250000)⟩, ⟨areaIndex (2,3,4),false,(160699/250000)⟩, ⟨areaIndex (2,4,5),false,(138111/200000)⟩,
   ⟨areaIndex (2,4,5),true,(89301/250000)⟩, ⟨areaIndex (1,3,4),true,(31433/100000)⟩, ⟨areaIndex (1,2,4),true,(71041/200000)⟩,
   ⟨areaIndex (0,3,5),true,(67377/200000)⟩, ⟨areaIndex (0,3,4),true,(288889/1000000)⟩, ⟨areaIndex (1,4,8),true,(12833/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 26,[351, 346, 1],⟨areaIndex (1,2,3),true,(80383/250000)⟩⟩, .regular ⟨.polynomial 40,[352, 4, 334],⟨areaIndex (1,2,8),true,(72577/250000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 348, 337, 9, 339, 349, 322],⟨areaIndex (4,5,7),true,(34241/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 339, 332, 3, 361, 9, 7],⟨areaIndex (0,5,8),true,(150889/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 333, 340, 13, 26, 335, 296],⟨areaIndex (0,4,8),true,(102891/1000000)⟩⟩, .regular ⟨.polynomial 10,[13, 334, 341, 352, 3, 336, 297],⟨areaIndex (1,4,8),true,(128331/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[364, 1, 336],⟨areaIndex (0,3,4),true,(288891/1000000)⟩⟩, .regular ⟨.polynomial 36,[365, 3, 336],⟨areaIndex (0,3,5),true,(336889/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[353, 2, 338],⟨areaIndex (1,3,4),true,(314331/1000000)⟩⟩, .regular ⟨.polynomial 16,[346, 344, 6],⟨areaIndex (2,4,5),true,(71441/200000)⟩⟩,
   .regular ⟨.polynomial 18,[9],⟨areaIndex (1,2,5),true,(80383/250000)⟩⟩, .regular ⟨.polynomial 20,[1],⟨areaIndex (2,3,4),false,(128559/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(128559/200000)⟩, ⟨areaIndex (1,2,5),true,(80383/250000)⟩, ⟨areaIndex (2,4,5),true,(71441/200000)⟩,
   ⟨areaIndex (1,3,4),true,(314331/1000000)⟩, ⟨areaIndex (0,3,5),true,(336889/1000000)⟩, ⟨areaIndex (0,3,4),true,(288891/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(128331/1000000)⟩, ⟨areaIndex (0,4,8),true,(102891/1000000)⟩, ⟨areaIndex (0,5,8),true,(150889/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34241/200000)⟩, ⟨areaIndex (1,2,8),true,(72577/250000)⟩, ⟨areaIndex (1,2,3),true,(80383/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[332, 13, 358, 363, 382, 12, 5],⟨areaIndex (0,4,7),true,(6513/40000)⟩⟩, .regular ⟨.polynomial 23,[375, 0, 350],⟨areaIndex (0,2,4),true,(13953/40000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 350, 343, 0, 372, 4, 2],⟨areaIndex (0,5,8),true,(15089/100000)⟩⟩, .regular ⟨.polynomial 38,[6, 350, 33, 4, 361, 5, 307],⟨areaIndex (1,4,7),true,(21151/125000)⟩⟩,
   .regular ⟨.polynomial 36,[374, 1, 345],⟨areaIndex (0,3,5),true,(33689/100000)⟩⟩, .regular ⟨.polynomial 39,[368, 1, 354],⟨areaIndex (1,2,4),true,(44401/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(44401/125000)⟩, ⟨areaIndex (0,3,5),true,(33689/100000)⟩, ⟨areaIndex (1,4,7),true,(21151/125000)⟩,
   ⟨areaIndex (0,5,8),true,(15089/100000)⟩, ⟨areaIndex (0,2,4),true,(13953/40000)⟩, ⟨areaIndex (0,4,7),true,(6513/40000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(75237/250000)⟩, ⟨areaIndex (0,3,5),true,(33689/100000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(80383/250000)⟩,
   ⟨areaIndex (1,2,4),true,(44401/125000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(72577/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(77489/250000)⟩,
   ⟨areaIndex (2,3,4),true,(61889/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state27.contains) = true := by decide +kernel
  intro e he
  exact hb28 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmStage0
