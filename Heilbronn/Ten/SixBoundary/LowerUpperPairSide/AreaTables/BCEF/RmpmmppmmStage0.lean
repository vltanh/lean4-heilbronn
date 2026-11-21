module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage0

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
   Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(99826484101/125000000000)⟩, ⟨areaIndex (2,3,5),false,(958049653/1000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(124636861009/200000000000)⟩, ⟨areaIndex (0,1,4),false,(291353/1000000)⟩, ⟨areaIndex (0,1,3),false,(169202903071/250000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(708647/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(137926647759/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(80797096929/250000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩, ⟨areaIndex (0,2,3),true,(169588353821/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (958049653/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (124636861009/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (291353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (169202903071/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (137926647759/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (80797096929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (7812690811/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (169588353821/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 1 2 3 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 7 1 3 4 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 2 4 7 8

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 3 5 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 0 2 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 7 9 0 1 3 4

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,2,3,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,3,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (1,2,3,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,3,4,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,4,7,8)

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

def terms20 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation23 : Relation := .fan (0,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,3,4) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,3,5) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (1,3,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 1 3 4 5 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 7 9 0 1 3 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 3 5 0 2 4 9

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 4 8 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 8 9 1 3 4 5

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 33, 22],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[55, 42, 53, 49, 14],⟨areaIndex (0,2,5),true,(109487/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 34, 52, 38, 5],⟨areaIndex (0,1,3),true,(254053/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 25, 45, 39, 13],⟨areaIndex (1,3,8),true,(108031/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 26, 46, 33, 14],⟨areaIndex (2,3,8),true,(5797/50000)⟩⟩, .regular ⟨.polynomial 5,[53, 28, 46, 34, 15],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 60, 32, 3, 1, 59, 8],⟨areaIndex (0,1,8),true,(21291/200000)⟩⟩, .regular ⟨.polynomial 7,[43, 46, 28, 58, 39, 47, 10],⟨areaIndex (0,3,7),true,(18217/125000)⟩⟩,
   .regular ⟨.polynomial 8,[35, 4, 33, 44, 34, 42, 16],⟨areaIndex (4,7,8),true,(146827/1000000)⟩⟩, .regular ⟨.polynomial 9,[52, 35, 29, 57, 51, 3, 11],⟨areaIndex (0,5,8),true,(128677/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[46, 35, 32, 48, 6, 37, 9],⟨areaIndex (2,3,7),true,(1493/12500)⟩⟩, .regular ⟨.polynomial 11,[59, 31, 37, 54, 57, 34, 12],⟨areaIndex (0,4,8),true,(132601/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(132601/1000000)⟩, ⟨areaIndex (2,3,7),true,(1493/12500)⟩, ⟨areaIndex (0,5,8),true,(128677/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(146827/1000000)⟩, ⟨areaIndex (0,3,7),true,(18217/125000)⟩, ⟨areaIndex (0,1,8),true,(21291/200000)⟩,
   ⟨areaIndex (2,4,5),true,(105933/1000000)⟩, ⟨areaIndex (2,3,8),true,(5797/50000)⟩, ⟨areaIndex (1,3,8),true,(108031/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(254053/1000000)⟩, ⟨areaIndex (0,2,5),true,(109487/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[48, 51, 56, 42, 65, 31, 26],⟨areaIndex (4,7,9),true,(78153/500000)⟩⟩, .regular ⟨.polynomial 13,[60, 5, 2],⟨areaIndex (0,2,3),true,(11193/31250)⟩⟩,
   .regular ⟨.polynomial 14,[56, 4, 34],⟨areaIndex (0,3,5),true,(314677/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 49, 4],⟨areaIndex (1,2,3),true,(1909/6250)⟩⟩,
   .regular ⟨.polynomial 16,[18, 5, 43],⟨areaIndex (3,4,7),false,(129949/200000)⟩⟩, .regular ⟨.polynomial 17,[44, 42, 8],⟨areaIndex (2,4,8),true,(332827/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (1,2,5),true,(1909/6250)⟩⟩, .regular ⟨.polynomial 19,[42],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[32, 50, 59, 71, 64, 56, 41],⟨areaIndex (3,4,7),true,(21857/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[32, 45, 60, 68, 63, 16, 39],⟨areaIndex (3,7,8),true,(48037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[32, 44, 10, 64, 75, 28],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[33, 45, 11, 65, 9, 52],⟨areaIndex (2,3,8),true,(14759/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14759/125000)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (3,7,8),true,(48037/500000)⟩,
   ⟨areaIndex (3,4,7),true,(21857/62500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(1909/6250)⟩,
   ⟨areaIndex (2,4,8),true,(332827/1000000)⟩, ⟨areaIndex (3,4,7),false,(129949/200000)⟩, ⟨areaIndex (1,2,3),true,(1909/6250)⟩,
   ⟨areaIndex (0,3,5),true,(314677/1000000)⟩, ⟨areaIndex (0,2,3),true,(11193/31250)⟩, ⟨areaIndex (4,7,9),true,(78153/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[34, 46, 12, 66, 72, 26],⟨areaIndex (2,4,8),false,(320313/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[33, 14, 59, 63, 78, 73, 69],⟨areaIndex (0,4,7),true,(77089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[34, 15, 60, 64, 19, 72, 68],⟨areaIndex (0,7,8),true,(1503/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[29, 6, 54, 16, 8, 62, 58],⟨areaIndex (1,5,7),true,(120357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[30, 50, 10, 4, 76, 72],⟨areaIndex (0,4,8),true,(75863/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[31, 51, 11, 5, 27, 14, 70],⟨areaIndex (0,5,8),true,(180351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[32, 52, 12, 6, 38, 37],⟨areaIndex (1,2,8),false,(660583/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[6, 22, 56, 58, 59, 52, 49],⟨areaIndex (3,7,9),true,(120001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[32, 19, 56, 59, 86, 85, 82],⟨areaIndex (0,1,7),true,(58069/500000)⟩⟩, .regular ⟨.polynomial 20,[58, 11],⟨areaIndex (2,3,4),true,(173981/250000)⟩⟩,
   .regular ⟨.polynomial 21,[59, 12],⟨areaIndex (2,3,5),true,(173981/250000)⟩⟩, .regular ⟨.polynomial 22,[2, 74, 65],⟨areaIndex (0,1,9),true,(151069/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(151069/500000)⟩, ⟨areaIndex (2,3,5),true,(173981/250000)⟩, ⟨areaIndex (2,3,4),true,(173981/250000)⟩,
   ⟨areaIndex (0,1,7),true,(58069/500000)⟩, ⟨areaIndex (3,7,9),true,(120001/1000000)⟩, ⟨areaIndex (1,2,8),false,(660583/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(180351/1000000)⟩, ⟨areaIndex (0,4,8),true,(75863/500000)⟩, ⟨areaIndex (1,5,7),true,(120357/500000)⟩,
   ⟨areaIndex (0,7,8),true,(1503/12500)⟩, ⟨areaIndex (0,4,7),true,(77089/500000)⟩, ⟨areaIndex (2,4,8),false,(320313/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 23,[83, 9, 61],⟨areaIndex (0,2,8),true,(957/3125)⟩⟩, .regular ⟨.polynomial 24,[79, 8, 59],⟨areaIndex (0,3,4),true,(168863/500000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 8, 58],⟨areaIndex (0,3,5),true,(366351/1000000)⟩⟩, .regular ⟨.polynomial 26,[73, 69, 7],⟨areaIndex (1,3,9),true,(306001/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[93, 0, 4, 76, 43],⟨areaIndex (0,1,3),true,(275579/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 63, 83, 77, 51],⟨areaIndex (1,3,8),true,(110447/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 20, 31, 64, 25],⟨areaIndex (2,3,8),true,(59999/500000)⟩⟩, .regular ⟨.polynomial 28,[95, 8, 4, 24, 48],⟨areaIndex (0,2,5),true,(44593/250000)⟩⟩,
   .regular ⟨.polynomial 7,[80, 83, 65, 11, 4, 18, 47],⟨areaIndex (0,3,7),true,(162679/1000000)⟩⟩, .regular ⟨.polynomial 8,[72, 3, 70, 81, 27, 79, 53],⟨areaIndex (4,7,8),true,(38591/250000)⟩⟩,
   .regular ⟨.polynomial 29,[63, 6, 61, 81, 62, 4, 52],⟨areaIndex (5,8,9),true,(106359/1000000)⟩⟩, .regular ⟨.polynomial 10,[83, 72, 69, 85, 5, 74, 24],⟨areaIndex (2,3,7),true,(4977/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(4977/40000)⟩, ⟨areaIndex (5,8,9),true,(106359/1000000)⟩, ⟨areaIndex (4,7,8),true,(38591/250000)⟩,
   ⟨areaIndex (0,3,7),true,(162679/1000000)⟩, ⟨areaIndex (0,2,5),true,(44593/250000)⟩, ⟨areaIndex (2,3,8),true,(59999/500000)⟩,
   ⟨areaIndex (1,3,8),true,(110447/1000000)⟩, ⟨areaIndex (0,1,3),true,(275579/1000000)⟩, ⟨areaIndex (1,3,9),true,(306001/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(366351/1000000)⟩, ⟨areaIndex (0,3,4),true,(168863/500000)⟩, ⟨areaIndex (0,2,8),true,(957/3125)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 11,[96, 68, 30, 9, 11, 71, 28],⟨areaIndex (0,4,8),true,(191469/1000000)⟩⟩, .regular ⟨.polynomial 12,[85, 88, 11, 79, 102, 17, 63],⟨areaIndex (4,7,9),true,(162521/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[85, 89, 11, 80, 102, 18, 64],⟨areaIndex (5,7,9),true,(150143/1000000)⟩⟩, .regular ⟨.polynomial 13,[98, 6, 3],⟨areaIndex (0,2,3),true,(47513/125000)⟩⟩,
   .regular ⟨.polynomial 31,[94, 3, 74],⟨areaIndex (0,3,4),true,(377469/1000000)⟩⟩, .regular ⟨.polynomial 15,[91, 87, 5],⟨areaIndex (1,2,3),true,(12417/40000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 84, 3],⟨areaIndex (1,5,9),true,(483857/1000000)⟩⟩, .regular ⟨.polynomial 16,[57, 7, 82],⟨areaIndex (3,4,7),false,(16119/25000)⟩⟩,
   .regular ⟨.polynomial 17,[83, 81, 10],⟨areaIndex (2,4,8),true,(85091/250000)⟩⟩, .regular ⟨.polynomial 33,[84, 81, 7],⟨areaIndex (2,4,9),true,(348521/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 76, 11],⟨areaIndex (3,5,9),true,(292359/1000000)⟩⟩, .regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(12417/40000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12417/40000)⟩, ⟨areaIndex (3,5,9),true,(292359/1000000)⟩, ⟨areaIndex (2,4,9),true,(348521/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(85091/250000)⟩, ⟨areaIndex (3,4,7),false,(16119/25000)⟩, ⟨areaIndex (1,5,9),true,(483857/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12417/40000)⟩, ⟨areaIndex (0,3,4),true,(377469/1000000)⟩, ⟨areaIndex (0,2,3),true,(47513/125000)⟩,
   ⟨areaIndex (5,7,9),true,(150143/1000000)⟩, ⟨areaIndex (4,7,9),true,(162521/1000000)⟩, ⟨areaIndex (0,4,8),true,(191469/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[72, 90, 99, 27, 7, 96, 81],⟨areaIndex (3,4,7),true,(89453/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[72, 85, 100, 108, 103, 18, 79],⟨areaIndex (3,7,8),true,(96617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[72, 84, 13, 104, 10, 28],⟨areaIndex (2,3,8),true,(120749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[72, 83, 33, 105, 30, 97, 35],⟨areaIndex (1,7,8),true,(111053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[73, 84, 34, 106, 28, 24, 9],⟨areaIndex (1,8,9),true,(32213/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[73, 17, 99, 103, 118, 113, 12],⟨areaIndex (0,4,7),true,(40363/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[35, 91, 2, 104, 26, 94, 84],⟨areaIndex (3,7,9),true,(122987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[69, 6, 94, 19, 7, 102, 98],⟨areaIndex (1,5,7),true,(244659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[70, 90, 11, 5, 24, 29, 109],⟨areaIndex (0,5,8),true,(210119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[71, 91, 12, 6, 77, 76],⟨areaIndex (1,2,8),false,(659867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[70, 20, 94, 97, 124, 123, 34],⟨areaIndex (0,1,7),true,(7427/62500)⟩⟩, .regular ⟨.polynomial 20,[96, 9],⟨areaIndex (2,3,4),true,(696467/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(696467/1000000)⟩, ⟨areaIndex (0,1,7),true,(7427/62500)⟩, ⟨areaIndex (1,2,8),false,(659867/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(210119/1000000)⟩, ⟨areaIndex (1,5,7),true,(244659/1000000)⟩, ⟨areaIndex (3,7,9),true,(122987/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(40363/250000)⟩, ⟨areaIndex (1,8,9),true,(32213/100000)⟩, ⟨areaIndex (1,7,8),true,(111053/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(120749/1000000)⟩, ⟨areaIndex (3,7,8),true,(96617/1000000)⟩, ⟨areaIndex (3,4,7),true,(89453/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[97, 10],⟨areaIndex (2,3,5),true,(696467/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 112, 103],⟨areaIndex (0,1,9),true,(4763/15625)⟩⟩,
   .regular ⟨.polynomial 25,[116, 5, 94],⟨areaIndex (0,3,5),true,(396119/1000000)⟩⟩, .regular ⟨.polynomial 26,[109, 105, 8],⟨areaIndex (1,3,9),true,(308987/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[129, 0, 2, 112, 79],⟨areaIndex (0,1,3),true,(139033/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 99, 119, 113, 87],⟨areaIndex (1,3,8),true,(55363/500000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 16, 30, 100, 22],⟨areaIndex (2,3,8),true,(15289/125000)⟩⟩, .regular ⟨.polynomial 28,[131, 6, 4, 19, 84],⟨areaIndex (0,2,5),true,(237/1250)⟩⟩,
   .regular ⟨.polynomial 7,[116, 119, 101, 9, 4, 14, 83],⟨areaIndex (0,3,7),true,(41637/250000)⟩⟩, .regular ⟨.polynomial 8,[108, 3, 106, 117, 24, 115, 89],⟨areaIndex (4,7,8),true,(155411/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[118, 107, 104, 120, 4, 109, 59],⟨areaIndex (2,3,7),true,(124463/1000000)⟩⟩, .regular ⟨.polynomial 35,[131, 24, 25, 8, 128, 106, 63],⟨areaIndex (0,4,9),true,(65351/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(65351/250000)⟩, ⟨areaIndex (2,3,7),true,(124463/1000000)⟩, ⟨areaIndex (4,7,8),true,(155411/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(41637/250000)⟩, ⟨areaIndex (0,2,5),true,(237/1250)⟩, ⟨areaIndex (2,3,8),true,(15289/125000)⟩,
   ⟨areaIndex (1,3,8),true,(55363/500000)⟩, ⟨areaIndex (0,1,3),true,(139033/500000)⟩, ⟨areaIndex (1,3,9),true,(308987/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(396119/1000000)⟩, ⟨areaIndex (0,1,9),true,(4763/15625)⟩, ⟨areaIndex (2,3,5),true,(696467/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 36,[32, 101, 9, 27, 4, 106, 64],⟨areaIndex (0,4,8),true,(25883/125000)⟩⟩, .regular ⟨.polynomial 12,[121, 124, 32, 115, 138, 18, 99],⟨areaIndex (4,7,9),true,(2632/15625)⟩⟩,
   .regular ⟨.polynomial 30,[121, 125, 11, 116, 138, 19, 100],⟨areaIndex (5,7,9),true,(154643/1000000)⟩⟩, .regular ⟨.polynomial 37,[110, 22, 118, 105, 122, 102, 93],⟨areaIndex (5,8,9),true,(53771/500000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 7, 5],⟨areaIndex (0,2,3),true,(384011/1000000)⟩⟩, .regular ⟨.polynomial 31,[131, 4, 111],⟨areaIndex (0,3,4),true,(49133/125000)⟩⟩,
   .regular ⟨.polynomial 15,[128, 124, 7],⟨areaIndex (1,2,3),true,(310463/1000000)⟩⟩, .regular ⟨.polynomial 32,[23, 121, 4],⟨areaIndex (1,5,9),true,(246151/500000)⟩⟩,
   .regular ⟨.polynomial 16,[94, 9, 119],⟨areaIndex (3,4,7),false,(322361/500000)⟩⟩, .regular ⟨.polynomial 17,[120, 118, 11],⟨areaIndex (2,4,8),true,(341411/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[121, 118, 8],⟨areaIndex (2,4,9),true,(22153/62500)⟩⟩, .regular ⟨.polynomial 34,[115, 113, 7],⟨areaIndex (3,5,9),true,(146771/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(146771/500000)⟩, ⟨areaIndex (2,4,9),true,(22153/62500)⟩, ⟨areaIndex (2,4,8),true,(341411/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(322361/500000)⟩, ⟨areaIndex (1,5,9),true,(246151/500000)⟩, ⟨areaIndex (1,2,3),true,(310463/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(49133/125000)⟩, ⟨areaIndex (0,2,3),true,(384011/1000000)⟩, ⟨areaIndex (5,8,9),true,(53771/500000)⟩,
   ⟨areaIndex (5,7,9),true,(154643/1000000)⟩, ⟨areaIndex (4,7,9),true,(2632/15625)⟩, ⟨areaIndex (0,4,8),true,(25883/125000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(310463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[109, 127, 136, 26, 7, 133, 118],⟨areaIndex (3,4,7),true,(360139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[109, 122, 137, 145, 140, 19, 116],⟨areaIndex (3,7,8),true,(96927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[108, 119, 30, 141, 28, 133, 31],⟨areaIndex (1,7,8),true,(55877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[109, 120, 31, 142, 26, 24, 8],⟨areaIndex (1,8,9),true,(325633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[31, 126, 1, 139, 25, 129, 119],⟨areaIndex (3,7,9),true,(1543/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[106, 0, 132, 136, 155, 12, 18],⟨areaIndex (0,4,7),true,(164231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[105, 5, 130, 20, 6, 138, 134],⟨areaIndex (1,5,7),true,(245227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[106, 126, 10, 25, 24, 29, 145],⟨areaIndex (0,5,8),true,(4469/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[107, 127, 11, 26, 113, 112],⟨areaIndex (1,2,8),false,(82471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[106, 20, 130, 133, 160, 159, 32],⟨areaIndex (0,1,7),true,(59573/500000)⟩⟩, .regular ⟨.polynomial 20,[132, 8],⟨areaIndex (2,3,4),true,(696777/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(696777/1000000)⟩, ⟨areaIndex (0,1,7),true,(59573/500000)⟩, ⟨areaIndex (1,2,8),false,(82471/125000)⟩,
   ⟨areaIndex (0,5,8),true,(4469/20000)⟩, ⟨areaIndex (1,5,7),true,(245227/1000000)⟩, ⟨areaIndex (0,4,7),true,(164231/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(1543/12500)⟩, ⟨areaIndex (1,8,9),true,(325633/1000000)⟩, ⟨areaIndex (1,7,8),true,(55877/500000)⟩,
   ⟨areaIndex (3,7,8),true,(96927/1000000)⟩, ⟨areaIndex (3,4,7),true,(360139/1000000)⟩, ⟨areaIndex (1,2,5),true,(310463/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 21,[133, 9],⟨areaIndex (2,3,5),true,(696777/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 148, 139],⟨areaIndex (0,1,9),true,(152573/500000)⟩⟩,
   .regular ⟨.polynomial 25,[152, 5, 130],⟨areaIndex (0,3,5),true,(8189/20000)⟩⟩, .regular ⟨.polynomial 26,[145, 141, 9],⟨areaIndex (1,3,9),true,(967/3125)⟩⟩,
   .regular ⟨.polynomial 2,[165, 0, 2, 148, 115],⟨areaIndex (0,1,3),true,(278369/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 135, 155, 149, 123],⟨areaIndex (1,3,8),true,(2769/25000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 15, 31, 136, 21],⟨areaIndex (2,3,8),true,(61353/500000)⟩⟩, .regular ⟨.polynomial 28,[167, 6, 4, 18, 120],⟨areaIndex (0,2,5),true,(6057/31250)⟩⟩,
   .regular ⟨.polynomial 7,[152, 155, 137, 9, 4, 13, 119],⟨areaIndex (0,3,7),true,(167689/1000000)⟩⟩, .regular ⟨.polynomial 8,[144, 3, 142, 153, 23, 151, 125],⟨areaIndex (4,7,8),true,(38889/250000)⟩⟩,
   .regular ⟨.polynomial 10,[154, 143, 140, 156, 4, 145, 95],⟨areaIndex (2,3,7),true,(31117/250000)⟩⟩, .regular ⟨.polynomial 35,[167, 23, 24, 8, 164, 142, 99],⟨areaIndex (0,4,9),true,(269529/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(269529/1000000)⟩, ⟨areaIndex (2,3,7),true,(31117/250000)⟩, ⟨areaIndex (4,7,8),true,(38889/250000)⟩,
   ⟨areaIndex (0,3,7),true,(167689/1000000)⟩, ⟨areaIndex (0,2,5),true,(6057/31250)⟩, ⟨areaIndex (2,3,8),true,(61353/500000)⟩,
   ⟨areaIndex (1,3,8),true,(2769/25000)⟩, ⟨areaIndex (0,1,3),true,(278369/1000000)⟩, ⟨areaIndex (1,3,9),true,(967/3125)⟩,
   ⟨areaIndex (0,3,5),true,(8189/20000)⟩, ⟨areaIndex (0,1,9),true,(152573/500000)⟩, ⟨areaIndex (2,3,5),true,(696777/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[31, 137, 9, 26, 4, 142, 100],⟨areaIndex (0,4,8),true,(213373/1000000)⟩⟩, .regular ⟨.polynomial 12,[157, 160, 31, 151, 174, 19, 135],⟨areaIndex (4,7,9),true,(85331/500000)⟩⟩,
   .regular ⟨.polynomial 30,[157, 161, 11, 152, 174, 20, 136],⟨areaIndex (5,7,9),true,(156537/1000000)⟩⟩, .regular ⟨.polynomial 37,[146, 22, 154, 141, 158, 138, 129],⟨areaIndex (5,8,9),true,(53953/500000)⟩⟩,
   .regular ⟨.polynomial 13,[171, 7, 5],⟨areaIndex (0,2,3),true,(385157/1000000)⟩⟩, .regular ⟨.polynomial 31,[167, 4, 147],⟨areaIndex (0,3,4),true,(399373/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[164, 160, 7],⟨areaIndex (1,2,3),true,(77617/250000)⟩⟩, .regular ⟨.polynomial 32,[23, 157, 4],⟨areaIndex (1,5,9),true,(123691/250000)⟩⟩,
   .regular ⟨.polynomial 16,[130, 9, 155],⟨areaIndex (3,4,7),false,(644717/1000000)⟩⟩, .regular ⟨.polynomial 17,[156, 154, 11],⟨areaIndex (2,4,8),true,(85389/250000)⟩⟩,
   .regular ⟨.polynomial 33,[157, 154, 8],⟨areaIndex (2,4,9),true,(178331/500000)⟩⟩, .regular ⟨.polynomial 34,[151, 149, 7],⟨areaIndex (3,5,9),true,(146953/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(146953/500000)⟩, ⟨areaIndex (2,4,9),true,(178331/500000)⟩, ⟨areaIndex (2,4,8),true,(85389/250000)⟩,
   ⟨areaIndex (3,4,7),false,(644717/1000000)⟩, ⟨areaIndex (1,5,9),true,(123691/250000)⟩, ⟨areaIndex (1,2,3),true,(77617/250000)⟩,
   ⟨areaIndex (0,3,4),true,(399373/1000000)⟩, ⟨areaIndex (0,2,3),true,(385157/1000000)⟩, ⟨areaIndex (5,8,9),true,(53953/500000)⟩,
   ⟨areaIndex (5,7,9),true,(156537/1000000)⟩, ⟨areaIndex (4,7,9),true,(85331/500000)⟩, ⟨areaIndex (0,4,8),true,(213373/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 18,[5],⟨areaIndex (1,2,5),true,(77617/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[145, 163, 172, 26, 7, 169, 154],⟨areaIndex (3,4,7),true,(361081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[145, 158, 173, 181, 176, 19, 152],⟨areaIndex (3,7,8),true,(4849/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[144, 155, 30, 177, 28, 169, 31],⟨areaIndex (1,7,8),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[145, 156, 31, 178, 26, 24, 8],⟨areaIndex (1,8,9),true,(5098/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[31, 162, 1, 175, 25, 165, 155],⟨areaIndex (3,7,9),true,(123509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[142, 0, 168, 172, 191, 12, 18],⟨areaIndex (0,4,7),true,(83069/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[141, 5, 166, 20, 6, 174, 170],⟨areaIndex (1,5,7),true,(245453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[142, 162, 10, 25, 24, 29, 181],⟨areaIndex (0,5,8),true,(229237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[143, 163, 11, 26, 149, 148],⟨areaIndex (1,2,8),false,(329877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[142, 20, 166, 169, 196, 195, 32],⟨areaIndex (0,1,7),true,(119183/1000000)⟩⟩, .regular ⟨.polynomial 20,[168, 8],⟨areaIndex (2,3,4),true,(69683/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(69683/100000)⟩, ⟨areaIndex (0,1,7),true,(119183/1000000)⟩, ⟨areaIndex (1,2,8),false,(329877/500000)⟩,
   ⟨areaIndex (0,5,8),true,(229237/1000000)⟩, ⟨areaIndex (1,5,7),true,(245453/1000000)⟩, ⟨areaIndex (0,4,7),true,(83069/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123509/1000000)⟩, ⟨areaIndex (1,8,9),true,(5098/15625)⟩, ⟨areaIndex (1,7,8),true,(111847/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(4849/50000)⟩, ⟨areaIndex (3,4,7),true,(361081/1000000)⟩, ⟨areaIndex (1,2,5),true,(77617/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 21,[169, 9],⟨areaIndex (2,3,5),true,(69683/100000)⟩⟩, .regular ⟨.polynomial 22,[2, 184, 175],⟨areaIndex (0,1,9),true,(305183/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[188, 5, 166],⟨areaIndex (0,3,5),true,(415237/1000000)⟩⟩, .regular ⟨.polynomial 26,[181, 177, 9],⟨areaIndex (1,3,9),true,(309509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[201, 0, 2, 184, 151],⟨areaIndex (0,1,3),true,(139203/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 171, 191, 185, 159],⟨areaIndex (1,3,8),true,(27691/250000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 15, 31, 172, 21],⟨areaIndex (2,3,8),true,(122773/1000000)⟩⟩, .regular ⟨.polynomial 28,[203, 6, 4, 18, 156],⟨areaIndex (0,2,5),true,(97823/500000)⟩⟩,
   .regular ⟨.polynomial 7,[188, 191, 173, 9, 4, 13, 155],⟨areaIndex (0,3,7),true,(168373/1000000)⟩⟩, .regular ⟨.polynomial 8,[180, 3, 178, 189, 23, 187, 161],⟨areaIndex (4,7,8),true,(19447/125000)⟩⟩,
   .regular ⟨.polynomial 35,[202, 22, 23, 7, 199, 177, 134],⟨areaIndex (0,4,9),true,(34113/125000)⟩⟩, .regular ⟨.polynomial 36,[30, 172, 8, 25, 3, 177, 135],⟨areaIndex (0,4,8),true,(107961/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(107961/500000)⟩, ⟨areaIndex (0,4,9),true,(34113/125000)⟩, ⟨areaIndex (4,7,8),true,(19447/125000)⟩,
   ⟨areaIndex (0,3,7),true,(168373/1000000)⟩, ⟨areaIndex (0,2,5),true,(97823/500000)⟩, ⟨areaIndex (2,3,8),true,(122773/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27691/250000)⟩, ⟨areaIndex (0,1,3),true,(139203/500000)⟩, ⟨areaIndex (1,3,9),true,(309509/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(415237/1000000)⟩, ⟨areaIndex (0,1,9),true,(305183/1000000)⟩, ⟨areaIndex (2,3,5),true,(69683/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 12,[192, 195, 30, 186, 209, 18, 170],⟨areaIndex (4,7,9),true,(171539/1000000)⟩⟩, .regular ⟨.polynomial 30,[192, 196, 10, 187, 209, 19, 171],⟨areaIndex (5,7,9),true,(78671/500000)⟩⟩,
   .regular ⟨.polynomial 37,[181, 21, 189, 176, 193, 173, 164],⟨areaIndex (5,8,9),true,(26993/250000)⟩⟩, .regular ⟨.polynomial 13,[206, 6, 40],⟨areaIndex (0,2,3),true,(385841/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[202, 4, 182],⟨areaIndex (0,3,4),true,(200961/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 191, 3],⟨areaIndex (1,5,9),true,(99159/200000)⟩⟩,
   .regular ⟨.polynomial 17,[189, 187, 8],⟨areaIndex (2,4,8),true,(42697/125000)⟩⟩, .regular ⟨.polynomial 33,[190, 187, 6],⟨areaIndex (2,4,9),true,(357539/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[184, 182, 5],⟨areaIndex (3,5,9),true,(73493/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[177, 195, 204, 22, 4, 201, 186],⟨areaIndex (3,4,7),true,(361461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[177, 190, 205, 213, 208, 15, 184],⟨areaIndex (3,7,8),true,(96989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[176, 187, 26, 209, 24, 201, 27],⟨areaIndex (1,7,8),true,(179/1600)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(179/1600)⟩, ⟨areaIndex (3,7,8),true,(96989/1000000)⟩, ⟨areaIndex (3,4,7),true,(361461/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(73493/250000)⟩, ⟨areaIndex (2,4,9),true,(357539/1000000)⟩, ⟨areaIndex (2,4,8),true,(42697/125000)⟩,
   ⟨areaIndex (1,5,9),true,(99159/200000)⟩, ⟨areaIndex (0,3,4),true,(200961/500000)⟩, ⟨areaIndex (0,2,3),true,(385841/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(26993/250000)⟩, ⟨areaIndex (5,7,9),true,(78671/500000)⟩, ⟨areaIndex (4,7,9),true,(171539/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[177, 188, 27, 210, 22, 20, 6],⟨areaIndex (1,8,9),true,(6529/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[27, 194, 1, 207, 21, 197, 187],⟨areaIndex (3,7,9),true,(123519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[174, 0, 200, 204, 223, 9, 15],⟨areaIndex (0,4,7),true,(166921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[173, 5, 198, 52, 38, 206, 202],⟨areaIndex (1,5,7),true,(30693/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[174, 194, 9, 21, 20, 25, 213],⟨areaIndex (0,5,8),true,(115867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[175, 195, 10, 22, 181, 180],⟨areaIndex (1,2,8),false,(82469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[174, 17, 198, 201, 228, 227, 28],⟨areaIndex (0,1,7),true,(119187/1000000)⟩⟩, .regular ⟨.polynomial 20,[200, 8],⟨areaIndex (2,3,4),true,(696839/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[201, 9],⟨areaIndex (2,3,5),true,(696839/1000000)⟩⟩, .regular ⟨.polynomial 22,[2, 216, 207],⟨areaIndex (0,1,9),true,(305187/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[220, 5, 198],⟨areaIndex (0,3,5),true,(208867/500000)⟩⟩, .regular ⟨.polynomial 26,[213, 209, 9],⟨areaIndex (1,3,9),true,(309519/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(309519/1000000)⟩, ⟨areaIndex (0,3,5),true,(208867/500000)⟩, ⟨areaIndex (0,1,9),true,(305187/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(696839/1000000)⟩, ⟨areaIndex (2,3,4),true,(696839/1000000)⟩, ⟨areaIndex (0,1,7),true,(119187/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(82469/125000)⟩, ⟨areaIndex (0,5,8),true,(115867/500000)⟩, ⟨areaIndex (1,5,7),true,(30693/125000)⟩,
   ⟨areaIndex (0,4,7),true,(166921/1000000)⟩, ⟨areaIndex (3,7,9),true,(123519/1000000)⟩, ⟨areaIndex (1,8,9),true,(6529/20000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 2,[233, 0, 2, 216, 183],⟨areaIndex (0,1,3),true,(278411/1000000)⟩⟩, .regular ⟨.polynomial 3,[0, 203, 223, 217, 191],⟨areaIndex (1,3,8),true,(22153/200000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 15, 63, 204, 53],⟨areaIndex (2,3,8),true,(3837/31250)⟩⟩, .regular ⟨.polynomial 28,[235, 6, 4, 50, 188],⟨areaIndex (0,2,5),true,(196429/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[220, 223, 205, 9, 4, 13, 187],⟨areaIndex (0,3,7),true,(168647/1000000)⟩⟩, .regular ⟨.polynomial 8,[212, 3, 210, 221, 22, 219, 193],⟨areaIndex (4,7,8),true,(155579/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[234, 21, 22, 7, 231, 209, 166],⟨areaIndex (0,4,9),true,(68577/250000)⟩⟩, .regular ⟨.polynomial 36,[27, 204, 8, 24, 3, 209, 167],⟨areaIndex (0,4,8),true,(108511/500000)⟩⟩,
   .regular ⟨.polynomial 12,[224, 227, 27, 218, 241, 18, 202],⟨areaIndex (4,7,9),true,(171891/1000000)⟩⟩, .regular ⟨.polynomial 30,[224, 228, 10, 219, 241, 19, 203],⟨areaIndex (5,7,9),true,(78843/500000)⟩⟩,
   .regular ⟨.polynomial 37,[213, 21, 221, 208, 225, 205, 196],⟨areaIndex (5,8,9),true,(107991/1000000)⟩⟩, .regular ⟨.polynomial 13,[238, 6, 72],⟨areaIndex (0,2,3),true,(77223/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(77223/200000)⟩, ⟨areaIndex (5,8,9),true,(107991/1000000)⟩, ⟨areaIndex (5,7,9),true,(78843/500000)⟩,
   ⟨areaIndex (4,7,9),true,(171891/1000000)⟩, ⟨areaIndex (0,4,8),true,(108511/500000)⟩, ⟨areaIndex (0,4,9),true,(68577/250000)⟩,
   ⟨areaIndex (4,7,8),true,(155579/1000000)⟩, ⟨areaIndex (0,3,7),true,(168647/1000000)⟩, ⟨areaIndex (0,2,5),true,(196429/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(3837/31250)⟩, ⟨areaIndex (1,3,8),true,(22153/200000)⟩, ⟨areaIndex (0,1,3),true,(278411/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[234, 4, 214],⟨areaIndex (0,3,4),true,(201511/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 223, 3],⟨areaIndex (1,5,9),true,(49623/100000)⟩⟩,
   .regular ⟨.polynomial 17,[221, 219, 8],⟨areaIndex (2,4,8),true,(341579/1000000)⟩⟩, .regular ⟨.polynomial 33,[222, 219, 6],⟨areaIndex (2,4,9),true,(357891/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[216, 214, 5],⟨areaIndex (3,5,9),true,(293991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[209, 227, 236, 22, 4, 233, 218],⟨areaIndex (3,4,7),true,(2893/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[209, 222, 237, 245, 240, 15, 216],⟨areaIndex (3,7,8),true,(96991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[208, 219, 26, 241, 24, 233, 27],⟨areaIndex (1,7,8),true,(22377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[209, 220, 27, 242, 22, 20, 6],⟨areaIndex (1,8,9),true,(163257/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[27, 226, 1, 239, 21, 229, 219],⟨areaIndex (3,7,9),true,(386/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[206, 0, 232, 236, 255, 9, 15],⟨areaIndex (0,4,7),true,(167251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[205, 5, 230, 84, 70, 238, 234],⟨areaIndex (1,5,7),true,(122791/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(122791/500000)⟩, ⟨areaIndex (0,4,7),true,(167251/1000000)⟩, ⟨areaIndex (3,7,9),true,(386/3125)⟩,
   ⟨areaIndex (1,8,9),true,(163257/500000)⟩, ⟨areaIndex (1,7,8),true,(22377/200000)⟩, ⟨areaIndex (3,7,8),true,(96991/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2893/8000)⟩, ⟨areaIndex (3,5,9),true,(293991/1000000)⟩, ⟨areaIndex (2,4,9),true,(357891/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(341579/1000000)⟩, ⟨areaIndex (1,5,9),true,(49623/100000)⟩, ⟨areaIndex (0,3,4),true,(201511/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[206, 226, 9, 21, 20, 25, 245],⟨areaIndex (0,5,8),true,(232809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[76, 19, 6, 227, 29, 86],⟨areaIndex (2,3,8),true,(61393/500000)⟩⟩,
   .regular ⟨.polynomial 20,[231, 7],⟨areaIndex (2,3,4),true,(696841/1000000)⟩⟩, .regular ⟨.polynomial 21,[232, 8],⟨areaIndex (2,3,5),true,(696841/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[250, 3, 228],⟨areaIndex (0,3,5),true,(418809/1000000)⟩⟩, .regular ⟨.polynomial 26,[243, 239, 7],⟨areaIndex (1,3,9),true,(3869/12500)⟩⟩,
   .regular ⟨.polynomial 28,[262, 2, 1, 77, 215],⟨areaIndex (0,2,5),true,(196767/1000000)⟩⟩, .regular ⟨.polynomial 7,[247, 250, 232, 36, 1, 8, 214],⟨areaIndex (0,3,7),true,(84381/500000)⟩⟩,
   .regular ⟨.polynomial 35,[260, 15, 16, 3, 257, 235, 192],⟨areaIndex (0,4,9),true,(2749/10000)⟩⟩, .regular ⟨.polynomial 36,[21, 230, 4, 18, 2, 235, 193],⟨areaIndex (0,4,8),true,(217491/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[250, 253, 21, 244, 267, 12, 228],⟨areaIndex (4,7,9),true,(86021/500000)⟩⟩, .regular ⟨.polynomial 37,[238, 14, 246, 233, 250, 230, 221],⟨areaIndex (5,8,9),true,(53999/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(53999/500000)⟩, ⟨areaIndex (4,7,9),true,(86021/500000)⟩, ⟨areaIndex (0,4,8),true,(217491/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(2749/10000)⟩, ⟨areaIndex (0,3,7),true,(84381/500000)⟩, ⟨areaIndex (0,2,5),true,(196767/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3869/12500)⟩, ⟨areaIndex (0,3,5),true,(418809/1000000)⟩, ⟨areaIndex (2,3,5),true,(696841/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(696841/1000000)⟩, ⟨areaIndex (2,3,8),true,(61393/500000)⟩, ⟨areaIndex (0,5,8),true,(232809/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 13,[263, 4, 97],⟨areaIndex (0,2,3),true,(38623/100000)⟩⟩, .regular ⟨.polynomial 31,[259, 3, 239],⟨areaIndex (0,3,4),true,(403491/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[245, 242, 3],⟨areaIndex (2,4,9),true,(179021/500000)⟩⟩, .regular ⟨.polynomial 34,[239, 237, 3],⟨areaIndex (3,5,9),true,(146999/500000)⟩⟩,
   .regular ⟨.polynomial 19,[12],⟨areaIndex (3,4,5),false,(303159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[230, 241, 16, 263, 46, 255, 17],⟨areaIndex (1,7,8),true,(111889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[48, 247, 0, 260, 12, 250, 240],⟨areaIndex (3,7,9),true,(123521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[227, 0, 253, 257, 276, 5, 10],⟨areaIndex (0,4,7),true,(5231/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[226, 246, 29, 18, 13, 15, 265],⟨areaIndex (0,5,8),true,(233271/1000000)⟩⟩, .regular ⟨.polynomial 25,[267, 0, 245],⟨areaIndex (0,3,5),true,(419271/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[260, 256, 3],⟨areaIndex (1,3,9),true,(309521/1000000)⟩⟩, .regular ⟨.polynomial 28,[279, 19, 1, 94, 232],⟨areaIndex (0,2,5),true,(12307/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(12307/62500)⟩, ⟨areaIndex (1,3,9),true,(309521/1000000)⟩, ⟨areaIndex (0,3,5),true,(419271/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(233271/1000000)⟩, ⟨areaIndex (0,4,7),true,(5231/31250)⟩, ⟨areaIndex (3,7,9),true,(123521/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(111889/1000000)⟩, ⟨areaIndex (3,4,5),false,(303159/1000000)⟩, ⟨areaIndex (3,5,9),true,(146999/500000)⟩,
   ⟨areaIndex (2,4,9),true,(179021/500000)⟩, ⟨areaIndex (0,3,4),true,(403491/1000000)⟩, ⟨areaIndex (0,2,3),true,(38623/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 7,[264, 267, 249, 53, 1, 4, 231],⟨areaIndex (0,3,7),true,(168811/1000000)⟩⟩, .regular ⟨.polynomial 35,[277, 9, 10, 3, 274, 252, 209],⟨areaIndex (0,4,9),true,(137577/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 247, 4, 35, 2, 252, 210],⟨areaIndex (0,4,8),true,(217691/1000000)⟩⟩, .regular ⟨.polynomial 13,[278, 2, 112],⟨areaIndex (0,2,3),true,(386279/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[274, 1, 254],⟨areaIndex (0,3,4),true,(403691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[245, 263, 272, 58, 0, 269, 254],⟨areaIndex (3,4,7),true,(14469/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[238, 11, 264, 268, 287, 1, 4],⟨areaIndex (0,4,7),true,(41863/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[237, 1, 262, 116, 102, 270, 266],⟨areaIndex (1,5,7),true,(122803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[238, 258, 41, 30, 8, 10, 277],⟨areaIndex (0,5,8),true,(23347/100000)⟩⟩, .regular ⟨.polynomial 25,[279, 0, 257],⟨areaIndex (0,3,5),true,(41947/100000)⟩⟩,
   .regular ⟨.polynomial 28,[290, 30, 0, 105, 243],⟨areaIndex (0,2,5),true,(98487/500000)⟩⟩, .regular ⟨.polynomial 7,[275, 278, 260, 64, 12, 4, 242],⟨areaIndex (0,3,7),true,(168831/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(168831/1000000)⟩, ⟨areaIndex (0,2,5),true,(98487/500000)⟩, ⟨areaIndex (0,3,5),true,(41947/100000)⟩,
   ⟨areaIndex (0,5,8),true,(23347/100000)⟩, ⟨areaIndex (1,5,7),true,(122803/500000)⟩, ⟨areaIndex (0,4,7),true,(41863/250000)⟩,
   ⟨areaIndex (3,4,7),true,(14469/40000)⟩, ⟨areaIndex (0,3,4),true,(403691/1000000)⟩, ⟨areaIndex (0,2,3),true,(386279/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(217691/1000000)⟩, ⟨areaIndex (0,4,9),true,(137577/500000)⟩, ⟨areaIndex (0,3,7),true,(168811/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 36,[8, 257, 2, 45, 1, 262, 220],⟨areaIndex (0,4,8),true,(108889/500000)⟩⟩, .regular ⟨.polynomial 13,[288, 1, 122],⟨areaIndex (0,2,3),true,(386299/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[284, 1, 264],⟨areaIndex (0,3,4),true,(201889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[252, 263, 6, 285, 68, 277, 7],⟨areaIndex (1,7,8),true,(27973/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[246, 266, 49, 38, 5, 6, 285],⟨areaIndex (0,5,8),true,(46711/200000)⟩⟩, .regular ⟨.polynomial 25,[287, 0, 265],⟨areaIndex (0,3,5),true,(83911/200000)⟩⟩,
   .regular ⟨.polynomial 38,[284, 2, 271],⟨areaIndex (1,2,8),true,(74473/250000)⟩⟩, .regular ⟨.polynomial 39,[66, 268, 4, 20, 253],⟨areaIndex (0,3,9),true,(45321/200000)⟩⟩,
   .regular ⟨.polynomial 28,[300, 40, 2, 115, 253],⟨areaIndex (0,2,5),true,(197001/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 266, 3, 54, 0, 271, 229],⟨areaIndex (0,4,8),true,(108907/500000)⟩⟩,
   .regular ⟨.polynomial 12,[286, 289, 7, 280, 303, 27, 264],⟨areaIndex (4,7,9),true,(86073/500000)⟩⟩, .regular ⟨.polynomial 31,[293, 1, 273],⟨areaIndex (0,3,4),true,(201907/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(201907/500000)⟩, ⟨areaIndex (4,7,9),true,(86073/500000)⟩, ⟨areaIndex (0,4,8),true,(108907/500000)⟩,
   ⟨areaIndex (0,2,5),true,(197001/1000000)⟩, ⟨areaIndex (0,3,9),true,(45321/200000)⟩, ⟨areaIndex (1,2,8),true,(74473/250000)⟩,
   ⟨areaIndex (0,3,5),true,(83911/200000)⟩, ⟨areaIndex (0,5,8),true,(46711/200000)⟩, ⟨areaIndex (1,7,8),true,(27973/250000)⟩,
   ⟨areaIndex (0,3,4),true,(201889/500000)⟩, ⟨areaIndex (0,2,3),true,(386299/1000000)⟩, ⟨areaIndex (0,4,8),true,(108889/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[279, 276, 1],⟨areaIndex (2,4,9),true,(179073/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[265, 283, 292, 78, 1, 289, 274],⟨areaIndex (3,4,7),true,(22609/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[264, 276, 4, 296, 299, 282, 1],⟨areaIndex (2,8,9),true,(71813/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(71813/500000)⟩, ⟨areaIndex (3,4,7),true,(22609/62500)⟩, ⟨areaIndex (2,4,9),true,(179073/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(305187/1000000)⟩, ⟨areaIndex (0,3,5),true,(83911/200000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(45321/200000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(77617/250000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(74473/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(309521/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(696841/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(31117/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(341579/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(71813/500000)⟩,
   ⟨areaIndex (3,4,5),false,(303159/1000000)⟩, ⟨areaIndex (3,4,7),true,(22609/62500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppmmStage0
