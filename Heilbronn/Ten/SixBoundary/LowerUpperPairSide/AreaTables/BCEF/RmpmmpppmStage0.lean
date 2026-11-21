module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (5,7,9) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(99826484101/125000000000)⟩, ⟨areaIndex (2,3,5),false,(958049653/1000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩,
   ⟨areaIndex (1,4,5),false,(291353/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(280456902717/500000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(217133223439/250000000000)⟩, ⟨areaIndex (0,1,4),false,(291353/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,8),true,(63917758137/250000000000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩, ⟨areaIndex (1,3,4),true,(708647/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(79863/500000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(137926647759/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(80797096929/250000000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩, ⟨areaIndex (0,2,3),true,(169588353821/500000000000)⟩, ⟨areaIndex (0,1,8),true,(47300152209/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (291353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (280456902717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (217133223439/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (63917758137/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (79863/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (47300152209/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 7 2 3 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 8 2 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 2 4 7 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 7 0 2 3 4

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 3 4 5 8 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 3 5 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 4 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 3 5 0 2 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[(1,2,5),(1,4,5)]), ((-110889/40000),[(1,2,5)]), ((110889/40000),[(1,2,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 2)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,2,3) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 1) (W 2) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((833/1000) : ℝ)^2 ≤ sarea (W 2) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (833/1000))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,2,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,2,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,4) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,8) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,5,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 2 4 1 3 7 9

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 4 7 1 2 3 5

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 4 8 0 2 3 5

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 8 9 2 3 4 5

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,4,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,3,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,8) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 7 9 0 1 2 3

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (0,2,7,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,7,8)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (1,2,3) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 5 0 2 3 4

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (1,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 32, 18],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩, .regular ⟨.polynomial 1,[56, 42, 53, 49, 11],⟨areaIndex (0,2,5),true,(109487/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 28, 38, 30, 9],⟨areaIndex (2,4,9),true,(75101/250000)⟩⟩, .regular ⟨.polynomial 3,[57, 21, 45, 38, 11],⟨areaIndex (1,3,8),true,(98739/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 22, 46, 32, 12],⟨areaIndex (2,3,8),true,(5797/50000)⟩⟩, .regular ⟨.polynomial 5,[54, 22, 49, 31, 7],⟨areaIndex (0,3,9),true,(144617/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 25, 47, 34, 14],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩, .regular ⟨.polynomial 7,[55, 25, 51, 31, 9],⟨areaIndex (0,4,8),true,(131549/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 26, 43, 32, 10],⟨areaIndex (1,4,8),true,(15409/62500)⟩⟩, .regular ⟨.polynomial 9,[37, 48, 26, 56, 35, 49, 9],⟨areaIndex (0,3,7),true,(129369/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 56, 7, 52, 36, 2, 12],⟨areaIndex (0,8,9),true,(34219/250000)⟩⟩, .regular ⟨.polynomial 11,[36, 7, 32, 46, 35, 44, 18],⟨areaIndex (4,7,8),true,(145581/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(145581/1000000)⟩, ⟨areaIndex (0,8,9),true,(34219/250000)⟩, ⟨areaIndex (0,3,7),true,(129369/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(15409/62500)⟩, ⟨areaIndex (0,4,8),true,(131549/1000000)⟩, ⟨areaIndex (2,4,5),true,(105933/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(144617/1000000)⟩, ⟨areaIndex (2,3,8),true,(5797/50000)⟩, ⟨areaIndex (1,3,8),true,(98739/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(75101/250000)⟩, ⟨areaIndex (0,2,5),true,(109487/1000000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 8, 33, 46, 34, 45, 19],⟨areaIndex (5,7,8),true,(131869/1000000)⟩⟩, .regular ⟨.polynomial 13,[41, 64, 57, 50, 61, 46, 22],⟨areaIndex (1,4,7),true,(135687/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 43, 31, 51, 40, 0, 14],⟨areaIndex (1,3,7),true,(32277/250000)⟩⟩, .regular ⟨.polynomial 15,[28, 41, 26, 42, 27, 10, 17],⟨areaIndex (5,8,9),true,(24349/250000)⟩⟩,
   .regular ⟨.polynomial 16,[59, 40, 32, 64, 58, 9, 18],⟨areaIndex (0,5,8),true,(128677/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 38, 35, 54, 13, 42, 16],⟨areaIndex (2,3,7),true,(5911/50000)⟩⟩,
   .regular ⟨.polynomial 18,[66, 34, 42, 61, 64, 37, 19],⟨areaIndex (0,4,8),true,(132601/1000000)⟩⟩, .regular ⟨.polynomial 19,[47, 48, 54, 39, 57, 34, 26],⟨areaIndex (4,7,9),true,(104683/500000)⟩⟩,
   .regular ⟨.polynomial 20,[67, 10, 2],⟨areaIndex (0,2,3),true,(340589/1000000)⟩⟩, .regular ⟨.polynomial 21,[63, 4, 37],⟨areaIndex (0,3,5),true,(314677/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[59, 7, 4],⟨areaIndex (1,2,3),true,(42541/125000)⟩⟩, .regular ⟨.polynomial 23,[48, 44, 11],⟨areaIndex (2,4,8),true,(331581/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(331581/1000000)⟩, ⟨areaIndex (1,2,3),true,(42541/125000)⟩, ⟨areaIndex (0,3,5),true,(314677/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(340589/1000000)⟩, ⟨areaIndex (4,7,9),true,(104683/500000)⟩, ⟨areaIndex (0,4,8),true,(132601/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(5911/50000)⟩, ⟨areaIndex (0,5,8),true,(128677/1000000)⟩, ⟨areaIndex (5,8,9),true,(24349/250000)⟩,
   ⟨areaIndex (1,3,7),true,(32277/250000)⟩, ⟨areaIndex (1,4,7),true,(135687/1000000)⟩, ⟨areaIndex (5,7,8),true,(131869/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49, 44, 4],⟨areaIndex (2,4,9),true,(197683/500000)⟩⟩, .regular ⟨.polynomial 25,[48, 46, 12],⟨areaIndex (2,5,8),true,(317869/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(42541/125000)⟩⟩, .regular ⟨.polynomial 27,[46],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[56],⟨areaIndex (2,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 47, 10, 71, 82, 34],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[38, 48, 11, 72, 9, 58],⟨areaIndex (2,3,8),true,(58049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[39, 49, 12, 73, 79, 33],⟨areaIndex (2,4,8),false,(320313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[40, 50, 13, 74, 77, 58, 7],⟨areaIndex (2,8,9),true,(147803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[40, 15, 18, 70, 64, 26, 52],⟨areaIndex (4,5,7),true,(3049/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[40, 54, 63, 71, 88, 13, 28],⟨areaIndex (0,3,7),true,(7261/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[41, 55, 64, 72, 85, 81, 24],⟨areaIndex (0,7,8),true,(132183/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(132183/1000000)⟩, ⟨areaIndex (0,3,7),true,(7261/40000)⟩, ⟨areaIndex (4,5,7),true,(3049/31250)⟩,
   ⟨areaIndex (2,8,9),true,(147803/1000000)⟩, ⟨areaIndex (2,4,8),false,(320313/500000)⟩, ⟨areaIndex (2,3,8),true,(58049/500000)⟩,
   ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(42541/125000)⟩, ⟨areaIndex (2,5,8),true,(317869/1000000)⟩, ⟨areaIndex (2,4,9),true,(197683/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[42, 56, 65, 73, 71, 64, 53],⟨areaIndex (3,4,7),true,(419043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[43, 57, 66, 74, 33, 6, 51],⟨areaIndex (3,7,8),true,(97781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[44, 58, 67, 75, 29, 14, 49],⟨areaIndex (4,7,8),true,(79007/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[45, 59, 68, 76, 69, 13, 23],⟨areaIndex (5,7,8),true,(2503/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[42, 3, 65, 22, 95, 94, 93],⟨areaIndex (0,1,7),true,(103181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[43, 59, 17, 10, 96, 95, 94],⟨areaIndex (0,1,8),true,(124803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[44, 60, 18, 11, 90, 86],⟨areaIndex (0,4,8),true,(151259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[45, 61, 19, 12, 41, 21, 84],⟨areaIndex (0,5,8),true,(180031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 62, 20, 13, 17, 78, 75],⟨areaIndex (1,5,8),true,(64707/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[13, 6, 66, 70, 71, 62, 59],⟨areaIndex (3,7,9),true,(120001/1000000)⟩⟩,
   .support 29 ⟨areaIndex (1,2,5), areaIndex (1,4,5), areaIndex (1,2,4), (110889/40000)⟩ [19, 49] ⟨areaIndex (1,2,4),true,(3807/12500)⟩, .regular ⟨.polynomial 30,[68, 9],⟨areaIndex (2,3,4),true,(697631/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(697631/1000000)⟩, ⟨areaIndex (1,2,4),true,(3807/12500)⟩, ⟨areaIndex (3,7,9),true,(120001/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(64707/200000)⟩, ⟨areaIndex (0,5,8),true,(180031/1000000)⟩, ⟨areaIndex (0,4,8),true,(151259/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(124803/1000000)⟩, ⟨areaIndex (0,1,7),true,(103181/1000000)⟩, ⟨areaIndex (5,7,8),true,(2503/15625)⟩,
   ⟨areaIndex (4,7,8),true,(79007/500000)⟩, ⟨areaIndex (3,7,8),true,(97781/1000000)⟩, ⟨areaIndex (3,4,7),true,(419043/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 31,[69, 10],⟨areaIndex (2,3,5),true,(697631/1000000)⟩⟩, .regular ⟨.polynomial 32,[96, 14, 31],⟨areaIndex (0,2,3),true,(78549/200000)⟩⟩,
   .regular ⟨.polynomial 33,[97, 14, 71],⟨areaIndex (0,2,8),true,(318183/1000000)⟩⟩, .regular ⟨.polynomial 34,[93, 8, 69],⟨areaIndex (0,3,4),true,(337259/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[94, 8, 68],⟨areaIndex (0,3,5),true,(366031/1000000)⟩⟩, .regular ⟨.polynomial 36,[78, 74, 14],⟨areaIndex (2,4,8),true,(172007/500000)⟩⟩,
   .regular ⟨.polynomial 37,[77, 75, 14],⟨areaIndex (2,5,8),true,(21637/62500)⟩⟩, .regular ⟨.polynomial 5,[5, 72, 3, 81, 57],⟨areaIndex (0,3,9),true,(163469/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[33, 73, 91, 82, 58],⟨areaIndex (1,3,9),true,(186567/1000000)⟩⟩, .regular ⟨.polynomial 39,[105, 70, 98, 3, 28],⟨areaIndex (0,4,8),true,(36107/200000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 77, 89, 10, 63],⟨areaIndex (2,4,5),true,(57061/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 77, 94, 5, 61],⟨areaIndex (1,4,8),true,(315603/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(315603/1000000)⟩, ⟨areaIndex (2,4,5),true,(57061/500000)⟩, ⟨areaIndex (0,4,8),true,(36107/200000)⟩,
   ⟨areaIndex (1,3,9),true,(186567/1000000)⟩, ⟨areaIndex (0,3,9),true,(163469/1000000)⟩, ⟨areaIndex (2,5,8),true,(21637/62500)⟩,
   ⟨areaIndex (2,4,8),true,(172007/500000)⟩, ⟨areaIndex (0,3,5),true,(366031/1000000)⟩, ⟨areaIndex (0,3,4),true,(337259/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(318183/1000000)⟩, ⟨areaIndex (0,2,3),true,(78549/200000)⟩, ⟨areaIndex (2,3,5),true,(697631/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[112, 11, 7, 33, 64],⟨areaIndex (0,2,5),true,(19133/100000)⟩⟩, .regular ⟨.polynomial 10,[78, 10, 36, 103, 87, 3, 63],⟨areaIndex (0,8,9),true,(82541/500000)⟩⟩,
   .regular ⟨.polynomial 11,[87, 58, 83, 97, 8, 47, 69],⟨areaIndex (4,7,8),true,(5381/31250)⟩⟩, .regular ⟨.polynomial 16,[10, 9, 79, 111, 105, 4, 65],⟨areaIndex (0,5,8),true,(46331/250000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 17, 93, 16, 7, 89, 64],⟨areaIndex (1,3,7),true,(14873/100000)⟩⟩, .regular ⟨.polynomial 17,[100, 86, 83, 102, 61, 90, 35],⟨areaIndex (2,3,7),true,(30707/250000)⟩⟩,
   .regular ⟨.polynomial 43,[43, 32, 100, 91, 39, 29, 38],⟨areaIndex (1,4,7),true,(128007/500000)⟩⟩, .regular ⟨.polynomial 44,[17, 80, 14, 13, 6, 85, 39],⟨areaIndex (0,4,8),true,(198719/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[20, 97, 103, 88, 21, 22, 75],⟨areaIndex (4,7,9),true,(241111/1000000)⟩⟩, .regular ⟨.polynomial 45,[88, 36, 10, 83, 20, 80, 71],⟨areaIndex (5,8,9),true,(103503/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[117, 35, 4],⟨areaIndex (0,2,3),true,(397353/1000000)⟩⟩, .regular ⟨.polynomial 46,[113, 3, 89],⟨areaIndex (0,3,4),true,(384719/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(384719/1000000)⟩, ⟨areaIndex (0,2,3),true,(397353/1000000)⟩, ⟨areaIndex (5,8,9),true,(103503/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(241111/1000000)⟩, ⟨areaIndex (0,4,8),true,(198719/1000000)⟩, ⟨areaIndex (1,4,7),true,(128007/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30707/250000)⟩, ⟨areaIndex (1,3,7),true,(14873/100000)⟩, ⟨areaIndex (0,5,8),true,(46331/250000)⟩,
   ⟨areaIndex (4,7,8),true,(5381/31250)⟩, ⟨areaIndex (0,8,9),true,(82541/500000)⟩, ⟨areaIndex (0,2,5),true,(19133/100000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[114, 8, 88],⟨areaIndex (0,3,5),true,(92831/250000)⟩⟩, .regular ⟨.polynomial 22,[110, 8, 7],⟨areaIndex (1,2,3),true,(182279/500000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 8, 99],⟨areaIndex (3,4,7),false,(646357/1000000)⟩⟩, .regular ⟨.polynomial 23,[100, 96, 12],⟨areaIndex (2,4,8),true,(22387/62500)⟩⟩,
   .regular ⟨.polynomial 24,[101, 96, 7],⟨areaIndex (2,4,9),true,(427111/1000000)⟩⟩, .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(182279/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[86, 96, 10, 120, 37, 13, 11],⟨areaIndex (1,7,8),true,(131253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[87, 97, 11, 121, 8, 31],⟨areaIndex (2,3,8),true,(30719/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[88, 98, 12, 122, 125, 106, 3],⟨areaIndex (2,8,9),true,(30273/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[88, 15, 16, 118, 112, 22, 100],⟨areaIndex (4,5,7),true,(99773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[88, 102, 111, 119, 136, 11, 26],⟨areaIndex (0,3,7),true,(203537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[89, 103, 112, 120, 41, 32, 21],⟨areaIndex (0,7,8),true,(163543/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(163543/1000000)⟩, ⟨areaIndex (0,3,7),true,(203537/1000000)⟩, ⟨areaIndex (4,5,7),true,(99773/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(30273/200000)⟩, ⟨areaIndex (2,3,8),true,(30719/250000)⟩, ⟨areaIndex (1,7,8),true,(131253/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(182279/500000)⟩, ⟨areaIndex (2,4,9),true,(427111/1000000)⟩, ⟨areaIndex (2,4,8),true,(22387/62500)⟩,
   ⟨areaIndex (3,4,7),false,(646357/1000000)⟩, ⟨areaIndex (1,2,3),true,(182279/500000)⟩, ⟨areaIndex (0,3,5),true,(92831/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[90, 104, 113, 121, 119, 36, 101],⟨areaIndex (3,4,7),true,(83929/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[91, 105, 114, 122, 81, 5, 99],⟨areaIndex (3,7,8),true,(12363/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, true⟩,[92, 106, 115, 123, 26, 10, 97],⟨areaIndex (4,7,8),true,(43469/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[93, 107, 116, 124, 42, 32, 17],⟨areaIndex (5,7,8),true,(90111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[90, 3, 113, 22, 143, 142, 141],⟨areaIndex (0,1,7),true,(103249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[91, 107, 13, 9, 144, 143, 142],⟨areaIndex (0,1,8),true,(63659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[92, 108, 14, 10, 29, 17, 131],⟨areaIndex (0,5,8),true,(43847/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[93, 109, 15, 11, 13, 125, 122],⟨areaIndex (1,5,8),true,(427/1250)⟩⟩,
   .regular ⟨.polynomial 30,[113, 6],⟨areaIndex (2,3,4),true,(349377/500000)⟩⟩, .regular ⟨.polynomial 31,[114, 7],⟨areaIndex (2,3,5),true,(349377/500000)⟩⟩,
   .regular ⟨.polynomial 32,[141, 11, 28],⟨areaIndex (0,2,3),true,(83873/200000)⟩⟩, .regular ⟨.polynomial 33,[142, 11, 116],⟨areaIndex (0,2,8),true,(349543/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(349543/1000000)⟩, ⟨areaIndex (0,2,3),true,(83873/200000)⟩, ⟨areaIndex (2,3,5),true,(349377/500000)⟩,
   ⟨areaIndex (2,3,4),true,(349377/500000)⟩, ⟨areaIndex (1,5,8),true,(427/1250)⟩, ⟨areaIndex (0,5,8),true,(43847/200000)⟩,
   ⟨areaIndex (0,1,8),true,(63659/500000)⟩, ⟨areaIndex (0,1,7),true,(103249/1000000)⟩, ⟨areaIndex (5,7,8),true,(90111/500000)⟩,
   ⟨areaIndex (4,7,8),true,(43469/250000)⟩, ⟨areaIndex (3,7,8),true,(12363/125000)⟩, ⟨areaIndex (3,4,7),true,(83929/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[138, 5, 112],⟨areaIndex (0,3,5),true,(81047/200000)⟩⟩, .regular ⟨.polynomial 48,[134, 18, 118],⟨areaIndex (1,2,8),true,(317253/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[123, 119, 11],⟨areaIndex (2,4,8),true,(89969/250000)⟩⟩, .regular ⟨.polynomial 37,[122, 120, 11],⟨areaIndex (2,5,8),true,(183111/500000)⟩⟩,
   .regular ⟨.polynomial 49,[26, 41, 22, 7, 72],⟨areaIndex (1,2,4),true,(13069/40000)⟩⟩, .regular ⟨.polynomial 50,[0, 122, 3, 126, 69],⟨areaIndex (1,2,7),true,(46743/500000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 119, 30, 128, 104],⟨areaIndex (0,3,9),true,(177203/1000000)⟩⟩, .regular ⟨.polynomial 51,[138, 57, 38, 120, 28],⟨areaIndex (1,3,9),true,(48941/250000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 123, 135, 11, 109],⟨areaIndex (2,4,5),true,(1457/12500)⟩⟩, .regular ⟨.polynomial 41,[157, 11, 8, 27, 109],⟨areaIndex (0,2,5),true,(214827/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[123, 10, 29, 148, 132, 38, 108],⟨areaIndex (0,8,9),true,(22577/125000)⟩⟩, .regular ⟨.polynomial 11,[132, 103, 128, 142, 8, 42, 114],⟨areaIndex (4,7,8),true,(92659/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(92659/500000)⟩, ⟨areaIndex (0,8,9),true,(22577/125000)⟩, ⟨areaIndex (0,2,5),true,(214827/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(1457/12500)⟩, ⟨areaIndex (1,3,9),true,(48941/250000)⟩, ⟨areaIndex (0,3,9),true,(177203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(46743/500000)⟩, ⟨areaIndex (1,2,4),true,(13069/40000)⟩, ⟨areaIndex (2,5,8),true,(183111/500000)⟩,
   ⟨areaIndex (2,4,8),true,(89969/250000)⟩, ⟨areaIndex (1,2,8),true,(317253/1000000)⟩, ⟨areaIndex (0,3,5),true,(81047/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[62, 7, 137, 15, 4, 133, 108],⟨areaIndex (1,3,7),true,(76631/500000)⟩⟩, .regular ⟨.polynomial 17,[144, 130, 127, 7, 105, 134, 79],⟨areaIndex (2,3,7),true,(61447/500000)⟩⟩,
   .regular ⟨.polynomial 43,[36, 28, 144, 135, 32, 25, 82],⟨areaIndex (1,4,7),true,(270943/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 124, 14, 12, 5, 129, 83],⟨areaIndex (0,4,8),true,(45163/200000)⟩⟩,
   .regular ⟨.polynomial 52,[167, 66, 17, 141, 166, 132, 119],⟨areaIndex (0,7,9),true,(47613/500000)⟩⟩, .regular ⟨.polynomial 19,[20, 142, 148, 133, 12, 67, 120],⟨areaIndex (4,7,9),true,(122547/500000)⟩⟩,
   .regular ⟨.polynomial 45,[133, 33, 9, 128, 20, 125, 116],⟨areaIndex (5,8,9),true,(104271/1000000)⟩⟩, .regular ⟨.polynomial 20,[162, 32, 5],⟨areaIndex (0,2,3),true,(419431/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[163, 3, 136],⟨areaIndex (0,2,9),true,(140613/500000)⟩⟩, .regular ⟨.polynomial 46,[159, 5, 135],⟨areaIndex (0,3,4),true,(82363/200000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 9, 8],⟨areaIndex (1,2,3),true,(184821/500000)⟩⟩, .regular ⟨.polynomial 54,[17, 40, 140],⟨areaIndex (1,2,8),true,(317739/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(317739/1000000)⟩, ⟨areaIndex (1,2,3),true,(184821/500000)⟩, ⟨areaIndex (0,3,4),true,(82363/200000)⟩,
   ⟨areaIndex (0,2,9),true,(140613/500000)⟩, ⟨areaIndex (0,2,3),true,(419431/1000000)⟩, ⟨areaIndex (5,8,9),true,(104271/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(122547/500000)⟩, ⟨areaIndex (0,7,9),true,(47613/500000)⟩, ⟨areaIndex (0,4,8),true,(45163/200000)⟩,
   ⟨areaIndex (1,4,7),true,(270943/1000000)⟩, ⟨areaIndex (2,3,7),true,(61447/500000)⟩, ⟨areaIndex (1,3,7),true,(76631/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[122, 10, 145],⟨areaIndex (3,4,7),false,(646291/1000000)⟩⟩, .regular ⟨.polynomial 23,[146, 142, 13],⟨areaIndex (2,4,8),true,(185659/500000)⟩⟩,
   .regular ⟨.polynomial 24,[147, 142, 8],⟨areaIndex (2,4,9),true,(215547/500000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(184821/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[132, 142, 12, 166, 35, 15, 13],⟨areaIndex (1,7,8),true,(67847/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[133, 143, 13, 167, 9, 32],⟨areaIndex (2,3,8),true,(125479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[134, 144, 14, 168, 9, 152, 3],⟨areaIndex (2,8,9),true,(76031/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[134, 17, 18, 25, 158, 22, 146],⟨areaIndex (4,5,7),true,(2009/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[134, 148, 157, 26, 182, 12, 25],⟨areaIndex (0,3,7),true,(213391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[135, 149, 158, 27, 39, 33, 22],⟨areaIndex (0,7,8),true,(86523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[136, 150, 159, 28, 165, 37, 147],⟨areaIndex (3,4,7),true,(419831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[137, 151, 160, 29, 127, 5, 145],⟨areaIndex (3,7,8),true,(12417/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(12417/125000)⟩, ⟨areaIndex (3,4,7),true,(419831/1000000)⟩, ⟨areaIndex (0,7,8),true,(86523/500000)⟩,
   ⟨areaIndex (0,3,7),true,(213391/1000000)⟩, ⟨areaIndex (4,5,7),true,(2009/20000)⟩, ⟨areaIndex (2,8,9),true,(76031/500000)⟩,
   ⟨areaIndex (2,3,8),true,(125479/1000000)⟩, ⟨areaIndex (1,7,8),true,(67847/500000)⟩, ⟨areaIndex (1,2,5),true,(184821/500000)⟩,
   ⟨areaIndex (2,4,9),true,(215547/500000)⟩, ⟨areaIndex (2,4,8),true,(185659/500000)⟩, ⟨areaIndex (3,4,7),false,(646291/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[138, 152, 161, 30, 40, 32, 17],⟨areaIndex (5,7,8),true,(46763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[135, 2, 158, 23, 188, 187, 186],⟨areaIndex (0,1,7),true,(413/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[136, 152, 12, 8, 189, 188, 187],⟨areaIndex (0,1,8),true,(32137/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[137, 153, 13, 9, 29, 38, 176],⟨areaIndex (0,5,8),true,(240611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[138, 154, 14, 10, 12, 170, 167],⟨areaIndex (1,5,8),true,(34977/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[109, 153, 37, 11, 139, 32],⟨areaIndex (2,4,8),false,(79797/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[0, 30, 159, 163, 37, 18],⟨areaIndex (1,2,7),true,(46943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[1, 31, 160, 164, 165, 156, 153],⟨areaIndex (3,7,9),true,(3753/31250)⟩⟩,
   .regular ⟨.polynomial 30,[161, 8],⟨areaIndex (2,3,4),true,(349593/500000)⟩⟩, .regular ⟨.polynomial 31,[162, 9],⟨areaIndex (2,3,5),true,(349593/500000)⟩⟩,
   .regular ⟨.polynomial 32,[189, 13, 32],⟨areaIndex (0,2,3),true,(85857/200000)⟩⟩, .regular ⟨.polynomial 33,[190, 13, 164],⟨areaIndex (0,2,8),true,(179523/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(179523/500000)⟩, ⟨areaIndex (0,2,3),true,(85857/200000)⟩, ⟨areaIndex (2,3,5),true,(349593/500000)⟩,
   ⟨areaIndex (2,3,4),true,(349593/500000)⟩, ⟨areaIndex (3,7,9),true,(3753/31250)⟩, ⟨areaIndex (1,2,7),true,(46943/500000)⟩,
   ⟨areaIndex (2,4,8),false,(79797/125000)⟩, ⟨areaIndex (1,5,8),true,(34977/100000)⟩, ⟨areaIndex (0,5,8),true,(240611/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(32137/250000)⟩, ⟨areaIndex (0,1,7),true,(413/4000)⟩, ⟨areaIndex (5,7,8),true,(46763/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[186, 8, 160],⟨areaIndex (0,3,5),true,(426611/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 36, 35],⟨areaIndex (1,2,3),true,(185021/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 21, 167],⟨areaIndex (1,2,8),true,(16129/50000)⟩⟩, .regular ⟨.polynomial 37,[170, 168, 14],⟨areaIndex (2,5,8),true,(93263/250000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 43, 24, 7, 120],⟨areaIndex (1,2,4),true,(332503/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 170, 2, 174, 11],⟨areaIndex (1,2,7),true,(95433/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 167, 32, 176, 152],⟨areaIndex (0,3,9),true,(36667/200000)⟩⟩, .regular ⟨.polynomial 51,[186, 11, 42, 168, 30],⟨areaIndex (1,3,9),true,(39569/200000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 171, 183, 11, 157],⟨areaIndex (2,4,5),true,(117211/1000000)⟩⟩, .regular ⟨.polynomial 41,[205, 11, 8, 29, 157],⟨areaIndex (0,2,5),true,(7029/31250)⟩⟩,
   .regular ⟨.polynomial 10,[171, 10, 31, 196, 180, 42, 156],⟨areaIndex (0,8,9),true,(187043/1000000)⟩⟩, .regular ⟨.polynomial 11,[180, 151, 176, 190, 33, 46, 162],⟨areaIndex (4,7,8),true,(38039/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(38039/200000)⟩, ⟨areaIndex (0,8,9),true,(187043/1000000)⟩, ⟨areaIndex (0,2,5),true,(7029/31250)⟩,
   ⟨areaIndex (2,4,5),true,(117211/1000000)⟩, ⟨areaIndex (1,3,9),true,(39569/200000)⟩, ⟨areaIndex (0,3,9),true,(36667/200000)⟩,
   ⟨areaIndex (1,2,7),true,(95433/1000000)⟩, ⟨areaIndex (1,2,4),true,(332503/1000000)⟩, ⟨areaIndex (2,5,8),true,(93263/250000)⟩,
   ⟨areaIndex (1,2,8),true,(16129/50000)⟩, ⟨areaIndex (1,2,3),true,(185021/500000)⟩, ⟨areaIndex (0,3,5),true,(426611/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 42,[16, 7, 185, 15, 4, 181, 156],⟨areaIndex (1,3,7),true,(154463/1000000)⟩⟩, .regular ⟨.polynomial 17,[192, 178, 175, 7, 153, 182, 127],⟨areaIndex (2,3,7),true,(3079/25000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 30, 192, 183, 34, 27, 130],⟨areaIndex (1,4,7),true,(274251/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 172, 14, 37, 5, 177, 131],⟨areaIndex (0,4,8),true,(241731/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[215, 20, 17, 189, 214, 180, 167],⟨areaIndex (0,7,9),true,(12071/125000)⟩⟩, .regular ⟨.polynomial 19,[20, 190, 196, 181, 12, 21, 168],⟨areaIndex (4,7,9),true,(246197/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[181, 35, 9, 176, 20, 173, 164],⟨areaIndex (5,8,9),true,(104463/1000000)⟩⟩, .regular ⟨.polynomial 20,[210, 34, 5],⟨areaIndex (0,2,3),true,(429551/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[211, 3, 184],⟨areaIndex (0,2,9),true,(35321/125000)⟩⟩, .regular ⟨.polynomial 46,[207, 5, 183],⟨areaIndex (0,3,4),true,(427731/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 9, 8],⟨areaIndex (1,2,3),true,(5829/15625)⟩⟩, .regular ⟨.polynomial 54,[17, 42, 188],⟨areaIndex (1,2,8),true,(324127/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(324127/1000000)⟩, ⟨areaIndex (1,2,3),true,(5829/15625)⟩, ⟨areaIndex (0,3,4),true,(427731/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(35321/125000)⟩, ⟨areaIndex (0,2,3),true,(429551/1000000)⟩, ⟨areaIndex (5,8,9),true,(104463/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(246197/1000000)⟩, ⟨areaIndex (0,7,9),true,(12071/125000)⟩, ⟨areaIndex (0,4,8),true,(241731/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(274251/1000000)⟩, ⟨areaIndex (2,3,7),true,(3079/25000)⟩, ⟨areaIndex (1,3,7),true,(154463/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[170, 10, 193],⟨areaIndex (3,4,7),false,(25841/40000)⟩⟩, .regular ⟨.polynomial 23,[194, 190, 13],⟨areaIndex (2,4,8),true,(75239/200000)⟩⟩,
   .regular ⟨.polynomial 24,[195, 190, 8],⟨areaIndex (2,4,9),true,(432197/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(5829/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[180, 190, 12, 214, 38, 15, 13],⟨areaIndex (1,7,8),true,(137377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[181, 191, 13, 215, 9, 32],⟨areaIndex (2,3,8),true,(126663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[182, 192, 14, 216, 9, 200, 3],⟨areaIndex (2,8,9),true,(9521/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[182, 17, 18, 25, 206, 22, 194],⟨areaIndex (4,5,7),true,(100641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[182, 196, 205, 26, 230, 12, 25],⟨areaIndex (0,3,7),true,(216133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[183, 197, 206, 27, 42, 33, 22],⟨areaIndex (0,7,8),true,(176717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[184, 198, 207, 28, 213, 37, 195],⟨areaIndex (3,4,7),true,(419903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[185, 199, 208, 29, 175, 5, 193],⟨areaIndex (3,7,8),true,(24883/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(24883/250000)⟩, ⟨areaIndex (3,4,7),true,(419903/1000000)⟩, ⟨areaIndex (0,7,8),true,(176717/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(216133/1000000)⟩, ⟨areaIndex (4,5,7),true,(100641/1000000)⟩, ⟨areaIndex (2,8,9),true,(9521/62500)⟩,
   ⟨areaIndex (2,3,8),true,(126663/1000000)⟩, ⟨areaIndex (1,7,8),true,(137377/1000000)⟩, ⟨areaIndex (1,2,5),true,(5829/15625)⟩,
   ⟨areaIndex (2,4,9),true,(432197/1000000)⟩, ⟨areaIndex (2,4,8),true,(75239/200000)⟩, ⟨areaIndex (3,4,7),false,(25841/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[186, 200, 209, 30, 43, 32, 17],⟨areaIndex (5,7,8),true,(189667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[183, 2, 206, 23, 236, 235, 234],⟨areaIndex (0,1,7),true,(51627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[184, 200, 12, 8, 237, 236, 235],⟨areaIndex (0,1,8),true,(8063/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[185, 201, 13, 9, 29, 38, 224],⟨areaIndex (0,5,8),true,(126397/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[186, 202, 14, 10, 12, 218, 215],⟨areaIndex (1,5,8),true,(35297/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[157, 201, 37, 11, 187, 32],⟨areaIndex (2,4,8),false,(637007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[0, 30, 207, 211, 37, 18],⟨areaIndex (1,2,7),true,(11983/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[1, 31, 208, 212, 213, 204, 201],⟨areaIndex (3,7,9),true,(24031/200000)⟩⟩,
   .regular ⟨.polynomial 30,[209, 8],⟨areaIndex (2,3,4),true,(349691/500000)⟩⟩, .regular ⟨.polynomial 31,[210, 9],⟨areaIndex (2,3,5),true,(349691/500000)⟩⟩,
   .regular ⟨.polynomial 32,[237, 13, 32],⟨areaIndex (0,2,3),true,(432293/1000000)⟩⟩, .regular ⟨.polynomial 33,[238, 13, 212],⟨areaIndex (0,2,8),true,(362717/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(362717/1000000)⟩, ⟨areaIndex (0,2,3),true,(432293/1000000)⟩, ⟨areaIndex (2,3,5),true,(349691/500000)⟩,
   ⟨areaIndex (2,3,4),true,(349691/500000)⟩, ⟨areaIndex (3,7,9),true,(24031/200000)⟩, ⟨areaIndex (1,2,7),true,(11983/125000)⟩,
   ⟨areaIndex (2,4,8),false,(637007/1000000)⟩, ⟨areaIndex (1,5,8),true,(35297/100000)⟩, ⟨areaIndex (0,5,8),true,(126397/500000)⟩,
   ⟨areaIndex (0,1,8),true,(8063/62500)⟩, ⟨areaIndex (0,1,7),true,(51627/500000)⟩, ⟨areaIndex (5,7,8),true,(189667/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 35,[234, 8, 208],⟨areaIndex (0,3,5),true,(219397/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 36, 35],⟨areaIndex (1,2,3),true,(373487/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 21, 215],⟨areaIndex (1,2,8),true,(326241/1000000)⟩⟩, .regular ⟨.polynomial 37,[218, 216, 14],⟨areaIndex (2,5,8),true,(375667/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[2, 43, 24, 7, 168],⟨areaIndex (1,2,4),true,(167963/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 218, 2, 222, 11],⟨areaIndex (1,2,7),true,(96673/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 215, 32, 224, 200],⟨areaIndex (0,3,9),true,(93013/500000)⟩⟩, .regular ⟨.polynomial 51,[234, 11, 42, 216, 30],⟨areaIndex (1,3,9),true,(19851/100000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 219, 231, 11, 205],⟨areaIndex (2,4,5),true,(117591/1000000)⟩⟩, .regular ⟨.polynomial 41,[253, 11, 8, 29, 205],⟨areaIndex (0,2,5),true,(231007/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[219, 10, 31, 244, 228, 42, 204],⟨areaIndex (0,8,9),true,(190067/1000000)⟩⟩, .regular ⟨.polynomial 11,[228, 199, 224, 238, 33, 46, 210],⟨areaIndex (4,7,8),true,(191923/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(191923/1000000)⟩, ⟨areaIndex (0,8,9),true,(190067/1000000)⟩, ⟨areaIndex (0,2,5),true,(231007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(117591/1000000)⟩, ⟨areaIndex (1,3,9),true,(19851/100000)⟩, ⟨areaIndex (0,3,9),true,(93013/500000)⟩,
   ⟨areaIndex (1,2,7),true,(96673/1000000)⟩, ⟨areaIndex (1,2,4),true,(167963/500000)⟩, ⟨areaIndex (2,5,8),true,(375667/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(326241/1000000)⟩, ⟨areaIndex (1,2,3),true,(373487/1000000)⟩, ⟨areaIndex (0,3,5),true,(219397/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 56,[13, 235, 15, 256, 38, 32, 208],⟨areaIndex (0,2,4),true,(34123/125000)⟩⟩, .regular ⟨.polynomial 42,[17, 8, 234, 16, 5, 230, 205],⟨areaIndex (1,3,7),true,(155103/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[241, 227, 224, 8, 202, 231, 176],⟨areaIndex (2,3,7),true,(123329/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 31, 241, 232, 35, 28, 179],⟨areaIndex (1,4,7),true,(276321/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[17, 221, 15, 38, 6, 226, 180],⟨areaIndex (0,4,8),true,(250009/1000000)⟩⟩, .regular ⟨.polynomial 52,[264, 21, 18, 238, 263, 229, 216],⟨areaIndex (0,7,9),true,(96979/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 239, 245, 230, 13, 22, 217],⟨areaIndex (4,7,9),true,(61711/250000)⟩⟩, .regular ⟨.polynomial 45,[230, 36, 10, 225, 21, 222, 213],⟨areaIndex (5,8,9),true,(20911/200000)⟩⟩,
   .regular ⟨.polynomial 20,[259, 35, 5],⟨areaIndex (0,2,3),true,(216231/500000)⟩⟩, .regular ⟨.polynomial 53,[260, 3, 233],⟨areaIndex (0,2,9),true,(282979/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[256, 5, 232],⟨areaIndex (0,3,4),true,(436009/1000000)⟩⟩, .regular ⟨.polynomial 22,[17, 9, 8],⟨areaIndex (1,2,3),true,(75021/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(75021/200000)⟩, ⟨areaIndex (0,3,4),true,(436009/1000000)⟩, ⟨areaIndex (0,2,9),true,(282979/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(216231/500000)⟩, ⟨areaIndex (5,8,9),true,(20911/200000)⟩, ⟨areaIndex (4,7,9),true,(61711/250000)⟩,
   ⟨areaIndex (0,7,9),true,(96979/1000000)⟩, ⟨areaIndex (0,4,8),true,(250009/1000000)⟩, ⟨areaIndex (1,4,7),true,(276321/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(123329/1000000)⟩, ⟨areaIndex (1,3,7),true,(155103/1000000)⟩, ⟨areaIndex (0,2,4),true,(34123/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 54,[18, 43, 237],⟨areaIndex (1,2,8),true,(6541/20000)⟩⟩, .regular ⟨.polynomial 47,[219, 10, 242],⟨areaIndex (3,4,7),false,(20183/31250)⟩⟩,
   .regular ⟨.polynomial 23,[243, 239, 14],⟨areaIndex (2,4,8),true,(377923/1000000)⟩⟩, .regular ⟨.polynomial 24,[244, 239, 8],⟨areaIndex (2,4,9),true,(108211/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(75021/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[229, 239, 12, 263, 39, 15, 13],⟨areaIndex (1,7,8),true,(34579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[230, 240, 13, 264, 9, 33],⟨areaIndex (2,3,8),true,(31753/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[231, 241, 14, 265, 9, 249, 3],⟨areaIndex (2,8,9),true,(30491/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[231, 17, 18, 26, 255, 23, 243],⟨areaIndex (4,5,7),true,(100751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[231, 245, 254, 27, 279, 12, 26],⟨areaIndex (0,3,7),true,(108553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[232, 246, 255, 28, 43, 34, 23],⟨areaIndex (0,7,8),true,(4457/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[233, 247, 256, 29, 262, 38, 244],⟨areaIndex (3,4,7),true,(83987/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(83987/200000)⟩, ⟨areaIndex (0,7,8),true,(4457/25000)⟩, ⟨areaIndex (0,3,7),true,(108553/500000)⟩,
   ⟨areaIndex (4,5,7),true,(100751/1000000)⟩, ⟨areaIndex (2,8,9),true,(30491/200000)⟩, ⟨areaIndex (2,3,8),true,(31753/250000)⟩,
   ⟨areaIndex (1,7,8),true,(34579/250000)⟩, ⟨areaIndex (1,2,5),true,(75021/200000)⟩, ⟨areaIndex (2,4,9),true,(108211/250000)⟩,
   ⟨areaIndex (2,4,8),true,(377923/1000000)⟩, ⟨areaIndex (3,4,7),false,(20183/31250)⟩, ⟨areaIndex (1,2,8),true,(6541/20000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[234, 248, 257, 30, 224, 5, 242],⟨areaIndex (3,7,8),true,(9959/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[235, 249, 258, 31, 44, 33, 17],⟨areaIndex (5,7,8),true,(190693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[232, 2, 255, 23, 285, 284, 283],⟨areaIndex (0,1,7),true,(12907/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[233, 249, 12, 8, 286, 285, 284],⟨areaIndex (0,1,8),true,(12917/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[234, 250, 13, 9, 30, 39, 273],⟨areaIndex (0,5,8),true,(129729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[235, 251, 14, 10, 12, 267, 264],⟨areaIndex (1,5,8),true,(70839/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[206, 250, 38, 11, 236, 33],⟨areaIndex (2,4,8),false,(636577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[0, 31, 256, 260, 38, 18],⟨areaIndex (1,2,7),true,(12107/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[1, 32, 257, 261, 262, 253, 250],⟨areaIndex (3,7,9),true,(120173/1000000)⟩⟩, .regular ⟨.polynomial 30,[258, 8],⟨areaIndex (2,3,4),true,(8743/12500)⟩⟩,
   .regular ⟨.polynomial 31,[259, 9],⟨areaIndex (2,3,5),true,(8743/12500)⟩⟩, .regular ⟨.polynomial 32,[286, 13, 32],⟨areaIndex (0,2,3),true,(86687/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(86687/200000)⟩, ⟨areaIndex (2,3,5),true,(8743/12500)⟩, ⟨areaIndex (2,3,4),true,(8743/12500)⟩,
   ⟨areaIndex (3,7,9),true,(120173/1000000)⟩, ⟨areaIndex (1,2,7),true,(12107/125000)⟩, ⟨areaIndex (2,4,8),false,(636577/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(70839/200000)⟩, ⟨areaIndex (0,5,8),true,(129729/500000)⟩, ⟨areaIndex (0,1,8),true,(12917/100000)⟩,
   ⟨areaIndex (0,1,7),true,(12907/125000)⟩, ⟨areaIndex (5,7,8),true,(190693/1000000)⟩, ⟨areaIndex (3,7,8),true,(9959/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 33,[287, 13, 261],⟨areaIndex (0,2,8),true,(9107/25000)⟩⟩, .regular ⟨.polynomial 35,[283, 8, 257],⟨areaIndex (0,3,5),true,(222729/500000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 36, 35],⟨areaIndex (1,2,3),true,(46911/125000)⟩⟩, .regular ⟨.polynomial 48,[7, 21, 264],⟨areaIndex (1,2,8),true,(82043/250000)⟩⟩,
   .regular ⟨.polynomial 37,[267, 265, 14],⟨areaIndex (2,5,8),true,(376693/1000000)⟩⟩, .regular ⟨.polynomial 57,[40, 266, 4, 270, 10],⟨areaIndex (0,2,7),true,(931/10000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 45, 25, 8, 218],⟨areaIndex (1,2,4),true,(1056/3125)⟩⟩, .regular ⟨.polynomial 50,[0, 268, 3, 272, 12],⟨areaIndex (1,2,7),true,(97311/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 265, 33, 274, 250],⟨areaIndex (0,3,9),true,(23411/125000)⟩⟩, .regular ⟨.polynomial 51,[284, 12, 43, 266, 31],⟨areaIndex (1,3,9),true,(99429/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 269, 281, 12, 255],⟨areaIndex (2,4,5),true,(23561/200000)⟩⟩, .regular ⟨.polynomial 41,[303, 12, 9, 30, 255],⟨areaIndex (0,2,5),true,(46889/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(46889/200000)⟩, ⟨areaIndex (2,4,5),true,(23561/200000)⟩, ⟨areaIndex (1,3,9),true,(99429/500000)⟩,
   ⟨areaIndex (0,3,9),true,(23411/125000)⟩, ⟨areaIndex (1,2,7),true,(97311/1000000)⟩, ⟨areaIndex (1,2,4),true,(1056/3125)⟩,
   ⟨areaIndex (0,2,7),true,(931/10000)⟩, ⟨areaIndex (2,5,8),true,(376693/1000000)⟩, ⟨areaIndex (1,2,8),true,(82043/250000)⟩,
   ⟨areaIndex (1,2,3),true,(46911/125000)⟩, ⟨areaIndex (0,3,5),true,(222729/500000)⟩, ⟨areaIndex (0,2,8),true,(9107/25000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[269, 11, 32, 294, 278, 43, 254],⟨areaIndex (0,8,9),true,(11971/62500)⟩⟩, .regular ⟨.polynomial 11,[278, 249, 274, 288, 34, 47, 260],⟨areaIndex (4,7,8),true,(12041/62500)⟩⟩,
   .regular ⟨.polynomial 56,[14, 285, 16, 306, 39, 33, 258],⟨areaIndex (0,2,4),true,(277133/1000000)⟩⟩, .regular ⟨.polynomial 42,[18, 8, 284, 17, 5, 280, 255],⟨areaIndex (1,3,7),true,(155457/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[291, 277, 274, 8, 252, 281, 226],⟨areaIndex (2,3,7),true,(15427/125000)⟩⟩, .regular ⟨.polynomial 43,[14, 32, 291, 282, 36, 29, 229],⟨areaIndex (1,4,7),true,(34691/125000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 271, 16, 39, 6, 276, 230],⟨areaIndex (0,4,8),true,(63523/250000)⟩⟩, .regular ⟨.polynomial 52,[314, 22, 19, 288, 313, 279, 266],⟨areaIndex (0,7,9),true,(19427/200000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 289, 295, 280, 13, 23, 267],⟨areaIndex (4,7,9),true,(49441/200000)⟩⟩, .regular ⟨.polynomial 45,[280, 37, 10, 275, 22, 272, 263],⟨areaIndex (5,8,9),true,(104597/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 36, 5],⟨areaIndex (0,2,3),true,(216811/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 36, 284],⟨areaIndex (0,2,8),true,(18219/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(18219/50000)⟩, ⟨areaIndex (0,2,3),true,(216811/500000)⟩, ⟨areaIndex (5,8,9),true,(104597/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(49441/200000)⟩, ⟨areaIndex (0,7,9),true,(19427/200000)⟩, ⟨areaIndex (0,4,8),true,(63523/250000)⟩,
   ⟨areaIndex (1,4,7),true,(34691/125000)⟩, ⟨areaIndex (2,3,7),true,(15427/125000)⟩, ⟨areaIndex (1,3,7),true,(155457/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(277133/1000000)⟩, ⟨areaIndex (4,7,8),true,(12041/62500)⟩, ⟨areaIndex (0,8,9),true,(11971/62500)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 53,[18, 4, 284],⟨areaIndex (0,2,9),true,(56647/200000)⟩⟩, .regular ⟨.polynomial 46,[307, 6, 283],⟨areaIndex (0,3,4),true,(110023/250000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 10, 9],⟨areaIndex (1,2,3),true,(47023/125000)⟩⟩, .regular ⟨.polynomial 54,[19, 45, 288],⟨areaIndex (1,2,8),true,(328627/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[270, 11, 293],⟨areaIndex (3,4,7),false,(645769/1000000)⟩⟩, .regular ⟨.polynomial 23,[294, 290, 15],⟨areaIndex (2,4,8),true,(11833/31250)⟩⟩,
   .regular ⟨.polynomial 24,[295, 290, 9],⟨areaIndex (2,4,9),true,(86641/200000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(47023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[280, 290, 13, 314, 41, 16, 14],⟨areaIndex (1,7,8),true,(138817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[281, 291, 14, 315, 10, 35],⟨areaIndex (2,3,8),true,(127149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[282, 292, 15, 316, 9, 300, 3],⟨areaIndex (2,8,9),true,(38131/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[282, 18, 19, 27, 306, 24, 294],⟨areaIndex (4,5,7),true,(100813/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(100813/1000000)⟩, ⟨areaIndex (2,8,9),true,(38131/250000)⟩, ⟨areaIndex (2,3,8),true,(127149/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(138817/1000000)⟩, ⟨areaIndex (1,2,5),true,(47023/125000)⟩, ⟨areaIndex (2,4,9),true,(86641/200000)⟩,
   ⟨areaIndex (2,4,8),true,(11833/31250)⟩, ⟨areaIndex (3,4,7),false,(645769/1000000)⟩, ⟨areaIndex (1,2,8),true,(328627/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47023/125000)⟩, ⟨areaIndex (0,3,4),true,(110023/250000)⟩, ⟨areaIndex (0,2,9),true,(56647/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[282, 296, 305, 28, 330, 13, 27],⟨areaIndex (0,3,7),true,(43507/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[283, 297, 306, 29, 45, 13, 24],⟨areaIndex (0,7,8),true,(178987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[284, 298, 307, 30, 313, 40, 295],⟨areaIndex (3,4,7),true,(83989/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[285, 299, 308, 31, 275, 5, 293],⟨areaIndex (3,7,8),true,(99613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[286, 300, 309, 32, 46, 35, 18],⟨areaIndex (5,7,8),true,(95547/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[283, 2, 306, 24, 336, 335, 334],⟨areaIndex (0,1,7),true,(103257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[284, 300, 12, 8, 337, 336, 335],⟨areaIndex (0,1,8),true,(64619/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[285, 301, 13, 9, 31, 41, 324],⟨areaIndex (0,5,8),true,(5261/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[286, 302, 14, 10, 12, 318, 315],⟨areaIndex (1,5,8),true,(354737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[257, 301, 40, 11, 287, 34],⟨areaIndex (2,4,8),false,(636399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 32, 307, 311, 31, 22],⟨areaIndex (0,2,7),true,(93747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[1, 33, 308, 312, 40, 19],⟨areaIndex (1,2,7),true,(19481/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(19481/200000)⟩, ⟨areaIndex (0,2,7),true,(93747/1000000)⟩, ⟨areaIndex (2,4,8),false,(636399/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(354737/1000000)⟩, ⟨areaIndex (0,5,8),true,(5261/20000)⟩, ⟨areaIndex (0,1,8),true,(64619/500000)⟩,
   ⟨areaIndex (0,1,7),true,(103257/1000000)⟩, ⟨areaIndex (5,7,8),true,(95547/500000)⟩, ⟨areaIndex (3,7,8),true,(99613/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(83989/200000)⟩, ⟨areaIndex (0,7,8),true,(178987/1000000)⟩, ⟨areaIndex (0,3,7),true,(43507/200000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[2, 34, 309, 313, 314, 305, 302],⟨areaIndex (3,7,9),true,(120181/1000000)⟩⟩, .regular ⟨.polynomial 30,[310, 9],⟨areaIndex (2,3,4),true,(699463/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[311, 10],⟨areaIndex (2,3,5),true,(699463/1000000)⟩⟩, .regular ⟨.polynomial 32,[4, 14, 34],⟨areaIndex (0,2,3),true,(217349/500000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 14, 313],⟨areaIndex (0,2,8),true,(182867/500000)⟩⟩, .regular ⟨.polynomial 35,[335, 9, 309],⟨areaIndex (0,3,5),true,(8981/20000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 38, 37],⟨areaIndex (1,2,3),true,(188139/500000)⟩⟩, .regular ⟨.polynomial 48,[7, 22, 316],⟨areaIndex (1,2,8),true,(164611/500000)⟩⟩,
   .regular ⟨.polynomial 37,[319, 317, 15],⟨areaIndex (2,5,8),true,(188547/500000)⟩⟩, .regular ⟨.polynomial 57,[42, 318, 4, 322, 11],⟨areaIndex (0,2,7),true,(18789/200000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 47, 26, 8, 270],⟨areaIndex (1,2,4),true,(338979/1000000)⟩⟩, .regular ⟨.polynomial 50,[0, 320, 3, 324, 13],⟨areaIndex (1,2,7),true,(97647/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(97647/1000000)⟩, ⟨areaIndex (1,2,4),true,(338979/1000000)⟩, ⟨areaIndex (0,2,7),true,(18789/200000)⟩,
   ⟨areaIndex (2,5,8),true,(188547/500000)⟩, ⟨areaIndex (1,2,8),true,(164611/500000)⟩, ⟨areaIndex (1,2,3),true,(188139/500000)⟩,
   ⟨areaIndex (0,3,5),true,(8981/20000)⟩, ⟨areaIndex (0,2,8),true,(182867/500000)⟩, ⟨areaIndex (0,2,3),true,(217349/500000)⟩,
   ⟨areaIndex (2,3,5),true,(699463/1000000)⟩, ⟨areaIndex (2,3,4),true,(699463/1000000)⟩, ⟨areaIndex (3,7,9),true,(120181/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 5,[8, 317, 34, 326, 302],⟨areaIndex (0,3,9),true,(188137/1000000)⟩⟩, .regular ⟨.polynomial 51,[336, 12, 45, 318, 32],⟨areaIndex (1,3,9),true,(199047/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 321, 333, 12, 307],⟨areaIndex (2,4,5),true,(58959/500000)⟩⟩, .regular ⟨.polynomial 41,[355, 12, 9, 31, 307],⟨areaIndex (0,2,5),true,(118149/500000)⟩⟩,
   .regular ⟨.polynomial 10,[321, 11, 33, 346, 330, 45, 306],⟨areaIndex (0,8,9),true,(96243/500000)⟩⟩, .regular ⟨.polynomial 11,[330, 301, 326, 340, 35, 49, 312],⟨areaIndex (4,7,8),true,(193013/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 337, 16, 358, 40, 34, 310],⟨areaIndex (0,2,4),true,(4364/15625)⟩⟩, .regular ⟨.polynomial 42,[18, 8, 336, 17, 5, 332, 307],⟨areaIndex (1,3,7),true,(31129/200000)⟩⟩,
   .regular ⟨.polynomial 17,[343, 329, 326, 8, 304, 333, 278],⟨areaIndex (2,3,7),true,(61731/500000)⟩⟩, .regular ⟨.polynomial 43,[14, 33, 343, 334, 37, 30, 281],⟨areaIndex (1,4,7),true,(278167/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 323, 16, 40, 6, 328, 282],⟨areaIndex (0,4,8),true,(256271/1000000)⟩⟩, .regular ⟨.polynomial 52,[366, 22, 19, 340, 365, 331, 318],⟨areaIndex (0,7,9),true,(19461/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(19461/200000)⟩, ⟨areaIndex (0,4,8),true,(256271/1000000)⟩, ⟨areaIndex (1,4,7),true,(278167/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(61731/500000)⟩, ⟨areaIndex (1,3,7),true,(31129/200000)⟩, ⟨areaIndex (0,2,4),true,(4364/15625)⟩,
   ⟨areaIndex (4,7,8),true,(193013/1000000)⟩, ⟨areaIndex (0,8,9),true,(96243/500000)⟩, ⟨areaIndex (0,2,5),true,(118149/500000)⟩,
   ⟨areaIndex (2,4,5),true,(58959/500000)⟩, ⟨areaIndex (1,3,9),true,(199047/1000000)⟩, ⟨areaIndex (0,3,9),true,(188137/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 19,[22, 341, 347, 332, 13, 23, 319],⟨areaIndex (4,7,9),true,(61849/250000)⟩⟩, .regular ⟨.polynomial 45,[332, 38, 10, 327, 22, 324, 315],⟨areaIndex (5,8,9),true,(104619/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 37, 5],⟨areaIndex (0,2,3),true,(217471/500000)⟩⟩, .regular ⟨.polynomial 58,[17, 37, 336],⟨areaIndex (0,2,8),true,(91483/250000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 4, 336],⟨areaIndex (0,2,9),true,(1137/4000)⟩⟩, .regular ⟨.polynomial 46,[359, 6, 335],⟨areaIndex (0,3,4),true,(442271/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 10, 9],⟨areaIndex (1,2,3),true,(188377/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 46, 340],⟨areaIndex (1,2,8),true,(41183/125000)⟩⟩,
   .regular ⟨.polynomial 47,[322, 11, 345],⟨areaIndex (3,4,7),false,(645723/1000000)⟩⟩, .regular ⟨.polynomial 23,[346, 342, 15],⟨areaIndex (2,4,8),true,(379013/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[347, 342, 9],⟨areaIndex (2,4,9),true,(108349/250000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(188377/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(188377/500000)⟩, ⟨areaIndex (2,4,9),true,(108349/250000)⟩, ⟨areaIndex (2,4,8),true,(379013/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(645723/1000000)⟩, ⟨areaIndex (1,2,8),true,(41183/125000)⟩, ⟨areaIndex (1,2,3),true,(188377/500000)⟩,
   ⟨areaIndex (0,3,4),true,(442271/1000000)⟩, ⟨areaIndex (0,2,9),true,(1137/4000)⟩, ⟨areaIndex (0,2,8),true,(91483/250000)⟩,
   ⟨areaIndex (0,2,3),true,(217471/500000)⟩, ⟨areaIndex (5,8,9),true,(104619/1000000)⟩, ⟨areaIndex (4,7,9),true,(61849/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[332, 342, 13, 366, 42, 16, 14],⟨areaIndex (1,7,8),true,(34771/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[333, 343, 14, 367, 10, 35],⟨areaIndex (2,3,8),true,(1273/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[334, 344, 15, 368, 9, 352, 3],⟨areaIndex (2,8,9),true,(152659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[334, 18, 19, 27, 358, 24, 346],⟨areaIndex (4,5,7),true,(50423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[334, 348, 357, 28, 382, 13, 27],⟨areaIndex (0,3,7),true,(217911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[335, 349, 358, 29, 46, 13, 24],⟨areaIndex (0,7,8),true,(44873/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[336, 350, 359, 30, 365, 40, 347],⟨areaIndex (3,4,7),true,(104987/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[337, 351, 360, 31, 327, 5, 345],⟨areaIndex (3,7,8),true,(49819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[338, 352, 361, 32, 47, 35, 18],⟨areaIndex (5,7,8),true,(38253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[335, 2, 358, 24, 388, 387, 386],⟨areaIndex (0,1,7),true,(51629/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[336, 352, 12, 8, 389, 388, 387],⟨areaIndex (0,1,8),true,(129273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[337, 353, 13, 9, 31, 41, 376],⟨areaIndex (0,5,8),true,(10599/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(10599/40000)⟩, ⟨areaIndex (0,1,8),true,(129273/1000000)⟩, ⟨areaIndex (0,1,7),true,(51629/500000)⟩,
   ⟨areaIndex (5,7,8),true,(38253/200000)⟩, ⟨areaIndex (3,7,8),true,(49819/500000)⟩, ⟨areaIndex (3,4,7),true,(104987/250000)⟩,
   ⟨areaIndex (0,7,8),true,(44873/250000)⟩, ⟨areaIndex (0,3,7),true,(217911/1000000)⟩, ⟨areaIndex (4,5,7),true,(50423/500000)⟩,
   ⟨areaIndex (2,8,9),true,(152659/1000000)⟩, ⟨areaIndex (2,3,8),true,(1273/10000)⟩, ⟨areaIndex (1,7,8),true,(34771/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[338, 354, 14, 10, 12, 370, 367],⟨areaIndex (1,5,8),true,(71001/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[309, 353, 40, 11, 339, 34],⟨areaIndex (2,4,8),false,(31811/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 32, 359, 363, 31, 22],⟨areaIndex (0,2,7),true,(23579/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[1, 33, 360, 364, 40, 19],⟨areaIndex (1,2,7),true,(9771/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[2, 34, 361, 365, 366, 357, 354],⟨areaIndex (3,7,9),true,(30047/250000)⟩⟩, .regular ⟨.polynomial 30,[362, 9],⟨areaIndex (2,3,4),true,(21859/31250)⟩⟩,
   .regular ⟨.polynomial 31,[363, 10],⟨areaIndex (2,3,5),true,(21859/31250)⟩⟩, .regular ⟨.polynomial 32,[4, 14, 34],⟨areaIndex (0,2,3),true,(435689/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 14, 365],⟨areaIndex (0,2,8),true,(45851/125000)⟩⟩, .regular ⟨.polynomial 35,[387, 9, 361],⟨areaIndex (0,3,5),true,(18039/40000)⟩⟩,
   .regular ⟨.polynomial 55,[6, 38, 37],⟨areaIndex (1,2,3),true,(376817/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 22, 368],⟨areaIndex (1,2,8),true,(164897/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(164897/500000)⟩, ⟨areaIndex (1,2,3),true,(376817/1000000)⟩, ⟨areaIndex (0,3,5),true,(18039/40000)⟩,
   ⟨areaIndex (0,2,8),true,(45851/125000)⟩, ⟨areaIndex (0,2,3),true,(435689/1000000)⟩, ⟨areaIndex (2,3,5),true,(21859/31250)⟩,
   ⟨areaIndex (2,3,4),true,(21859/31250)⟩, ⟨areaIndex (3,7,9),true,(30047/250000)⟩, ⟨areaIndex (1,2,7),true,(9771/100000)⟩,
   ⟨areaIndex (0,2,7),true,(23579/250000)⟩, ⟨areaIndex (2,4,8),false,(31811/50000)⟩, ⟨areaIndex (1,5,8),true,(71001/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 37,[371, 369, 15],⟨areaIndex (2,5,8),true,(75453/200000)⟩⟩, .regular ⟨.polynomial 57,[42, 370, 4, 374, 11],⟨areaIndex (0,2,7),true,(23611/250000)⟩⟩,
   .regular ⟨.polynomial 49,[3, 47, 26, 8, 322],⟨areaIndex (1,2,4),true,(169773/500000)⟩⟩, .regular ⟨.polynomial 50,[0, 372, 3, 376, 13],⟨areaIndex (1,2,7),true,(97841/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[8, 369, 34, 378, 354],⟨areaIndex (0,3,9),true,(188693/1000000)⟩⟩, .regular ⟨.polynomial 51,[388, 12, 45, 370, 32],⟨areaIndex (1,3,9),true,(3983/20000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 373, 385, 12, 359],⟨areaIndex (2,4,5),true,(5899/50000)⟩⟩, .regular ⟨.polynomial 41,[407, 12, 9, 31, 359],⟨areaIndex (0,2,5),true,(237291/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[373, 11, 33, 398, 382, 45, 358],⟨areaIndex (0,8,9),true,(193089/1000000)⟩⟩, .regular ⟨.polynomial 11,[382, 353, 378, 392, 35, 49, 364],⟨areaIndex (4,7,8),true,(48299/250000)⟩⟩,
   .regular ⟨.polynomial 56,[14, 389, 16, 410, 40, 34, 362],⟨areaIndex (0,2,4),true,(140243/500000)⟩⟩, .regular ⟨.polynomial 42,[18, 8, 388, 17, 5, 384, 359],⟨areaIndex (1,3,7),true,(38937/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(38937/250000)⟩, ⟨areaIndex (0,2,4),true,(140243/500000)⟩, ⟨areaIndex (4,7,8),true,(48299/250000)⟩,
   ⟨areaIndex (0,8,9),true,(193089/1000000)⟩, ⟨areaIndex (0,2,5),true,(237291/1000000)⟩, ⟨areaIndex (2,4,5),true,(5899/50000)⟩,
   ⟨areaIndex (1,3,9),true,(3983/20000)⟩, ⟨areaIndex (0,3,9),true,(188693/1000000)⟩, ⟨areaIndex (1,2,7),true,(97841/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(169773/500000)⟩, ⟨areaIndex (0,2,7),true,(23611/250000)⟩, ⟨areaIndex (2,5,8),true,(75453/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 17,[395, 381, 378, 8, 356, 385, 330],⟨areaIndex (2,3,7),true,(3859/31250)⟩⟩, .regular ⟨.polynomial 43,[14, 33, 395, 386, 37, 30, 333],⟨areaIndex (1,4,7),true,(139253/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 375, 16, 40, 6, 380, 334],⟨areaIndex (0,4,8),true,(51491/200000)⟩⟩, .regular ⟨.polynomial 52,[418, 22, 19, 392, 417, 383, 370],⟨areaIndex (0,7,9),true,(97439/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 393, 399, 384, 13, 23, 371],⟨areaIndex (4,7,9),true,(247501/1000000)⟩⟩, .regular ⟨.polynomial 45,[384, 38, 10, 379, 22, 376, 367],⟨areaIndex (5,8,9),true,(104643/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 37, 5],⟨areaIndex (0,2,3),true,(435843/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 37, 388],⟨areaIndex (0,2,8),true,(45867/125000)⟩⟩,
   .regular ⟨.polynomial 53,[18, 4, 388],⟨areaIndex (0,2,9),true,(284883/1000000)⟩⟩, .regular ⟨.polynomial 46,[411, 6, 387],⟨areaIndex (0,3,4),true,(88691/200000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 10, 9],⟨areaIndex (1,2,3),true,(377077/1000000)⟩⟩, .regular ⟨.polynomial 54,[19, 46, 392],⟨areaIndex (1,2,8),true,(13197/40000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(13197/40000)⟩, ⟨areaIndex (1,2,3),true,(377077/1000000)⟩, ⟨areaIndex (0,3,4),true,(88691/200000)⟩,
   ⟨areaIndex (0,2,9),true,(284883/1000000)⟩, ⟨areaIndex (0,2,8),true,(45867/125000)⟩, ⟨areaIndex (0,2,3),true,(435843/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(104643/1000000)⟩, ⟨areaIndex (4,7,9),true,(247501/1000000)⟩, ⟨areaIndex (0,7,9),true,(97439/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(51491/200000)⟩, ⟨areaIndex (1,4,7),true,(139253/500000)⟩, ⟨areaIndex (2,3,7),true,(3859/31250)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[374, 11, 397],⟨areaIndex (3,4,7),false,(645697/1000000)⟩⟩, .regular ⟨.polynomial 23,[398, 394, 15],⟨areaIndex (2,4,8),true,(94799/250000)⟩⟩,
   .regular ⟨.polynomial 24,[399, 394, 9],⟨areaIndex (2,4,9),true,(433501/1000000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (1,2,5),true,(377077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[384, 394, 13, 418, 42, 16, 14],⟨areaIndex (1,7,8),true,(13923/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[385, 395, 14, 419, 10, 35],⟨areaIndex (2,3,8),true,(127403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[386, 396, 15, 420, 9, 404, 3],⟨areaIndex (2,8,9),true,(76371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[386, 18, 19, 27, 410, 24, 398],⟨areaIndex (4,5,7),true,(1576/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[386, 400, 409, 28, 434, 13, 27],⟨areaIndex (0,3,7),true,(218163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[387, 401, 410, 29, 46, 13, 24],⟨areaIndex (0,7,8),true,(179809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[388, 402, 411, 30, 417, 40, 399],⟨areaIndex (3,4,7),true,(419953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[389, 403, 412, 31, 379, 5, 397],⟨areaIndex (3,7,8),true,(19931/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(19931/200000)⟩, ⟨areaIndex (3,4,7),true,(419953/1000000)⟩, ⟨areaIndex (0,7,8),true,(179809/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(218163/1000000)⟩, ⟨areaIndex (4,5,7),true,(1576/15625)⟩, ⟨areaIndex (2,8,9),true,(76371/500000)⟩,
   ⟨areaIndex (2,3,8),true,(127403/1000000)⟩, ⟨areaIndex (1,7,8),true,(13923/100000)⟩, ⟨areaIndex (1,2,5),true,(377077/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(433501/1000000)⟩, ⟨areaIndex (2,4,8),true,(94799/250000)⟩, ⟨areaIndex (3,4,7),false,(645697/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[390, 404, 413, 32, 47, 35, 18],⟨areaIndex (5,7,8),true,(95677/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[387, 403, 11, 7, 440, 439, 438],⟨areaIndex (0,1,8),true,(129291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[388, 404, 12, 8, 30, 40, 427],⟨areaIndex (0,5,8),true,(66501/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[389, 405, 13, 9, 11, 421, 418],⟨areaIndex (1,5,8),true,(355147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[360, 404, 39, 10, 390, 33],⟨areaIndex (2,4,8),false,(6361/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 31, 410, 414, 30, 21],⟨areaIndex (0,2,7),true,(18931/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[1, 32, 411, 415, 39, 18],⟨areaIndex (1,2,7),true,(48939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[2, 33, 412, 416, 417, 408, 405],⟨areaIndex (3,7,9),true,(120193/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[413, 8],⟨areaIndex (2,3,4),true,(139901/200000)⟩⟩, .regular ⟨.polynomial 31,[414, 9],⟨areaIndex (2,3,5),true,(139901/200000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 13, 33],⟨areaIndex (0,2,3),true,(218153/500000)⟩⟩, .regular ⟨.polynomial 33,[5, 13, 416],⟨areaIndex (0,2,8),true,(45933/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(45933/125000)⟩, ⟨areaIndex (0,2,3),true,(218153/500000)⟩, ⟨areaIndex (2,3,5),true,(139901/200000)⟩,
   ⟨areaIndex (2,3,4),true,(139901/200000)⟩, ⟨areaIndex (3,7,9),true,(120193/1000000)⟩, ⟨areaIndex (1,2,7),true,(48939/500000)⟩,
   ⟨areaIndex (0,2,7),true,(18931/200000)⟩, ⟨areaIndex (2,4,8),false,(6361/10000)⟩, ⟨areaIndex (1,5,8),true,(355147/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(66501/250000)⟩, ⟨areaIndex (0,1,8),true,(129291/1000000)⟩, ⟨areaIndex (5,7,8),true,(95677/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 35,[438, 9, 412],⟨areaIndex (0,3,5),true,(113001/250000)⟩⟩, .regular ⟨.polynomial 55,[6, 37, 36],⟨areaIndex (1,2,3),true,(188557/500000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 21, 419],⟨areaIndex (1,2,8),true,(82527/250000)⟩⟩, .regular ⟨.polynomial 37,[422, 420, 14],⟨areaIndex (2,5,8),true,(188677/500000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 421, 4, 425, 11],⟨areaIndex (0,2,7),true,(23683/250000)⟩⟩, .regular ⟨.polynomial 49,[3, 46, 25, 8, 373],⟨areaIndex (1,2,4),true,(169933/500000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 423, 3, 427, 13],⟨areaIndex (1,2,7),true,(3061/31250)⟩⟩, .regular ⟨.polynomial 5,[8, 420, 33, 429, 405],⟨areaIndex (0,3,9),true,(9451/50000)⟩⟩,
   .regular ⟨.polynomial 51,[439, 12, 44, 421, 31],⟨areaIndex (1,3,9),true,(24901/125000)⟩⟩, .regular ⟨.polynomial 40,[3, 424, 436, 12, 410],⟨areaIndex (2,4,5),true,(23603/200000)⟩⟩,
   .regular ⟨.polynomial 41,[458, 12, 9, 30, 410],⟨areaIndex (0,2,5),true,(29729/125000)⟩⟩, .regular ⟨.polynomial 10,[424, 11, 32, 449, 433, 44, 409],⟨areaIndex (0,8,9),true,(1209/6250)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(1209/6250)⟩, ⟨areaIndex (0,2,5),true,(29729/125000)⟩, ⟨areaIndex (2,4,5),true,(23603/200000)⟩,
   ⟨areaIndex (1,3,9),true,(24901/125000)⟩, ⟨areaIndex (0,3,9),true,(9451/50000)⟩, ⟨areaIndex (1,2,7),true,(3061/31250)⟩,
   ⟨areaIndex (1,2,4),true,(169933/500000)⟩, ⟨areaIndex (0,2,7),true,(23683/250000)⟩, ⟨areaIndex (2,5,8),true,(188677/500000)⟩,
   ⟨areaIndex (1,2,8),true,(82527/250000)⟩, ⟨areaIndex (1,2,3),true,(188557/500000)⟩, ⟨areaIndex (0,3,5),true,(113001/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 11,[433, 404, 429, 443, 34, 48, 415],⟨areaIndex (4,7,8),true,(193293/1000000)⟩⟩, .regular ⟨.polynomial 56,[14, 440, 16, 461, 39, 33, 413],⟨areaIndex (0,2,4),true,(281149/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 8, 439, 17, 5, 435, 410],⟨areaIndex (1,3,7),true,(155807/1000000)⟩⟩, .regular ⟨.polynomial 17,[446, 432, 429, 8, 407, 436, 381],⟨areaIndex (2,3,7),true,(123503/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 32, 446, 437, 36, 29, 384],⟨areaIndex (1,4,7),true,(139349/500000)⟩⟩, .regular ⟨.polynomial 44,[18, 426, 16, 39, 6, 431, 385],⟨areaIndex (0,4,8),true,(51619/200000)⟩⟩,
   .regular ⟨.polynomial 45,[433, 35, 8, 428, 20, 425, 416],⟨areaIndex (5,8,9),true,(104657/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 34, 3],⟨areaIndex (0,2,3),true,(218199/500000)⟩⟩,
   .regular ⟨.polynomial 58,[15, 34, 437],⟨areaIndex (0,2,8),true,(367541/1000000)⟩⟩, .regular ⟨.polynomial 46,[459, 3, 435],⟨areaIndex (0,3,4),true,(88819/200000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 7, 6],⟨areaIndex (1,2,3),true,(188631/500000)⟩⟩, .regular ⟨.polynomial 54,[16, 42, 440],⟨areaIndex (1,2,8),true,(165091/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(165091/500000)⟩, ⟨areaIndex (1,2,3),true,(188631/500000)⟩, ⟨areaIndex (0,3,4),true,(88819/200000)⟩,
   ⟨areaIndex (0,2,8),true,(367541/1000000)⟩, ⟨areaIndex (0,2,3),true,(218199/500000)⟩, ⟨areaIndex (5,8,9),true,(104657/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(51619/200000)⟩, ⟨areaIndex (1,4,7),true,(139349/500000)⟩, ⟨areaIndex (2,3,7),true,(123503/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(155807/1000000)⟩, ⟨areaIndex (0,2,4),true,(281149/1000000)⟩, ⟨areaIndex (4,7,8),true,(193293/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 47,[422, 8, 445],⟨areaIndex (3,4,7),false,(322841/500000)⟩⟩, .regular ⟨.polynomial 23,[446, 442, 12],⟨areaIndex (2,4,8),true,(379293/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (1,2,5),true,(188631/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[431, 441, 9, 465, 89, 12, 10],⟨areaIndex (1,7,8),true,(13931/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[432, 442, 10, 466, 8, 31],⟨areaIndex (2,3,8),true,(31867/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[432, 13, 14, 22, 456, 19, 444],⟨areaIndex (4,5,7),true,(807/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[432, 446, 455, 23, 480, 10, 22],⟨areaIndex (0,3,7),true,(54579/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[433, 447, 456, 24, 41, 10, 19],⟨areaIndex (0,7,8),true,(35999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[434, 448, 457, 25, 463, 35, 445],⟨areaIndex (3,4,7),true,(83991/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[435, 449, 458, 26, 425, 4, 443],⟨areaIndex (3,7,8),true,(49833/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[436, 450, 459, 27, 42, 30, 15],⟨areaIndex (5,7,8),true,(191401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[433, 449, 9, 6, 24, 34, 472],⟨areaIndex (0,5,8),true,(53311/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(53311/200000)⟩, ⟨areaIndex (5,7,8),true,(191401/1000000)⟩, ⟨areaIndex (3,7,8),true,(49833/500000)⟩,
   ⟨areaIndex (3,4,7),true,(83991/200000)⟩, ⟨areaIndex (0,7,8),true,(35999/200000)⟩, ⟨areaIndex (0,3,7),true,(54579/250000)⟩,
   ⟨areaIndex (4,5,7),true,(807/8000)⟩, ⟨areaIndex (2,3,8),true,(31867/250000)⟩, ⟨areaIndex (1,7,8),true,(13931/100000)⟩,
   ⟨areaIndex (1,2,5),true,(188631/500000)⟩, ⟨areaIndex (2,4,8),true,(379293/1000000)⟩, ⟨areaIndex (3,4,7),false,(322841/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[404, 448, 32, 7, 434, 26],⟨areaIndex (2,4,8),false,(25441/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[0, 24, 454, 458, 23, 16],⟨areaIndex (0,2,7),true,(94851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[1, 25, 455, 459, 32, 14],⟨areaIndex (1,2,7),true,(48987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[2, 26, 456, 460, 461, 452, 449],⟨areaIndex (3,7,9),true,(120197/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[457, 6],⟨areaIndex (2,3,4),true,(174879/250000)⟩⟩, .regular ⟨.polynomial 31,[458, 7],⟨areaIndex (2,3,5),true,(174879/250000)⟩⟩,
   .regular ⟨.polynomial 32,[4, 11, 26],⟨areaIndex (0,2,3),true,(43667/100000)⟩⟩, .regular ⟨.polynomial 33,[5, 11, 460],⟨areaIndex (0,2,8),true,(183923/500000)⟩⟩,
   .regular ⟨.polynomial 35,[482, 8, 456],⟨areaIndex (0,3,5),true,(90511/200000)⟩⟩, .regular ⟨.polynomial 55,[6, 30, 29],⟨areaIndex (1,2,3),true,(94321/250000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 18, 463],⟨areaIndex (1,2,8),true,(82571/250000)⟩⟩, .regular ⟨.polynomial 37,[466, 464, 12],⟨areaIndex (2,5,8),true,(377401/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(377401/1000000)⟩, ⟨areaIndex (1,2,8),true,(82571/250000)⟩, ⟨areaIndex (1,2,3),true,(94321/250000)⟩,
   ⟨areaIndex (0,3,5),true,(90511/200000)⟩, ⟨areaIndex (0,2,8),true,(183923/500000)⟩, ⟨areaIndex (0,2,3),true,(43667/100000)⟩,
   ⟨areaIndex (2,3,5),true,(174879/250000)⟩, ⟨areaIndex (2,3,4),true,(174879/250000)⟩, ⟨areaIndex (3,7,9),true,(120197/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(48987/500000)⟩, ⟨areaIndex (0,2,7),true,(94851/1000000)⟩, ⟨areaIndex (2,4,8),false,(25441/40000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 57,[34, 465, 4, 469, 11],⟨areaIndex (0,2,7),true,(5931/62500)⟩⟩, .regular ⟨.polynomial 49,[3, 39, 22, 8, 417],⟨areaIndex (1,2,4),true,(6801/20000)⟩⟩,
   .regular ⟨.polynomial 50,[0, 467, 3, 471, 13],⟨areaIndex (1,2,7),true,(3063/31250)⟩⟩, .regular ⟨.polynomial 5,[8, 464, 29, 473, 449],⟨areaIndex (0,3,9),true,(189207/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[483, 12, 37, 465, 27],⟨areaIndex (1,3,9),true,(99621/500000)⟩⟩, .regular ⟨.polynomial 40,[3, 468, 480, 12, 454],⟨areaIndex (2,4,5),true,(23607/200000)⟩⟩,
   .regular ⟨.polynomial 41,[502, 12, 9, 27, 454],⟨areaIndex (0,2,5),true,(238127/1000000)⟩⟩, .regular ⟨.polynomial 11,[476, 447, 472, 486, 29, 40, 458],⟨areaIndex (4,7,8),true,(193347/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 6, 481, 15, 3, 477, 452],⟨areaIndex (1,3,7),true,(77921/500000)⟩⟩, .regular ⟨.polynomial 17,[488, 474, 471, 6, 449, 478, 423],⟨areaIndex (2,3,7),true,(15439/125000)⟩⟩,
   .regular ⟨.polynomial 43,[12, 28, 488, 479, 31, 25, 426],⟨areaIndex (1,4,7),true,(34851/125000)⟩⟩, .regular ⟨.polynomial 44,[16, 468, 14, 33, 4, 473, 427],⟨areaIndex (0,4,8),true,(129221/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(129221/500000)⟩, ⟨areaIndex (1,4,7),true,(34851/125000)⟩, ⟨areaIndex (2,3,7),true,(15439/125000)⟩,
   ⟨areaIndex (1,3,7),true,(77921/500000)⟩, ⟨areaIndex (4,7,8),true,(193347/1000000)⟩, ⟨areaIndex (0,2,5),true,(238127/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(23607/200000)⟩, ⟨areaIndex (1,3,9),true,(99621/500000)⟩, ⟨areaIndex (0,3,9),true,(189207/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(3063/31250)⟩, ⟨areaIndex (1,2,4),true,(6801/20000)⟩, ⟨areaIndex (0,2,7),true,(5931/62500)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 52,[511, 20, 17, 485, 510, 476, 463],⟨areaIndex (0,7,9),true,(24393/250000)⟩⟩, .regular ⟨.polynomial 19,[20, 486, 492, 477, 11, 21, 464],⟨areaIndex (4,7,9),true,(61899/250000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 31, 4],⟨areaIndex (0,2,3),true,(109181/250000)⟩⟩, .regular ⟨.polynomial 53,[14, 2, 479],⟨areaIndex (0,2,9),true,(71367/250000)⟩⟩,
   .regular ⟨.polynomial 46,[502, 4, 478],⟨areaIndex (0,3,4),true,(222221/500000)⟩⟩, .regular ⟨.polynomial 22,[14, 8, 7],⟨areaIndex (1,2,3),true,(37737/100000)⟩⟩,
   .regular ⟨.polynomial 54,[15, 38, 483],⟨areaIndex (1,2,8),true,(165163/500000)⟩⟩, .regular ⟨.polynomial 59,[16, 492, 483],⟨areaIndex (1,2,9),true,(17751/62500)⟩⟩,
   .regular ⟨.polynomial 47,[466, 10, 489],⟨areaIndex (3,4,7),false,(645673/1000000)⟩⟩, .regular ⟨.polynomial 23,[490, 486, 13],⟨areaIndex (2,4,8),true,(379347/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[491, 486, 8],⟨areaIndex (2,4,9),true,(108399/250000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (3,4,5),false,(75121/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(75121/250000)⟩, ⟨areaIndex (2,4,9),true,(108399/250000)⟩, ⟨areaIndex (2,4,8),true,(379347/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(645673/1000000)⟩, ⟨areaIndex (1,2,9),true,(17751/62500)⟩, ⟨areaIndex (1,2,8),true,(165163/500000)⟩,
   ⟨areaIndex (1,2,3),true,(37737/100000)⟩, ⟨areaIndex (0,3,4),true,(222221/500000)⟩, ⟨areaIndex (0,2,9),true,(71367/250000)⟩,
   ⟨areaIndex (0,2,3),true,(109181/250000)⟩, ⟨areaIndex (4,7,9),true,(61899/250000)⟩, ⟨areaIndex (0,7,9),true,(24393/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[476, 486, 12, 510, 9, 31],⟨areaIndex (2,3,8),true,(25501/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[477, 487, 13, 511, 9, 495, 2],⟨areaIndex (2,8,9),true,(152819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[476, 490, 499, 23, 505, 33, 487],⟨areaIndex (3,4,7),true,(419957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, false⟩,[443, 487, 27, 2, 473, 21],⟨areaIndex (2,4,8),false,(317991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[0, 20, 493, 497, 26, 9],⟨areaIndex (1,2,7),true,(98029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[1, 21, 494, 498, 499, 490, 487],⟨areaIndex (3,7,9),true,(60099/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(60099/500000)⟩, ⟨areaIndex (1,2,7),true,(98029/1000000)⟩, ⟨areaIndex (2,4,8),false,(317991/500000)⟩,
   ⟨areaIndex (3,4,7),true,(419957/1000000)⟩, ⟨areaIndex (2,8,9),true,(152819/1000000)⟩, ⟨areaIndex (2,3,8),true,(25501/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(222221/500000)⟩,
   ⟨areaIndex (0,3,5),true,(90511/200000)⟩, ⟨areaIndex (0,3,9),true,(189207/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(37737/100000)⟩, ⟨areaIndex (1,2,7),true,(98029/1000000)⟩, ⟨areaIndex (1,2,8),true,(165163/500000)⟩,
   ⟨areaIndex (1,2,9),true,(17751/62500)⟩, ⟨areaIndex (1,3,4),true,(708647/1000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,7),true,(77921/500000)⟩, ⟨areaIndex (1,3,9),true,(99621/500000)⟩, ⟨areaIndex (1,4,7),true,(34851/125000)⟩,
   ⟨areaIndex (1,4,8),false,(681731/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(174879/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(379347/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(152819/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(75121/250000)⟩, ⟨areaIndex (3,4,7),true,(419957/1000000)⟩, ⟨areaIndex (3,4,7),false,(645673/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(60099/500000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage0
