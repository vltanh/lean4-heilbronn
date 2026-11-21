module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppppStage0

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
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(875022699023/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(99826484101/125000000000)⟩, ⟨areaIndex (2,3,4),false,(26943259/31250000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (1,2,9),false,(280456902717/500000000000)⟩, ⟨areaIndex (1,2,8),false,(648249411/976562500)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,4),false,(50676936293/62500000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(303160182401/500000000000)⟩,
   ⟨areaIndex (1,3,4),true,(708647/1000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(3975791689/31250000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(7812690811/31250000000)⟩, ⟨areaIndex (0,2,3),true,(169588353821/500000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(47300152209/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (648249411/976562500) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (50676936293/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (3975791689/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨4,1,2,3,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 0 2 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 8 2 3 4 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 4 1 3 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 7 1 3 4 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 7 2 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 4 9 0 2 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,2,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,2,3,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,4,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (4,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (0,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (2,4,8) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,4,7) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 3 2 4 7 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 7 1 2 3 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 9 2 3 7 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 7 9 0 1 2 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 7 9 1 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,3,7)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,3) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 3 2 4 8 9

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 5 0 2 3 4

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 4 1 3 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 2 7 0 1 3 4

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,4,8,9)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (1,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (2,3,4,8)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def terms72 : SignedPoly := [((-1),[(0,4,9),(4,7,9)]), ((1023/1000),[(0,4,9)]), ((-1023/1000),[(0,4,7)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 0) (c := 1) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation73 : Relation := .fan (1,4,9) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (2,3,4) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 2 7 1 4 5 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 2 8 0 1 7 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 3 8 0 1 4 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 3 8 1 2 4 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 8 9 0 1 2 4

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 8 9 0 1 3 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (2,5,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def terms86 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation87 : Relation := .fan (4,7,9) 8

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,2,7,8,9⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,0,2,4,7⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .plucker ⟨8,2,4,7,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .plucker ⟨9,0,1,7,8⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨9,0,3,7,8⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨9,0,4,7,8⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨9,1,2,4,8⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨9,1,2,7,8⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨9,1,3,7,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨9,2,3,7,8⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 0 1 2 3 4 8

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .six 0 3 1 2 4 9

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .six 0 3 1 2 7 9

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .six 0 3 1 4 8 9

def clause111 : Clause := [(relation111.index facts false).getD []]

def relation112 : Relation := .six 0 3 2 4 7 8

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .six 0 3 2 7 8 9

def clause113 : Clause := [(relation113.index facts false).getD []]

def relation114 : Relation := .six 0 3 4 7 8 9

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 0 8 1 2 4 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 0 9 2 4 7 8

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .six 1 7 0 2 8 9

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 1 8 0 3 7 9

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 2 3 0 1 7 9

def clause119 : Clause := [(relation119.index facts true).getD []]

def relation120 : Relation := .six 2 4 0 7 8 9

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 2 7 0 1 4 9

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 2 7 0 3 4 8

def clause122 : Clause := [(relation122.index facts true).getD []]

def relation123 : Relation := .six 2 7 0 3 8 9

def clause123 : Clause := [(relation123.index facts true).getD []]

def relation124 : Relation := .six 2 9 0 3 4 8

def clause124 : Clause := [(relation124.index facts true).getD []]

def relation125 : Relation := .six 3 4 0 2 7 8

def clause125 : Clause := [(relation125.index facts false).getD []]

def relation126 : Relation := .six 3 7 1 2 4 5

def clause126 : Clause := [(relation126.index facts false).getD []]

def relation127 : Relation := .six 3 8 0 1 2 4

def clause127 : Clause := [(relation127.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122, clause123, clause124, clause125, clause126, clause127]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation123 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation124 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation125 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation126 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation127 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[42, 40, 13],⟨areaIndex (0,4,9),true,(12529/40000)⟩⟩, .regular ⟨.polynomial 1,[6, 34, 21],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 28],⟨areaIndex (3,4,7),false,(135237/200000)⟩⟩, .regular ⟨.polynomial 3,[4, 25, 16],⟨areaIndex (2,4,8),false,(153153/250000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 28, 52, 41, 15],⟨areaIndex (1,2,4),true,(96753/500000)⟩⟩, .regular ⟨.polynomial 5,[33, 29, 32, 30, 7],⟨areaIndex (2,8,9),true,(104953/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[32, 0, 30, 29, 2],⟨areaIndex (2,7,9),true,(15161/125000)⟩⟩, .regular ⟨.polynomial 7,[62, 27, 52, 43, 17],⟨areaIndex (1,3,8),true,(98739/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 25, 42, 27, 5],⟨areaIndex (1,3,9),true,(22051/200000)⟩⟩, .regular ⟨.polynomial 9,[57, 30, 52, 39, 19],⟨areaIndex (2,4,5),true,(105933/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 23, 9, 35, 11],⟨areaIndex (0,4,8),true,(6927/50000)⟩⟩, .regular ⟨.polynomial 11,[6, 31, 47, 36, 13],⟨areaIndex (1,4,8),true,(62547/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(62547/250000)⟩, ⟨areaIndex (0,4,8),true,(6927/50000)⟩, ⟨areaIndex (2,4,5),true,(105933/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(22051/200000)⟩, ⟨areaIndex (1,3,8),true,(98739/1000000)⟩, ⟨areaIndex (2,7,9),true,(15161/125000)⟩,
   ⟨areaIndex (2,8,9),true,(104953/1000000)⟩, ⟨areaIndex (1,2,4),true,(96753/500000)⟩, ⟨areaIndex (2,4,8),false,(153153/250000)⟩,
   ⟨areaIndex (3,4,7),false,(135237/200000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,4,9),true,(12529/40000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 31, 48, 36, 14],⟨areaIndex (1,4,9),true,(118257/200000)⟩⟩, .regular ⟨.polynomial 13,[43, 26, 38, 32, 14],⟨areaIndex (3,4,8),true,(113307/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 45, 38, 66, 13, 53, 25],⟨areaIndex (1,4,7),true,(42119/250000)⟩⟩, .regular ⟨.polynomial 15,[34, 53, 39, 7, 42, 3, 17],⟨areaIndex (1,8,9),true,(136559/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[42, 0, 39, 3, 41, 47, 22],⟨areaIndex (4,7,8),true,(33387/200000)⟩⟩, .regular ⟨.polynomial 17,[62, 41, 33, 65, 61, 42, 19],⟨areaIndex (0,8,9),true,(1649/12500)⟩⟩,
   .regular ⟨.polynomial 18,[35, 13, 49, 48, 9, 44, 19],⟨areaIndex (1,3,7),true,(116191/1000000)⟩⟩, .regular ⟨.polynomial 19,[55, 42, 5, 58, 11, 45, 17],⟨areaIndex (2,3,7),true,(60443/500000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 37, 33, 0, 44, 38, 17],⟨areaIndex (2,8,9),true,(150449/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 34, 66, 45, 67, 40, 30],⟨areaIndex (2,3,8),true,(138651/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 45, 46, 40, 49, 5, 24],⟨areaIndex (7,8,9),true,(6431/62500)⟩⟩, .regular ⟨.polynomial 23,[70, 64, 16],⟨areaIndex (0,2,9),true,(38411/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(38411/125000)⟩, ⟨areaIndex (7,8,9),true,(6431/62500)⟩, ⟨areaIndex (2,3,8),true,(138651/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(150449/1000000)⟩, ⟨areaIndex (2,3,7),true,(60443/500000)⟩, ⟨areaIndex (1,3,7),true,(116191/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1649/12500)⟩, ⟨areaIndex (4,7,8),true,(33387/200000)⟩, ⟨areaIndex (1,8,9),true,(136559/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(42119/250000)⟩, ⟨areaIndex (3,4,8),true,(113307/1000000)⟩, ⟨areaIndex (1,4,9),true,(118257/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[63, 5, 4],⟨areaIndex (1,2,3),true,(330077/1000000)⟩⟩, .regular ⟨.polynomial 25,[31, 28, 49],⟨areaIndex (1,2,4),false,(761219/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[52, 49, 9],⟨areaIndex (2,4,8),true,(70587/200000)⟩⟩, .regular ⟨.polynomial 27,[28, 6, 40],⟨areaIndex (2,4,8),false,(555163/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 29, 41],⟨areaIndex (2,8,9),false,(352677/1000000)⟩⟩, .regular ⟨.polynomial 28,[15, 47, 12],⟨areaIndex (3,4,7),true,(186621/500000)⟩⟩,
   .regular ⟨.polynomial 29,[13, 43, 7],⟨areaIndex (4,7,9),true,(362831/1000000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(330077/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[53],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[43, 19, 22, 78, 88, 69],⟨areaIndex (1,3,8),true,(12867/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[44, 20, 23, 79, 86, 15, 19],⟨areaIndex (1,7,8),true,(52673/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[45, 21, 24, 80, 85, 26, 22],⟨areaIndex (1,8,9),true,(759/5000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(759/5000)⟩, ⟨areaIndex (1,7,8),true,(52673/500000)⟩, ⟨areaIndex (1,3,8),true,(12867/125000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(330077/1000000)⟩, ⟨areaIndex (4,7,9),true,(362831/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(186621/500000)⟩, ⟨areaIndex (2,8,9),false,(352677/1000000)⟩, ⟨areaIndex (2,4,8),false,(555163/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70587/200000)⟩, ⟨areaIndex (1,2,4),false,(761219/1000000)⟩, ⟨areaIndex (1,2,3),true,(330077/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[46, 22, 25, 81, 12, 63, 60],⟨areaIndex (2,8,9),true,(9487/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[44, 60, 2, 76, 28, 64, 53],⟨areaIndex (3,7,9),true,(95417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[44, 31, 69, 77, 93, 87, 82],⟨areaIndex (0,3,7),true,(9421/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[45, 32, 70, 78, 90, 85, 21],⟨areaIndex (0,7,8),true,(131361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[46, 33, 71, 79, 6, 18, 56],⟨areaIndex (3,7,8),true,(102717/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[47, 34, 72, 80, 73, 31, 55],⟨areaIndex (4,5,7),true,(97889/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[47, 28, 30, 8, 73, 4, 11],⟨areaIndex (7,8,9),true,(62367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 13, 69, 23, 99, 98, 97],⟨areaIndex (0,1,7),true,(5161/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[46, 30, 17, 22, 100, 99, 98],⟨areaIndex (0,1,8),true,(127073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[47, 31, 18, 23, 47],⟨areaIndex (3,4,8),false,(370599/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[18, 29, 69, 72, 76, 24],⟨areaIndex (2,3,7),true,(34871/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[19, 30, 70, 73, 71, 10],⟨areaIndex (2,7,9),true,(74021/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(74021/500000)⟩, ⟨areaIndex (2,3,7),true,(34871/250000)⟩, ⟨areaIndex (3,4,8),false,(370599/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(127073/1000000)⟩, ⟨areaIndex (0,1,7),true,(5161/50000)⟩, ⟨areaIndex (7,8,9),true,(62367/500000)⟩,
   ⟨areaIndex (4,5,7),true,(97889/1000000)⟩, ⟨areaIndex (3,7,8),true,(102717/1000000)⟩, ⟨areaIndex (0,7,8),true,(131361/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(9421/62500)⟩, ⟨areaIndex (3,7,9),true,(95417/1000000)⟩, ⟨areaIndex (2,8,9),true,(9487/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[20, 31, 71, 74, 50, 2],⟨areaIndex (3,4,7),false,(158851/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[50, 18, 1, 75, 50],⟨areaIndex (4,7,9),false,(55757/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[51, 63, 13, 23, 62, 61],⟨areaIndex (0,2,8),false,(664777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[52, 64, 14, 24, 25, 57],⟨areaIndex (1,2,8),false,(146013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[53, 65, 15, 25, 54, 79],⟨areaIndex (2,3,8),false,(84913/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[54, 66, 16, 26, 54],⟨areaIndex (2,4,8),false,(16121/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[55, 67, 17, 27, 84, 73],⟨areaIndex (3,4,8),true,(121917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 38, 14, 0, 85, 8],⟨areaIndex (2,3,8),true,(17369/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 39, 15, 1, 83, 80, 8],⟨areaIndex (2,8,9),true,(50179/250000)⟩⟩, .regular ⟨.polynomial 32,[80, 16],⟨areaIndex (2,3,4),true,(702567/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[81, 17],⟨areaIndex (2,3,5),true,(702567/1000000)⟩⟩, .regular ⟨.polynomial 34,[82, 16],⟨areaIndex (2,4,9),true,(90573/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(90573/125000)⟩, ⟨areaIndex (2,3,5),true,(702567/1000000)⟩, ⟨areaIndex (2,3,4),true,(702567/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(50179/250000)⟩, ⟨areaIndex (2,3,8),true,(17369/125000)⟩, ⟨areaIndex (3,4,8),true,(121917/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(16121/31250)⟩, ⟨areaIndex (2,3,8),false,(84913/250000)⟩, ⟨areaIndex (1,2,8),false,(146013/250000)⟩,
   ⟨areaIndex (0,2,8),false,(664777/1000000)⟩, ⟨areaIndex (4,7,9),false,(55757/100000)⟩, ⟨areaIndex (3,4,7),false,(158851/250000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[107, 21, 13],⟨areaIndex (0,2,3),true,(19161/50000)⟩⟩, .regular ⟨.polynomial 36,[108, 21, 84],⟨areaIndex (0,2,8),true,(317361/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[101, 27, 85],⟨areaIndex (1,2,8),true,(145673/500000)⟩⟩, .regular ⟨.polynomial 38,[102, 94, 15],⟨areaIndex (1,2,9),true,(167021/500000)⟩⟩,
   .regular ⟨.polynomial 2,[66, 17, 90],⟨areaIndex (3,4,7),false,(629701/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 91, 88],⟨areaIndex (4,7,8),false,(20617/62500)⟩⟩,
   .regular ⟨.polynomial 3,[67, 9, 79],⟨areaIndex (2,4,8),false,(7889/15625)⟩⟩, .regular ⟨.polynomial 40,[12, 26, 50],⟨areaIndex (3,4,7),true,(391569/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[124, 55, 122, 4, 42],⟨areaIndex (0,1,9),true,(5931/50000)⟩⟩, .regular ⟨.polynomial 42,[117, 92, 7, 95, 2],⟨areaIndex (0,2,7),true,(52253/500000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 10, 6, 60, 70],⟨areaIndex (1,2,4),true,(39221/125000)⟩⟩, .regular ⟨.polynomial 44,[0, 94, 8, 97, 4],⟨areaIndex (1,2,7),true,(111459/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(111459/1000000)⟩, ⟨areaIndex (1,2,4),true,(39221/125000)⟩, ⟨areaIndex (0,2,7),true,(52253/500000)⟩,
   ⟨areaIndex (0,1,9),true,(5931/50000)⟩, ⟨areaIndex (3,4,7),true,(391569/1000000)⟩, ⟨areaIndex (2,4,8),false,(7889/15625)⟩,
   ⟨areaIndex (4,7,8),false,(20617/62500)⟩, ⟨areaIndex (3,4,7),false,(629701/1000000)⟩, ⟨areaIndex (1,2,9),true,(167021/500000)⟩,
   ⟨areaIndex (1,2,8),true,(145673/500000)⟩, ⟨areaIndex (0,2,8),true,(317361/1000000)⟩, ⟨areaIndex (0,2,3),true,(19161/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[14, 95, 16, 98, 5],⟨areaIndex (2,3,7),true,(38751/250000)⟩⟩, .regular ⟨.polynomial 6,[99, 16, 13, 96, 6],⟨areaIndex (2,7,9),true,(42609/250000)⟩⟩,
   .regular ⟨.polynomial 7,[129, 19, 119, 110, 84],⟨areaIndex (1,3,8),true,(20943/200000)⟩⟩, .regular ⟨.polynomial 46,[14, 91, 120, 102, 22],⟨areaIndex (0,3,9),true,(130393/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 35, 3, 21, 11],⟨areaIndex (2,3,8),true,(144613/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 22, 113, 50, 79],⟨areaIndex (1,4,8),true,(83613/250000)⟩⟩,
   .regular ⟨.polynomial 12,[7, 97, 114, 18, 80],⟨areaIndex (1,4,9),true,(125879/200000)⟩⟩, .regular ⟨.polynomial 48,[8, 93, 111, 19, 82],⟨areaIndex (2,4,5),true,(23653/200000)⟩⟩,
   .regular ⟨.polynomial 49,[18, 96, 125, 23, 27],⟨areaIndex (0,8,9),true,(70927/500000)⟩⟩, .regular ⟨.polynomial 50,[19, 94, 0, 54, 52],⟨areaIndex (0,4,8),true,(45129/200000)⟩⟩,
   .regular ⟨.polynomial 51,[5, 95, 55, 98, 53],⟨areaIndex (3,4,8),true,(65601/500000)⟩⟩, .regular ⟨.polynomial 52,[19, 99, 47, 110, 54],⟨areaIndex (1,3,9),true,(25623/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(25623/200000)⟩, ⟨areaIndex (3,4,8),true,(65601/500000)⟩, ⟨areaIndex (0,4,8),true,(45129/200000)⟩,
   ⟨areaIndex (0,8,9),true,(70927/500000)⟩, ⟨areaIndex (2,4,5),true,(23653/200000)⟩, ⟨areaIndex (1,4,9),true,(125879/200000)⟩,
   ⟨areaIndex (1,4,8),true,(83613/250000)⟩, ⟨areaIndex (2,3,8),true,(144613/1000000)⟩, ⟨areaIndex (0,3,9),true,(130393/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(20943/200000)⟩, ⟨areaIndex (2,7,9),true,(42609/250000)⟩, ⟨areaIndex (2,3,7),true,(38751/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[110, 9, 107, 120, 57, 65, 18],⟨areaIndex (1,2,3),true,(353623/1000000)⟩⟩, .regular ⟨.polynomial 15,[104, 22, 25, 10, 112, 7, 87],⟨areaIndex (1,8,9),true,(31101/200000)⟩⟩,
   .regular ⟨.polynomial 16,[112, 0, 109, 7, 59, 117, 92],⟨areaIndex (4,7,8),true,(94327/500000)⟩⟩, .regular ⟨.polynomial 17,[132, 27, 103, 135, 11, 60, 89],⟨areaIndex (0,8,9),true,(158501/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50, 17, 119, 30, 4, 114, 89],⟨areaIndex (1,3,7),true,(134223/1000000)⟩⟩, .regular ⟨.polynomial 54,[4, 47, 124, 115, 57, 21, 56],⟨areaIndex (1,4,7),true,(48567/200000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 103, 49, 30, 113, 109, 40],⟨areaIndex (2,3,8),true,(3497/20000)⟩⟩, .regular ⟨.polynomial 56,[147, 48, 29, 122, 46, 17, 39],⟨areaIndex (0,7,9),true,(107477/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 123, 127, 18, 60, 54, 100],⟨areaIndex (5,7,9),true,(288433/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 54, 20],⟨areaIndex (0,2,3),true,(205123/500000)⟩⟩,
   .regular ⟨.polynomial 59,[24, 54, 117],⟨areaIndex (0,2,8),true,(328867/1000000)⟩⟩, .regular ⟨.polynomial 23,[25, 3, 21],⟨areaIndex (0,2,9),true,(382419/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(382419/1000000)⟩, ⟨areaIndex (0,2,8),true,(328867/1000000)⟩, ⟨areaIndex (0,2,3),true,(205123/500000)⟩,
   ⟨areaIndex (5,7,9),true,(288433/1000000)⟩, ⟨areaIndex (0,7,9),true,(107477/1000000)⟩, ⟨areaIndex (2,3,8),true,(3497/20000)⟩,
   ⟨areaIndex (1,4,7),true,(48567/200000)⟩, ⟨areaIndex (1,3,7),true,(134223/1000000)⟩, ⟨areaIndex (0,8,9),true,(158501/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(94327/500000)⟩, ⟨areaIndex (1,8,9),true,(31101/200000)⟩, ⟨areaIndex (1,2,3),true,(353623/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[24, 7, 23],⟨areaIndex (1,2,3),true,(200343/500000)⟩⟩, .regular ⟨.polynomial 25,[103, 100, 37],⟨areaIndex (1,2,4),false,(146127/200000)⟩⟩,
   .regular ⟨.polynomial 60,[26, 129, 24],⟨areaIndex (1,2,9),true,(74979/200000)⟩⟩, .regular ⟨.polynomial 26,[125, 122, 12],⟨areaIndex (2,4,8),true,(187327/500000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 101, 113],⟨areaIndex (2,8,9),false,(165479/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 60, 14],⟨areaIndex (3,4,7),true,(422573/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[15, 115, 59],⟨areaIndex (4,7,9),true,(101597/250000)⟩⟩, .regular ⟨.polynomial 30,[6],⟨areaIndex (1,2,5),true,(200343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[53, 127, 64, 34, 28, 131, 120],⟨areaIndex (3,7,9),true,(98231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[115, 22, 23, 150, 160, 141],⟨areaIndex (1,3,8),true,(106633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[116, 23, 24, 151, 62, 17, 16],⟨areaIndex (1,7,8),true,(3979/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[117, 24, 25, 152, 38, 23, 28],⟨areaIndex (1,8,9),true,(178523/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(178523/1000000)⟩, ⟨areaIndex (1,7,8),true,(3979/31250)⟩, ⟨areaIndex (1,3,8),true,(106633/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(98231/1000000)⟩, ⟨areaIndex (1,2,5),true,(200343/500000)⟩, ⟨areaIndex (4,7,9),true,(101597/250000)⟩,
   ⟨areaIndex (3,4,7),true,(422573/1000000)⟩, ⟨areaIndex (2,8,9),false,(165479/500000)⟩, ⟨areaIndex (2,4,8),true,(187327/500000)⟩,
   ⟨areaIndex (1,2,9),true,(74979/200000)⟩, ⟨areaIndex (1,2,4),false,(146127/200000)⟩, ⟨areaIndex (1,2,3),true,(200343/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[118, 25, 26, 153, 12, 135, 48],⟨areaIndex (2,8,9),true,(209693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[119, 26, 27, 154, 17, 4, 6],⟨areaIndex (7,8,9),true,(5371/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[58, 133, 3, 38, 26, 137, 126],⟨areaIndex (3,7,9),true,(98591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[117, 37, 142, 39, 166, 17, 35],⟨areaIndex (0,3,7),true,(189207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[118, 38, 143, 40, 67, 17, 24],⟨areaIndex (0,7,8),true,(6671/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[119, 39, 144, 41, 7, 22, 129],⟨areaIndex (3,7,8),true,(110713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[120, 40, 145, 42, 146, 34, 128],⟨areaIndex (4,5,7),true,(50523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[117, 13, 141, 42, 171, 170, 169],⟨areaIndex (0,1,7),true,(51861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[118, 14, 142, 43, 57, 36],⟨areaIndex (2,5,7),true,(24261/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[119, 34, 17, 26, 173, 172, 171],⟨areaIndex (0,1,8),true,(64789/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[120, 35, 18, 27, 120],⟨areaIndex (3,4,8),false,(312681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[52, 32, 142, 145, 167, 24],⟨areaIndex (0,2,7),true,(53313/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(53313/500000)⟩, ⟨areaIndex (3,4,8),false,(312681/1000000)⟩, ⟨areaIndex (0,1,8),true,(64789/500000)⟩,
   ⟨areaIndex (2,5,7),true,(24261/250000)⟩, ⟨areaIndex (0,1,7),true,(51861/500000)⟩, ⟨areaIndex (4,5,7),true,(50523/500000)⟩,
   ⟨areaIndex (3,7,8),true,(110713/1000000)⟩, ⟨areaIndex (0,7,8),true,(6671/40000)⟩, ⟨areaIndex (0,3,7),true,(189207/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(98591/1000000)⟩, ⟨areaIndex (7,8,9),true,(5371/40000)⟩, ⟨areaIndex (2,8,9),true,(209693/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[53, 33, 143, 146, 62, 29],⟨areaIndex (2,3,7),true,(161617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[54, 34, 144, 147, 61, 12],⟨areaIndex (2,7,9),true,(17209/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[55, 35, 145, 148, 124, 3],⟨areaIndex (3,4,7),false,(602157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[124, 20, 1, 149, 124],⟨areaIndex (4,7,9),false,(266761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[125, 137, 15, 24, 136, 135],⟨areaIndex (0,2,8),false,(661599/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[126, 138, 16, 25, 27, 131],⟨areaIndex (1,2,8),false,(56593/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[127, 139, 17, 26, 27, 129],⟨areaIndex (1,8,9),false,(163479/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[128, 140, 18, 27, 129, 154],⟨areaIndex (2,3,8),false,(12547/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[128, 35, 6, 11, 24, 29],⟨areaIndex (1,2,7),true,(6019/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[6, 42, 15, 46, 156, 69, 7],⟨areaIndex (2,8,9),true,(56589/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,4,7, true⟩,[6, 20, 143, 43, 6],⟨areaIndex (4,7,8),false,(306247/1000000)⟩⟩, .regular ⟨.polynomial 32,[154, 17],⟨areaIndex (2,3,4),true,(710563/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(710563/1000000)⟩, ⟨areaIndex (4,7,8),false,(306247/1000000)⟩, ⟨areaIndex (2,8,9),true,(56589/250000)⟩,
   ⟨areaIndex (1,2,7),true,(6019/50000)⟩, ⟨areaIndex (2,3,8),false,(12547/40000)⟩, ⟨areaIndex (1,8,9),false,(163479/500000)⟩,
   ⟨areaIndex (1,2,8),false,(56593/100000)⟩, ⟨areaIndex (0,2,8),false,(661599/1000000)⟩, ⟨areaIndex (4,7,9),false,(266761/500000)⟩,
   ⟨areaIndex (3,4,7),false,(602157/1000000)⟩, ⟨areaIndex (2,7,9),true,(17209/100000)⟩, ⟨areaIndex (2,3,7),true,(161617/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 33,[155, 18],⟨areaIndex (2,3,5),true,(710563/1000000)⟩⟩, .regular ⟨.polynomial 34,[156, 23],⟨areaIndex (2,4,9),true,(5873/8000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 22, 13],⟨areaIndex (0,2,3),true,(9149/20000)⟩⟩, .regular ⟨.polynomial 36,[15, 22, 158],⟨areaIndex (0,2,8),true,(366401/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[7, 47, 15],⟨areaIndex (1,2,3),true,(20811/50000)⟩⟩, .regular ⟨.polynomial 37,[8, 30, 160],⟨areaIndex (1,2,8),true,(85177/250000)⟩⟩,
   .regular ⟨.polynomial 38,[9, 169, 16],⟨areaIndex (1,2,9),true,(38547/100000)⟩⟩, .regular ⟨.polynomial 3,[140, 9, 152],⟨areaIndex (2,4,8),false,(59907/125000)⟩⟩,
   .regular ⟨.polynomial 40,[57, 26, 53],⟨areaIndex (3,4,7),true,(430569/1000000)⟩⟩, .regular ⟨.polynomial 41,[197, 62, 195, 2, 43],⟨areaIndex (0,1,9),true,(33969/250000)⟩⟩,
   .regular ⟨.polynomial 43,[38, 8, 3, 62, 142],⟨areaIndex (1,2,4),true,(77653/200000)⟩⟩, .regular ⟨.polynomial 44,[0, 166, 5, 169, 3],⟨areaIndex (1,2,7),true,(141457/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(141457/1000000)⟩, ⟨areaIndex (1,2,4),true,(77653/200000)⟩, ⟨areaIndex (0,1,9),true,(33969/250000)⟩,
   ⟨areaIndex (3,4,7),true,(430569/1000000)⟩, ⟨areaIndex (2,4,8),false,(59907/125000)⟩, ⟨areaIndex (1,2,9),true,(38547/100000)⟩,
   ⟨areaIndex (1,2,8),true,(85177/250000)⟩, ⟨areaIndex (1,2,3),true,(20811/50000)⟩, ⟨areaIndex (0,2,8),true,(366401/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(9149/20000)⟩, ⟨areaIndex (2,4,9),true,(5873/8000)⟩, ⟨areaIndex (2,3,5),true,(710563/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 45,[12, 167, 53, 170, 4],⟨areaIndex (2,3,7),true,(34363/200000)⟩⟩, .regular ⟨.polynomial 6,[171, 15, 11, 168, 5],⟨areaIndex (2,7,9),true,(93191/500000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 162, 191, 173, 18],⟨areaIndex (0,3,9),true,(102/625)⟩⟩, .regular ⟨.polynomial 11,[4, 64, 183, 47, 149],⟨areaIndex (1,4,8),true,(367019/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[5, 167, 184, 14, 150],⟨areaIndex (1,4,9),true,(80659/125000)⟩⟩, .regular ⟨.polynomial 48,[6, 163, 181, 15, 152],⟨areaIndex (2,4,5),true,(6357/50000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 166, 195, 20, 22],⟨areaIndex (0,8,9),true,(175743/1000000)⟩⟩, .regular ⟨.polynomial 50,[15, 164, 0, 51, 50],⟨areaIndex (0,4,8),true,(60381/200000)⟩⟩,
   .regular ⟨.polynomial 62,[46, 165, 4, 168, 25],⟨areaIndex (3,4,8),true,(5389/40000)⟩⟩, .regular ⟨.polynomial 63,[53, 39, 176, 0, 22],⟨areaIndex (2,3,8),true,(35271/200000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 167, 54, 170, 53],⟨areaIndex (3,4,8),true,(77417/500000)⟩⟩, .regular ⟨.polynomial 52,[16, 171, 47, 182, 54],⟨areaIndex (1,3,9),true,(158483/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(158483/1000000)⟩, ⟨areaIndex (3,4,8),true,(77417/500000)⟩, ⟨areaIndex (2,3,8),true,(35271/200000)⟩,
   ⟨areaIndex (3,4,8),true,(5389/40000)⟩, ⟨areaIndex (0,4,8),true,(60381/200000)⟩, ⟨areaIndex (0,8,9),true,(175743/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(6357/50000)⟩, ⟨areaIndex (1,4,9),true,(80659/125000)⟩, ⟨areaIndex (1,4,8),true,(367019/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(102/625)⟩, ⟨areaIndex (2,7,9),true,(93191/500000)⟩, ⟨areaIndex (2,3,7),true,(34363/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 64,[56, 9, 169, 21, 22, 201, 55],⟨areaIndex (0,3,4),true,(259791/500000)⟩⟩, .regular ⟨.polynomial 65,[22, 189, 25, 210, 0, 53, 161],⟨areaIndex (0,2,4),true,(5091/15625)⟩⟩,
   .regular ⟨.polynomial 16,[184, 50, 181, 9, 58, 189, 164],⟨areaIndex (4,7,8),true,(198703/1000000)⟩⟩, .regular ⟨.polynomial 17,[204, 25, 175, 1, 12, 59, 161],⟨areaIndex (0,8,9),true,(185249/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 17, 191, 28, 4, 186, 161],⟨areaIndex (1,3,7),true,(74567/500000)⟩⟩, .regular ⟨.polynomial 66,[55, 27, 177, 18, 5, 61, 163],⟨areaIndex (1,8,9),true,(100771/500000)⟩⟩,
   .regular ⟨.polynomial 67,[217, 188, 5, 18, 216, 17, 167],⟨areaIndex (0,2,7),true,(1203/10000)⟩⟩, .regular ⟨.polynomial 54,[26, 48, 198, 189, 59, 22, 130],⟨areaIndex (1,4,7),true,(4668/15625)⟩⟩,
   .regular ⟨.polynomial 55,[19, 177, 50, 30, 187, 183, 40],⟨areaIndex (2,3,8),true,(198501/1000000)⟩⟩, .regular ⟨.polynomial 56,[221, 55, 29, 196, 47, 19, 39],⟨areaIndex (0,7,9),true,(124951/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[33, 197, 201, 20, 62, 55, 174],⟨areaIndex (5,7,9),true,(9843/31250)⟩⟩, .regular ⟨.polynomial 58,[4, 55, 22],⟨areaIndex (0,2,3),true,(240661/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(240661/500000)⟩, ⟨areaIndex (5,7,9),true,(9843/31250)⟩, ⟨areaIndex (0,7,9),true,(124951/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(198501/1000000)⟩, ⟨areaIndex (1,4,7),true,(4668/15625)⟩, ⟨areaIndex (0,2,7),true,(1203/10000)⟩,
   ⟨areaIndex (1,8,9),true,(100771/500000)⟩, ⟨areaIndex (1,3,7),true,(74567/500000)⟩, ⟨areaIndex (0,8,9),true,(185249/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(198703/1000000)⟩, ⟨areaIndex (0,2,4),true,(5091/15625)⟩, ⟨areaIndex (0,3,4),true,(259791/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[5, 55, 191],⟨areaIndex (0,2,8),true,(15203/40000)⟩⟩, .regular ⟨.polynomial 68,[17, 9, 182],⟨areaIndex (0,4,9),true,(290077/500000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 9, 25],⟨areaIndex (1,2,3),true,(231203/500000)⟩⟩, .regular ⟨.polynomial 25,[177, 174, 37],⟨areaIndex (1,2,4),false,(360547/500000)⟩⟩,
   .regular ⟨.polynomial 60,[28, 203, 26],⟨areaIndex (1,2,9),true,(420839/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 11, 186],⟨areaIndex (1,4,9),true,(661561/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 74, 19],⟨areaIndex (2,3,4),true,(727989/1000000)⟩⟩, .regular ⟨.polynomial 26,[201, 198, 16],⟨areaIndex (2,4,8),true,(384703/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[202, 177, 30],⟨areaIndex (4,7,9),false,(51923/100000)⟩⟩, .regular ⟨.polynomial 27,[1, 178, 190],⟨areaIndex (2,8,9),false,(320909/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 64, 19],⟨areaIndex (3,4,7),true,(1857/4000)⟩⟩, .regular ⟨.polynomial 29,[20, 192, 69],⟨areaIndex (4,7,9),true,(212989/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(212989/500000)⟩, ⟨areaIndex (3,4,7),true,(1857/4000)⟩, ⟨areaIndex (2,8,9),false,(320909/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(51923/100000)⟩, ⟨areaIndex (2,4,8),true,(384703/1000000)⟩, ⟨areaIndex (2,3,4),true,(727989/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(661561/1000000)⟩, ⟨areaIndex (1,2,9),true,(420839/1000000)⟩, ⟨areaIndex (1,2,4),false,(360547/500000)⟩,
   ⟨areaIndex (1,2,3),true,(231203/500000)⟩, ⟨areaIndex (0,4,9),true,(290077/500000)⟩, ⟨areaIndex (0,2,8),true,(15203/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.support 72 ⟨areaIndex (0,4,9), areaIndex (4,7,9), areaIndex (0,4,7), (1023/1000)⟩ [10, 3] ⟨areaIndex (0,4,7),true,(285693/1000000)⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (1,2,5),true,(231203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[57, 205, 69, 19, 35, 209, 198],⟨areaIndex (3,7,9),true,(102867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[193, 28, 31, 228, 238, 219],⟨areaIndex (1,3,8),true,(111517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[194, 29, 32, 229, 68, 23, 20],⟨areaIndex (1,7,8),true,(2843/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[195, 30, 33, 230, 43, 29, 11],⟨areaIndex (1,8,9),true,(101551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[196, 31, 34, 231, 20, 3, 6],⟨areaIndex (7,8,9),true,(143251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 210, 2, 43, 31, 214, 203],⟨areaIndex (3,7,9),true,(1297/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[62, 211, 3, 44, 220, 38, 203],⟨areaIndex (4,5,7),true,(103661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[195, 43, 220, 45, 244, 21, 42],⟨areaIndex (0,3,7),true,(10931/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[196, 44, 221, 46, 72, 21, 30],⟨areaIndex (0,7,8),true,(3703/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[197, 45, 222, 47, 7, 26, 207],⟨areaIndex (3,7,8),true,(23329/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(23329/200000)⟩, ⟨areaIndex (0,7,8),true,(3703/20000)⟩, ⟨areaIndex (0,3,7),true,(10931/50000)⟩,
   ⟨areaIndex (4,5,7),true,(103661/1000000)⟩, ⟨areaIndex (3,7,9),true,(1297/12500)⟩, ⟨areaIndex (7,8,9),true,(143251/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(101551/500000)⟩, ⟨areaIndex (1,7,8),true,(2843/20000)⟩, ⟨areaIndex (1,3,8),true,(111517/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(102867/1000000)⟩, ⟨areaIndex (1,2,5),true,(231203/500000)⟩, ⟨areaIndex (0,4,7),true,(285693/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[197, 37, 44, 8, 19, 219, 58],⟨areaIndex (2,8,9),true,(114853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[196, 206, 7, 45, 196],⟨areaIndex (1,4,8),false,(598203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[196, 15, 220, 49, 250, 249, 248],⟨areaIndex (0,1,7),true,(10397/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[197, 16, 221, 50, 62, 45],⟨areaIndex (2,5,7),true,(101981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[198, 41, 20, 31, 252, 251, 250],⟨areaIndex (0,1,8),true,(65419/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[199, 42, 21, 32, 54, 233],⟨areaIndex (1,4,8),true,(385921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[200, 43, 22, 33, 16, 233, 230],⟨areaIndex (1,5,8),true,(393131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[201, 44, 23, 34, 201],⟨areaIndex (3,4,8),false,(278981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[60, 41, 223, 226, 42, 31],⟨areaIndex (0,2,7),true,(6849/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[61, 42, 224, 227, 29, 7],⟨areaIndex (1,4,7),false,(557319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[62, 43, 225, 228, 27, 37],⟨areaIndex (2,3,7),true,(89893/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[63, 44, 226, 229, 69, 10],⟨areaIndex (2,7,9),true,(23379/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(23379/125000)⟩, ⟨areaIndex (2,3,7),true,(89893/500000)⟩, ⟨areaIndex (1,4,7),false,(557319/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(6849/50000)⟩, ⟨areaIndex (3,4,8),false,(278981/1000000)⟩, ⟨areaIndex (1,5,8),true,(393131/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(385921/1000000)⟩, ⟨areaIndex (0,1,8),true,(65419/500000)⟩, ⟨areaIndex (2,5,7),true,(101981/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10397/100000)⟩, ⟨areaIndex (1,4,8),false,(598203/1000000)⟩, ⟨areaIndex (2,8,9),true,(114853/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[64, 45, 227, 230, 206, 4],⟨areaIndex (3,4,7),false,(290853/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[206, 25, 1, 231, 206],⟨areaIndex (2,4,7),false,(92801/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[207, 26, 2, 232, 207],⟨areaIndex (4,7,9),false,(25929/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[208, 220, 14, 31, 219, 218],⟨areaIndex (0,2,8),false,(660129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,2, true⟩,[209, 221, 15, 32, 36, 214],⟨areaIndex (1,2,8),false,(13999/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[210, 222, 16, 33, 36, 212],⟨areaIndex (1,8,9),false,(155177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[211, 223, 17, 34, 212, 237],⟨areaIndex (2,3,8),false,(60331/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[211, 44, 7, 15, 29, 38],⟨areaIndex (1,2,7),true,(36971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[7, 53, 20, 57, 239, 78, 8],⟨areaIndex (2,8,9),true,(61647/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[6, 26, 226, 54, 11, 216],⟨areaIndex (1,4,8),false,(36677/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, false⟩,[7, 27, 227, 55, 8, 215],⟨areaIndex (2,4,8),false,(58509/125000)⟩⟩, .regular ⟨.polynomial 33,[238, 23],⟨areaIndex (2,3,5),true,(143299/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(143299/200000)⟩, ⟨areaIndex (2,4,8),false,(58509/125000)⟩, ⟨areaIndex (1,4,8),false,(36677/62500)⟩,
   ⟨areaIndex (2,8,9),true,(61647/250000)⟩, ⟨areaIndex (1,2,7),true,(36971/250000)⟩, ⟨areaIndex (2,3,8),false,(60331/200000)⟩,
   ⟨areaIndex (1,8,9),false,(155177/500000)⟩, ⟨areaIndex (1,2,8),false,(13999/25000)⟩, ⟨areaIndex (0,2,8),false,(660129/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(25929/50000)⟩, ⟨areaIndex (2,4,7),false,(92801/500000)⟩, ⟨areaIndex (3,4,7),false,(290853/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[239, 29],⟨areaIndex (2,4,9),true,(743101/1000000)⟩⟩, .regular ⟨.polynomial 35,[16, 27, 14],⟨areaIndex (0,2,3),true,(267693/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 27, 241],⟨areaIndex (0,2,8),true,(41513/100000)⟩⟩, .regular ⟨.polynomial 61,[7, 58, 16],⟨areaIndex (1,2,3),true,(119201/250000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 35, 243],⟨areaIndex (1,2,8),true,(191517/500000)⟩⟩, .regular ⟨.polynomial 38,[9, 252, 17],⟨areaIndex (1,2,9),true,(106979/250000)⟩⟩,
   .regular ⟨.polynomial 73,[24, 36, 235],⟨areaIndex (1,4,9),true,(682023/1000000)⟩⟩, .regular ⟨.polynomial 74,[58, 47, 68],⟨areaIndex (2,3,4),true,(369019/500000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 250, 247],⟨areaIndex (4,7,8),false,(35259/125000)⟩⟩, .regular ⟨.polynomial 3,[226, 12, 238],⟨areaIndex (2,4,8),false,(28689/62500)⟩⟩,
   .regular ⟨.polynomial 40,[71, 34, 67],⟨areaIndex (3,4,7),true,(235091/500000)⟩⟩, .regular ⟨.polynomial 41,[283, 4, 281, 5, 55],⟨areaIndex (0,1,9),true,(150683/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(150683/1000000)⟩, ⟨areaIndex (3,4,7),true,(235091/500000)⟩, ⟨areaIndex (2,4,8),false,(28689/62500)⟩,
   ⟨areaIndex (4,7,8),false,(35259/125000)⟩, ⟨areaIndex (2,3,4),true,(369019/500000)⟩, ⟨areaIndex (1,4,9),true,(682023/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(106979/250000)⟩, ⟨areaIndex (1,2,8),true,(191517/500000)⟩, ⟨areaIndex (1,2,3),true,(119201/250000)⟩,
   ⟨areaIndex (0,2,8),true,(41513/100000)⟩, ⟨areaIndex (0,2,3),true,(267693/500000)⟩, ⟨areaIndex (2,4,9),true,(743101/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 43,[46, 11, 6, 78, 228],⟨areaIndex (1,2,4),true,(454867/1000000)⟩⟩, .regular ⟨.polynomial 44,[0, 252, 8, 255, 3],⟨areaIndex (1,2,7),true,(169761/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[256, 17, 13, 253, 4],⟨areaIndex (2,7,9),true,(100257/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 247, 276, 258, 20],⟨areaIndex (0,3,9),true,(19373/100000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 77, 268, 56, 234],⟨areaIndex (1,4,8),true,(397881/1000000)⟩⟩, .regular ⟨.polynomial 75,[4, 248, 265, 57, 19],⟨areaIndex (2,4,5),true,(1131/8000)⟩⟩,
   .regular ⟨.polynomial 76,[53, 257, 43, 260, 9],⟨areaIndex (0,2,7),true,(77619/500000)⟩⟩, .regular ⟨.polynomial 77,[261, 43, 258, 8, 10],⟨areaIndex (2,3,7),true,(96739/500000)⟩⟩,
   .regular ⟨.polynomial 49,[17, 252, 281, 23, 25],⟨areaIndex (0,8,9),true,(204007/1000000)⟩⟩, .regular ⟨.polynomial 50,[18, 250, 0, 61, 59],⟨areaIndex (0,4,8),true,(364867/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[17, 254, 54, 25, 27],⟨areaIndex (1,8,9),true,(6539/31250)⟩⟩, .regular ⟨.polynomial 63,[63, 47, 262, 84, 14],⟨areaIndex (2,3,8),true,(42027/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(42027/200000)⟩, ⟨areaIndex (1,8,9),true,(6539/31250)⟩, ⟨areaIndex (0,4,8),true,(364867/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(204007/1000000)⟩, ⟨areaIndex (2,3,7),true,(96739/500000)⟩, ⟨areaIndex (0,2,7),true,(77619/500000)⟩,
   ⟨areaIndex (2,4,5),true,(1131/8000)⟩, ⟨areaIndex (1,4,8),true,(397881/1000000)⟩, ⟨areaIndex (0,3,9),true,(19373/100000)⟩,
   ⟨areaIndex (2,7,9),true,(100257/500000)⟩, ⟨areaIndex (1,2,7),true,(169761/1000000)⟩, ⟨areaIndex (1,2,4),true,(454867/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 51,[0, 253, 64, 256, 62],⟨areaIndex (3,4,8),true,(34477/200000)⟩⟩, .regular ⟨.polynomial 52,[19, 257, 2, 268, 63],⟨areaIndex (1,3,9),true,(184651/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[66, 10, 255, 24, 25, 287, 64],⟨areaIndex (0,3,4),true,(602749/1000000)⟩⟩, .regular ⟨.polynomial 65,[25, 275, 19, 296, 0, 61, 247],⟨areaIndex (0,2,4),true,(407949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[270, 5, 267, 21, 68, 275, 250],⟨areaIndex (4,7,8),true,(211557/1000000)⟩⟩, .regular ⟨.polynomial 17,[290, 28, 261, 1, 13, 69, 247],⟨areaIndex (0,8,9),true,(1053/5000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 17, 277, 22, 4, 272, 247],⟨areaIndex (1,3,7),true,(166547/1000000)⟩⟩, .regular ⟨.polynomial 66,[63, 30, 263, 18, 5, 71, 249],⟨areaIndex (1,8,9),true,(227569/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[280, 271, 263, 18, 49, 274, 34],⟨areaIndex (2,5,7),true,(26489/250000)⟩⟩, .regular ⟨.polynomial 80,[54, 36, 280, 30, 21, 272, 40],⟨areaIndex (0,7,9),true,(139757/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[74, 62, 263, 14, 33, 58, 45],⟨areaIndex (2,8,9),true,(3107/12500)⟩⟩, .regular ⟨.polynomial 81,[305, 267, 28, 296, 23, 10, 260],⟨areaIndex (1,3,8),true,(112747/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(112747/1000000)⟩, ⟨areaIndex (2,8,9),true,(3107/12500)⟩, ⟨areaIndex (0,7,9),true,(139757/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(26489/250000)⟩, ⟨areaIndex (1,8,9),true,(227569/1000000)⟩, ⟨areaIndex (1,3,7),true,(166547/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(1053/5000)⟩, ⟨areaIndex (4,7,8),true,(211557/1000000)⟩, ⟨areaIndex (0,2,4),true,(407949/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(602749/1000000)⟩, ⟨areaIndex (1,3,9),true,(184651/1000000)⟩, ⟨areaIndex (3,4,8),true,(34477/200000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 82,[23, 268, 35, 0, 30, 11, 255],⟨areaIndex (2,3,8),true,(223471/1000000)⟩⟩, .regular ⟨.polynomial 54,[33, 64, 288, 279, 71, 26, 220],⟨areaIndex (1,4,7),true,(356371/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[38, 285, 289, 23, 72, 66, 262],⟨areaIndex (5,7,9),true,(340329/1000000)⟩⟩, .regular ⟨.polynomial 83,[311, 268, 26, 9, 309, 4, 45],⟨areaIndex (0,2,4),true,(210591/500000)⟩⟩,
   .regular ⟨.polynomial 84,[311, 69, 9, 10, 61, 272, 46],⟨areaIndex (0,3,7),true,(13951/62500)⟩⟩, .regular ⟨.polynomial 58,[22, 0, 21],⟨areaIndex (0,2,3),true,(142983/250000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 67, 281],⟨areaIndex (0,2,8),true,(108347/250000)⟩⟩, .regular ⟨.polynomial 23,[24, 9, 28],⟨areaIndex (0,2,9),true,(495509/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 13, 24],⟨areaIndex (1,2,3),true,(264893/500000)⟩⟩, .regular ⟨.polynomial 25,[267, 264, 44],⟨areaIndex (1,2,4),false,(356059/500000)⟩⟩,
   .regular ⟨.polynomial 60,[32, 293, 31],⟨areaIndex (1,2,9),true,(18531/40000)⟩⟩, .regular ⟨.polynomial 69,[30, 15, 276],⟨areaIndex (1,4,9),true,(14369/20000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(14369/20000)⟩, ⟨areaIndex (1,2,9),true,(18531/40000)⟩, ⟨areaIndex (1,2,4),false,(356059/500000)⟩,
   ⟨areaIndex (1,2,3),true,(264893/500000)⟩, ⟨areaIndex (0,2,9),true,(495509/1000000)⟩, ⟨areaIndex (0,2,8),true,(108347/250000)⟩,
   ⟨areaIndex (0,2,3),true,(142983/250000)⟩, ⟨areaIndex (0,3,7),true,(13951/62500)⟩, ⟨areaIndex (0,2,4),true,(210591/500000)⟩,
   ⟨areaIndex (5,7,9),true,(340329/1000000)⟩, ⟨areaIndex (1,4,7),true,(356371/1000000)⟩, ⟨areaIndex (2,3,8),true,(223471/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 70,[11, 88, 23],⟨areaIndex (2,3,4),true,(780559/1000000)⟩⟩, .regular ⟨.polynomial 26,[291, 288, 20],⟨areaIndex (2,4,8),true,(397557/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[267, 15, 279],⟨areaIndex (2,4,8),false,(114263/250000)⟩⟩, .regular ⟨.polynomial 27,[1, 268, 280],⟨areaIndex (2,8,9),false,(61611/200000)⟩⟩,
   .regular ⟨.polynomial 85,[19, 37, 13],⟨areaIndex (2,5,9),true,(646799/1000000)⟩⟩, .regular ⟨.polynomial 28,[28, 77, 24],⟨areaIndex (3,4,7),true,(500587/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[25, 283, 83],⟨areaIndex (4,7,9),true,(6997/15625)⟩⟩, .regular ⟨.polynomial 30,[10],⟨areaIndex (1,2,5),true,(264893/500000)⟩⟩,
   .regular ⟨.polynomial 86,[38],⟨areaIndex (2,3,4),false,(6869/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[65, 296, 82, 38, 41, 300, 289],⟨areaIndex (3,7,9),true,(10719/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[284, 33, 36, 319, 329, 310],⟨areaIndex (1,3,8),true,(14393/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[285, 34, 37, 320, 80, 28, 21],⟨areaIndex (1,7,8),true,(39961/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(39961/250000)⟩, ⟨areaIndex (1,3,8),true,(14393/125000)⟩, ⟨areaIndex (3,7,9),true,(10719/100000)⟩,
   ⟨areaIndex (2,3,4),false,(6869/8000)⟩, ⟨areaIndex (1,2,5),true,(264893/500000)⟩, ⟨areaIndex (4,7,9),true,(6997/15625)⟩,
   ⟨areaIndex (3,4,7),true,(500587/1000000)⟩, ⟨areaIndex (2,5,9),true,(646799/1000000)⟩, ⟨areaIndex (2,8,9),false,(61611/200000)⟩,
   ⟨areaIndex (2,4,8),false,(114263/250000)⟩, ⟨areaIndex (2,4,8),true,(397557/1000000)⟩, ⟨areaIndex (2,3,4),true,(780559/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[286, 35, 38, 321, 48, 34, 12],⟨areaIndex (1,8,9),true,(229351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[287, 36, 39, 322, 17, 304, 60],⟨areaIndex (2,8,9),true,(249677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[288, 37, 40, 323, 28, 4, 7],⟨areaIndex (7,8,9),true,(152187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[285, 48, 310, 49, 334, 21, 47],⟨areaIndex (0,3,7),true,(244487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[286, 49, 311, 50, 83, 21, 34],⟨areaIndex (0,7,8),true,(205141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[287, 50, 312, 51, 6, 28, 297],⟨areaIndex (3,7,8),true,(30637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[285, 295, 5, 49, 285],⟨areaIndex (1,4,8),false,(285977/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[10, 13, 309, 47, 339, 338, 337],⟨areaIndex (0,1,7),true,(6521/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,3, true⟩,[11, 14, 310, 48, 11],⟨areaIndex (2,3,7),false,(132519/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[12, 44, 19, 32, 341, 340, 339],⟨areaIndex (0,1,8),true,(26507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[13, 45, 20, 33, 57, 322],⟨areaIndex (1,4,8),true,(419437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[14, 46, 21, 34, 14],⟨areaIndex (2,3,8),false,(288683/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(288683/1000000)⟩, ⟨areaIndex (1,4,8),true,(419437/1000000)⟩, ⟨areaIndex (0,1,8),true,(26507/200000)⟩,
   ⟨areaIndex (2,3,7),false,(132519/500000)⟩, ⟨areaIndex (0,1,7),true,(6521/62500)⟩, ⟨areaIndex (1,4,8),false,(285977/500000)⟩,
   ⟨areaIndex (3,7,8),true,(30637/250000)⟩, ⟨areaIndex (0,7,8),true,(205141/1000000)⟩, ⟨areaIndex (0,3,7),true,(244487/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(152187/1000000)⟩, ⟨areaIndex (2,8,9),true,(249677/1000000)⟩, ⟨areaIndex (1,8,9),true,(229351/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,3,4, true⟩,[15, 47, 22, 35, 15],⟨areaIndex (3,4,8),false,(237597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[16, 48, 23, 36, 256, 310],⟨areaIndex (3,5,8),false,(226779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[23, 45, 313, 316, 34, 31],⟨areaIndex (0,2,7),true,(86943/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,4, false⟩,[24, 46, 314, 317, 29, 8],⟨areaIndex (1,4,7),false,(269349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[25, 47, 315, 318, 27, 39],⟨areaIndex (2,3,7),true,(204297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[26, 48, 316, 319, 76, 15],⟨areaIndex (2,7,9),true,(25251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[27, 49, 317, 320, 21, 5],⟨areaIndex (3,4,7),false,(557549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[28, 50, 318, 321, 262, 316, 5],⟨areaIndex (3,5,7),false,(565113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[29, 51, 319, 322, 8, 55],⟨areaIndex (3,7,8),false,(68063/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[30, 52, 320, 323, 29, 310],⟨areaIndex (7,8,9),false,(163767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[299, 27, 4, 324, 299],⟨areaIndex (2,4,7),false,(37199/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[300, 28, 5, 325, 65, 30],⟨areaIndex (2,5,7),true,(111081/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(111081/1000000)⟩, ⟨areaIndex (2,4,7),false,(37199/250000)⟩, ⟨areaIndex (7,8,9),false,(163767/1000000)⟩,
   ⟨areaIndex (3,7,8),false,(68063/500000)⟩, ⟨areaIndex (3,5,7),false,(565113/1000000)⟩, ⟨areaIndex (3,4,7),false,(557549/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(25251/125000)⟩, ⟨areaIndex (2,3,7),true,(204297/1000000)⟩, ⟨areaIndex (1,4,7),false,(269349/500000)⟩,
   ⟨areaIndex (0,2,7),true,(86943/500000)⟩, ⟨areaIndex (3,5,8),false,(226779/1000000)⟩, ⟨areaIndex (3,4,8),false,(237597/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[301, 29, 6, 326, 301],⟨areaIndex (4,7,9),false,(125901/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[302, 314, 23, 35, 41, 310],⟨areaIndex (0,8,9),false,(1409/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[303, 315, 24, 36, 39, 305],⟨areaIndex (1,8,9),false,(291019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[304, 316, 25, 37, 30, 330],⟨areaIndex (2,3,8),false,(71227/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,1,2, false⟩,[304, 49, 10, 4, 32, 41],⟨areaIndex (1,2,7),true,(181117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[10, 60, 23, 64, 40, 12],⟨areaIndex (2,3,8),true,(23473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,9, false⟩,[11, 61, 24, 65, 333, 89, 12],⟨areaIndex (2,8,9),true,(134797/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,1,4, false⟩,[6, 28, 320, 62, 15, 310],⟨areaIndex (1,4,8),false,(558381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, false⟩,[7, 29, 321, 63, 9, 309],⟨areaIndex (2,4,8),false,(218637/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 28, 332],⟨areaIndex (0,2,8),true,(472027/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[5, 63, 17],⟨areaIndex (1,2,3),true,(551961/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 35, 334],⟨areaIndex (1,2,8),true,(433961/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(433961/1000000)⟩, ⟨areaIndex (1,2,3),true,(551961/1000000)⟩, ⟨areaIndex (0,2,8),true,(472027/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(218637/500000)⟩, ⟨areaIndex (1,4,8),false,(558381/1000000)⟩, ⟨areaIndex (2,8,9),true,(134797/500000)⟩,
   ⟨areaIndex (2,3,8),true,(23473/100000)⟩, ⟨areaIndex (1,2,7),true,(181117/1000000)⟩, ⟨areaIndex (2,3,8),false,(71227/250000)⟩,
   ⟨areaIndex (1,8,9),false,(291019/1000000)⟩, ⟨areaIndex (0,8,9),false,(1409/5000)⟩, ⟨areaIndex (4,7,9),false,(125901/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[7, 343, 18],⟨areaIndex (1,2,9),true,(3809/8000)⟩⟩, .regular ⟨.polynomial 73,[26, 36, 326],⟨areaIndex (1,4,9),true,(185447/250000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 48, 73],⟨areaIndex (2,3,4),true,(12573/15625)⟩⟩, .regular ⟨.polynomial 39,[6, 341, 338],⟨areaIndex (4,7,8),false,(125637/500000)⟩⟩,
   .regular ⟨.polynomial 3,[50, 9, 329],⟨areaIndex (2,4,9),true,(760151/1000000)⟩⟩, .regular ⟨.polynomial 3,[318, 10, 330],⟨areaIndex (2,4,8),false,(218009/500000)⟩⟩,
   .regular ⟨.polynomial 40,[77, 36, 73],⟨areaIndex (3,4,7),true,(50649/100000)⟩⟩, .regular ⟨.polynomial 87,[74, 332, 40],⟨areaIndex (4,7,9),true,(57093/125000)⟩⟩,
   .regular ⟨.polynomial 88,[376, 356, 374, 9, 58],⟨areaIndex (0,1,3),true,(17447/100000)⟩⟩, .regular ⟨.polynomial 41,[377, 7, 375, 8, 59],⟨areaIndex (0,1,9),true,(83771/500000)⟩⟩,
   .regular ⟨.polynomial 89,[11, 88, 50, 7, 289],⟨areaIndex (1,2,4),true,(11121/20000)⟩⟩, .regular ⟨.polynomial 44,[0, 346, 11, 349, 5],⟨areaIndex (1,2,7),true,(211163/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(211163/1000000)⟩, ⟨areaIndex (1,2,4),true,(11121/20000)⟩, ⟨areaIndex (0,1,9),true,(83771/500000)⟩,
   ⟨areaIndex (0,1,3),true,(17447/100000)⟩, ⟨areaIndex (4,7,9),true,(57093/125000)⟩, ⟨areaIndex (3,4,7),true,(50649/100000)⟩,
   ⟨areaIndex (2,4,8),false,(218009/500000)⟩, ⟨areaIndex (2,4,9),true,(760151/1000000)⟩, ⟨areaIndex (4,7,8),false,(125637/500000)⟩,
   ⟨areaIndex (2,3,4),true,(12573/15625)⟩, ⟨areaIndex (1,4,9),true,(185447/250000)⟩, ⟨areaIndex (1,2,9),true,(3809/8000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[9, 347, 18, 350, 6],⟨areaIndex (2,3,7),true,(110849/500000)⟩⟩, .regular ⟨.polynomial 90,[45, 84, 370, 6, 28],⟨areaIndex (0,3,4),true,(327819/500000)⟩⟩,
   .regular ⟨.polynomial 91,[331, 293, 15, 347, 11],⟨areaIndex (1,3,5),false,(944239/1000000)⟩⟩, .regular ⟨.polynomial 92,[2, 343, 354, 45, 23],⟨areaIndex (3,7,9),true,(112369/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 343, 360, 62, 20],⟨areaIndex (2,4,5),true,(20983/125000)⟩⟩, .regular ⟨.polynomial 77,[355, 47, 352, 10, 13],⟨areaIndex (2,3,7),true,(46563/200000)⟩⟩,
   .regular ⟨.polynomial 93,[356, 51, 353, 10, 14],⟨areaIndex (2,7,9),true,(225373/1000000)⟩⟩, .regular ⟨.polynomial 94,[45, 347, 376, 54, 29],⟨areaIndex (1,3,8),true,(11943/100000)⟩⟩,
   .regular ⟨.polynomial 95,[22, 91, 377, 66, 28],⟨areaIndex (0,4,8),true,(415373/1000000)⟩⟩, .regular ⟨.polynomial 49,[23, 349, 378, 26, 29],⟨areaIndex (0,8,9),true,(1513/6250)⟩⟩,
   .regular ⟨.polynomial 49,[32, 30, 379, 27, 350],⟨areaIndex (0,2,8),false,(148427/250000)⟩⟩, .regular ⟨.polynomial 96,[2, 358, 54, 69, 19],⟨areaIndex (0,2,8),true,(239151/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(239151/500000)⟩, ⟨areaIndex (0,2,8),false,(148427/250000)⟩, ⟨areaIndex (0,8,9),true,(1513/6250)⟩,
   ⟨areaIndex (0,4,8),true,(415373/1000000)⟩, ⟨areaIndex (1,3,8),true,(11943/100000)⟩, ⟨areaIndex (2,7,9),true,(225373/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(46563/200000)⟩, ⟨areaIndex (2,4,5),true,(20983/125000)⟩, ⟨areaIndex (3,7,9),true,(112369/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(944239/1000000)⟩, ⟨areaIndex (0,3,4),true,(327819/500000)⟩, ⟨areaIndex (2,3,7),true,(110849/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[0, 349, 2, 70, 68],⟨areaIndex (0,4,8),true,(45681/100000)⟩⟩, .regular ⟨.polynomial 97,[382, 58, 56, 353, 40],⟨areaIndex (0,8,9),true,(244123/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[26, 354, 6, 31, 34],⟨areaIndex (1,8,9),true,(31833/125000)⟩⟩, .regular ⟨.polynomial 98,[27, 352, 0, 73, 71],⟨areaIndex (1,4,8),true,(28729/62500)⟩⟩,
   .regular ⟨.polynomial 62,[8, 353, 0, 356, 37],⟨areaIndex (3,4,8),true,(185059/1000000)⟩⟩, .regular ⟨.polynomial 63,[75, 59, 364, 0, 25],⟨areaIndex (2,3,8),true,(16399/62500)⟩⟩,
   .regular ⟨.polynomial 63,[76, 60, 365, 1, 38],⟨areaIndex (4,7,8),true,(231409/1000000)⟩⟩, .regular ⟨.polynomial 99,[77, 64, 366, 356, 27],⟨areaIndex (2,8,9),true,(55041/200000)⟩⟩,
   .regular ⟨.polynomial 100,[62, 357, 360, 1, 46],⟨areaIndex (3,4,8),true,(40201/200000)⟩⟩, .regular ⟨.polynomial 101,[23, 66, 7, 376, 42],⟨areaIndex (0,7,9),true,(41407/250000)⟩⟩,
   .regular ⟨.polynomial 102,[0, 362, 8, 18, 48],⟨areaIndex (0,3,9),true,(130781/500000)⟩⟩, .regular ⟨.polynomial 103,[1, 360, 9, 27, 49],⟨areaIndex (0,4,9),true,(12108/15625)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(12108/15625)⟩, ⟨areaIndex (0,3,9),true,(130781/500000)⟩, ⟨areaIndex (0,7,9),true,(41407/250000)⟩,
   ⟨areaIndex (3,4,8),true,(40201/200000)⟩, ⟨areaIndex (2,8,9),true,(55041/200000)⟩, ⟨areaIndex (4,7,8),true,(231409/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(16399/62500)⟩, ⟨areaIndex (3,4,8),true,(185059/1000000)⟩, ⟨areaIndex (1,4,8),true,(28729/62500)⟩,
   ⟨areaIndex (1,8,9),true,(31833/125000)⟩, ⟨areaIndex (0,8,9),true,(244123/1000000)⟩, ⟨areaIndex (0,4,8),true,(45681/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 104,[35, 361, 9, 31, 80],⟨areaIndex (1,4,9),true,(772143/1000000)⟩⟩, .regular ⟨.polynomial 105,[380, 5, 10, 18, 51],⟨areaIndex (1,2,9),true,(506747/1000000)⟩⟩,
   .regular ⟨.polynomial 106,[381, 366, 11, 22, 52],⟨areaIndex (1,3,9),true,(4551/20000)⟩⟩, .regular ⟨.polynomial 107,[378, 72, 20, 367, 83],⟨areaIndex (3,7,9),true,(113983/1000000)⟩⟩,
   .regular ⟨.polynomial 108,[7, 408, 86, 31, 10, 406, 79],⟨areaIndex (0,1,8),true,(33713/250000)⟩⟩, .regular ⟨.polynomial 109,[30, 6, 36, 32, 3, 27, 356],⟨areaIndex (0,2,3),true,(682437/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[30, 7, 23, 33, 385, 0, 360],⟨areaIndex (0,3,7),true,(140859/500000)⟩⟩, .regular ⟨.polynomial 111,[15, 8, 368, 34, 6, 400, 52],⟨areaIndex (0,3,4),true,(357821/500000)⟩⟩,
   .regular ⟨.polynomial 112,[382, 401, 379, 0, 90, 1, 40],⟨areaIndex (0,2,3),true,(372507/500000)⟩⟩, .regular ⟨.polynomial 64,[89, 367, 91, 10, 40, 402, 370],⟨areaIndex (0,2,3),false,(216721/250000)⟩⟩,
   .regular ⟨.polynomial 64,[92, 11, 371, 1, 41, 403, 368],⟨areaIndex (2,8,9),true,(294379/1000000)⟩⟩, .regular ⟨.polynomial 64,[93, 12, 372, 2, 42, 404, 91],⟨areaIndex (0,3,4),true,(197989/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(197989/250000)⟩, ⟨areaIndex (2,8,9),true,(294379/1000000)⟩, ⟨areaIndex (0,2,3),false,(216721/250000)⟩,
   ⟨areaIndex (0,2,3),true,(372507/500000)⟩, ⟨areaIndex (0,3,4),true,(357821/500000)⟩, ⟨areaIndex (0,3,7),true,(140859/500000)⟩,
   ⟨areaIndex (0,2,3),true,(682437/1000000)⟩, ⟨areaIndex (0,1,8),true,(33713/250000)⟩, ⟨areaIndex (3,7,9),true,(113983/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(4551/20000)⟩, ⟨areaIndex (1,2,9),true,(506747/1000000)⟩, ⟨areaIndex (1,4,9),true,(772143/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 113,[383, 13, 1, 5, 29, 405, 62],⟨areaIndex (0,2,3),true,(391461/500000)⟩⟩, .regular ⟨.polynomial 113,[63, 3, 384, 14, 30, 406, 2],⟨areaIndex (0,3,7),false,(82107/250000)⟩⟩,
   .regular ⟨.polynomial 114,[19, 15, 375, 7, 42, 407, 372],⟨areaIndex (7,8,9),true,(155903/1000000)⟩⟩, .regular ⟨.polynomial 115,[40, 25, 46, 10, 13, 26, 366],⟨areaIndex (0,2,8),true,(65657/125000)⟩⟩,
   .regular ⟨.polynomial 116,[390, 26, 387, 16, 98, 18, 48],⟨areaIndex (0,2,9),true,(639209/1000000)⟩⟩, .regular ⟨.polynomial 65,[4, 397, 50, 418, 5, 93, 38],⟨areaIndex (0,2,4),true,(122247/200000)⟩⟩,
   .regular ⟨.polynomial 117,[2, 397, 7, 82, 28, 42, 377],⟨areaIndex (1,7,8),true,(188923/1000000)⟩⟩, .regular ⟨.polynomial 118,[15, 14, 21, 35, 20, 0, 5],⟨areaIndex (1,8,9),true,(257489/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 374, 394, 0, 102, 399, 391],⟨areaIndex (1,4,9),false,(860471/1000000)⟩⟩, .regular ⟨.polynomial 119,[85, 396, 400, 8, 47, 39, 377],⟨areaIndex (0,7,9),true,(87551/500000)⟩⟩,
   .regular ⟨.polynomial 17,[68, 97, 415, 53, 23, 104, 386],⟨areaIndex (0,2,4),false,(723449/1000000)⟩⟩, .regular ⟨.polynomial 17,[416, 54, 387, 5, 24, 105, 98],⟨areaIndex (0,8,9),true,(53929/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(53929/200000)⟩, ⟨areaIndex (0,2,4),false,(723449/1000000)⟩, ⟨areaIndex (0,7,9),true,(87551/500000)⟩,
   ⟨areaIndex (1,4,9),false,(860471/1000000)⟩, ⟨areaIndex (1,8,9),true,(257489/1000000)⟩, ⟨areaIndex (1,7,8),true,(188923/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(122247/200000)⟩, ⟨areaIndex (0,2,9),true,(639209/1000000)⟩, ⟨areaIndex (0,2,8),true,(65657/125000)⟩,
   ⟨areaIndex (7,8,9),true,(155903/1000000)⟩, ⟨areaIndex (0,3,7),false,(82107/250000)⟩, ⟨areaIndex (0,2,3),true,(391461/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[417, 55, 388, 6, 25, 106, 70],⟨areaIndex (2,3,4),true,(102699/125000)⟩⟩, .regular ⟨.polynomial 120,[10, 7, 1, 399, 3, 107, 374],⟨areaIndex (0,7,8),true,(59473/250000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 51, 405, 1, 23, 400, 375],⟨areaIndex (1,3,7),true,(201537/1000000)⟩⟩, .regular ⟨.polynomial 66,[72, 102, 391, 52, 24, 109, 58],⟨areaIndex (1,3,8),false,(70841/500000)⟩⟩,
   .regular ⟨.polynomial 121,[430, 45, 28, 52, 54, 402, 7],⟨areaIndex (0,2,7),true,(235957/1000000)⟩⟩, .regular ⟨.polynomial 122,[17, 400, 32, 0, 422, 403, 92],⟨areaIndex (0,4,8),true,(244737/500000)⟩⟩,
   .regular ⟨.polynomial 123,[423, 47, 394, 1, 31, 401, 76],⟨areaIndex (2,3,7),true,(238569/1000000)⟩⟩, .regular ⟨.polynomial 124,[34, 14, 1, 406, 424, 62, 111],⟨areaIndex (0,3,4),true,(24823/31250)⟩⟩,
   .regular ⟨.polynomial 125,[3, 35, 403, 0, 6, 7, 45],⟨areaIndex (3,4,7),true,(266757/500000)⟩⟩, .regular ⟨.polynomial 126,[52, 6, 413, 2, 109, 0, 85],⟨areaIndex (1,2,4),true,(75581/125000)⟩⟩,
   .regular ⟨.polynomial 127,[11, 6, 0, 427, 436, 40, 37],⟨areaIndex (0,1,2),false,(92211/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,2),false,(92211/1000000)⟩, ⟨areaIndex (1,2,4),true,(75581/125000)⟩, ⟨areaIndex (3,4,7),true,(266757/500000)⟩,
   ⟨areaIndex (0,3,4),true,(24823/31250)⟩, ⟨areaIndex (2,3,7),true,(238569/1000000)⟩, ⟨areaIndex (0,4,8),true,(244737/500000)⟩,
   ⟨areaIndex (0,2,7),true,(235957/1000000)⟩, ⟨areaIndex (1,3,8),false,(70841/500000)⟩, ⟨areaIndex (1,3,7),true,(201537/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(59473/250000)⟩, ⟨areaIndex (2,3,4),true,(102699/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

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
  exact false_of_endpoints (l := 439) (u := 0)
    (index := areaIndex (0,1,2)) (low := (93/1000))
    (high := (92211/1000000)) hb32
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmppppStage0
