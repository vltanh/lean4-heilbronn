module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage SE_HA/rmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(281953/500000)), ((21139/200000),(201211/500000)), ((115097/200000),(881577/1000000)), ((606061/1000000),(907/1000)), ((115097/200000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((509807/1000000),(788577/1000000)), ((152929/500000),(117717/200000)), ((159283/1000000),(34639/62500)), ((164407/500000),(748437/1000000)), ((184393/250000),(1)), ((119863/1000000),(205051/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true,
   Bracket.fact (1,4,8) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (2,4,8) true, Bracket.fact (4,8,9) true,
   Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(71711453511/200000000000)⟩, ⟨areaIndex (2,5,7),false,(22072553549/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,7),false,(694055795049/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(60033734397/100000000000)⟩,
   ⟨areaIndex (0,2,7),false,(101547147909/200000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(67262037943/100000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (71711453511/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (22072553549/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,7) false false
      [((1),[5, 8]), ((-1),[0, 8])] (694055795049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (60033734397/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (101547147909/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (67262037943/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (32596883/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(4,7,8)]), ((1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 4 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 1 2 4 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 4 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 0 3 4 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 1 3 5 7

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 3 7 0 1 2 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 5 8 0 2 4 7

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 0 2 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,4,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,2,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,5,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,5,7) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,8,9) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (4,8,9) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,1,2,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 7 9 0 3 4 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,4,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,3,7)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,5,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (2,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (4,7,8,9)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .fan (0,3,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .six 2 7 0 3 4 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,2,4,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,2,3,4)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,2,5,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 1 7 0 2 3 4

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 2 4 0 3 5 7

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,0,4,5,7⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,5,8)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,5,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,4,7)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 16],⟨areaIndex (4,7,8),false,(281727/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 48, 18],⟨areaIndex (0,8,9),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 31, 29],⟨areaIndex (4,5,7),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[59, 52, 57, 55, 17],⟨areaIndex (0,2,5),true,(54407/500000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 32, 56, 46, 9],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 5,[57, 32, 1, 34, 7],⟨areaIndex (0,2,7),true,(46223/200000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 33, 38, 35, 8],⟨areaIndex (2,3,7),true,(11069/100000)⟩⟩, .regular ⟨.polynomial 7,[47, 0, 46, 39, 13],⟨areaIndex (3,5,7),true,(5927/31250)⟩⟩,
   .regular ⟨.polynomial 8,[57, 37, 56, 38, 21],⟨areaIndex (4,5,7),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 9,[57, 37, 55, 38, 22],⟨areaIndex (4,7,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 26, 36, 2, 11],⟨areaIndex (3,5,8),true,(2327/15625)⟩⟩, .regular ⟨.polynomial 11,[59, 26, 54, 1, 10],⟨areaIndex (0,7,9),true,(125983/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(125983/1000000)⟩, ⟨areaIndex (3,5,8),true,(2327/15625)⟩, ⟨areaIndex (4,7,9),true,(25661/250000)⟩,
   ⟨areaIndex (4,5,7),true,(114723/500000)⟩, ⟨areaIndex (3,5,7),true,(5927/31250)⟩, ⟨areaIndex (2,3,7),true,(11069/100000)⟩,
   ⟨areaIndex (0,2,7),true,(46223/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(54407/500000)⟩,
   ⟨areaIndex (4,5,7),false,(509577/1000000)⟩, ⟨areaIndex (0,8,9),false,(508137/1000000)⟩, ⟨areaIndex (4,7,8),false,(281727/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[50, 39, 48, 41, 9],⟨areaIndex (1,2,7),true,(101837/1000000)⟩⟩, .regular ⟨.polynomial 13,[63, 30, 60, 32, 11],⟨areaIndex (3,4,8),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 36, 60, 45, 23],⟨areaIndex (2,4,9),true,(93141/1000000)⟩⟩, .regular ⟨.polynomial 15,[6, 71, 42, 70, 44, 69, 17],⟨areaIndex (0,1,7),true,(122313/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[46, 59, 43, 63, 45, 60, 13],⟨areaIndex (0,2,8),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 17,[47, 56, 44, 58, 46, 57, 23],⟨areaIndex (4,5,7),true,(119869/500000)⟩⟩,
   .regular ⟨.polynomial 17,[48, 57, 45, 59, 47, 58, 15],⟨areaIndex (1,2,3),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 18,[70, 53, 41, 3, 65, 58, 28],⟨areaIndex (1,4,7),true,(12941/100000)⟩⟩,
   .regular ⟨.polynomial 19,[60, 49, 56, 53, 59, 50, 25],⟨areaIndex (3,5,7),true,(198413/1000000)⟩⟩, .regular ⟨.polynomial 20,[77, 44, 73, 60, 76, 14, 26],⟨areaIndex (0,3,7),true,(26827/200000)⟩⟩,
   .regular ⟨.polynomial 21,[74, 38, 51, 66, 70, 48, 34],⟨areaIndex (4,5,8),true,(39051/200000)⟩⟩, .regular ⟨.polynomial 22,[75, 38, 8, 66, 18, 41, 31],⟨areaIndex (2,7,8),true,(93141/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(93141/1000000)⟩, ⟨areaIndex (4,5,8),true,(39051/200000)⟩, ⟨areaIndex (0,3,7),true,(26827/200000)⟩,
   ⟨areaIndex (3,5,7),true,(198413/1000000)⟩, ⟨areaIndex (1,4,7),true,(12941/100000)⟩, ⟨areaIndex (1,2,3),true,(163251/500000)⟩,
   ⟨areaIndex (4,5,7),true,(119869/500000)⟩, ⟨areaIndex (0,2,8),true,(194549/1000000)⟩, ⟨areaIndex (0,1,7),true,(122313/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(93141/1000000)⟩, ⟨areaIndex (3,4,8),true,(51063/500000)⟩, ⟨areaIndex (1,2,7),true,(101837/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[74, 71, 10],⟨areaIndex (0,3,4),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 24,[3, 13, 45],⟨areaIndex (0,3,9),true,(176559/500000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 6, 55],⟨areaIndex (1,2,4),true,(324247/1000000)⟩⟩, .regular ⟨.polynomial 26,[20, 3, 48],⟨areaIndex (2,3,8),true,(296831/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 57, 10],⟨areaIndex (2,5,7),false,(548839/1000000)⟩⟩, .regular ⟨.polynomial 28,[58, 5, 47],⟨areaIndex (2,4,8),true,(279141/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[56, 6, 46],⟨areaIndex (2,5,7),true,(279141/1000000)⟩⟩, .support 30 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [76, 2] ⟨areaIndex (0,2,5),true,(32329/250000)⟩,
   .regular ⟨.polynomial 31,[13],⟨areaIndex (1,2,5),true,(163251/500000)⟩⟩, .regular ⟨.polynomial 32,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 32,[66],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 33,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(163251/500000)⟩, ⟨areaIndex (0,2,5),true,(32329/250000)⟩, ⟨areaIndex (2,5,7),true,(279141/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(279141/1000000)⟩, ⟨areaIndex (2,5,7),false,(548839/1000000)⟩, ⟨areaIndex (2,3,8),true,(296831/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(324247/1000000)⟩, ⟨areaIndex (0,3,9),true,(176559/500000)⟩, ⟨areaIndex (0,3,4),true,(144063/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[49, 65, 84, 30, 4, 38],⟨areaIndex (2,5,7),false,(7749/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[50, 66, 85, 31, 11, 68, 59],⟨areaIndex (3,7,9),true,(3011/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[51, 67, 86, 32, 84, 23],⟨areaIndex (4,7,9),true,(102689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[52, 9, 86, 22, 14, 72],⟨areaIndex (3,4,8),true,(25931/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[51, 0, 87, 90, 96, 21, 13],⟨areaIndex (1,2,8),true,(32999/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[52, 1, 88, 91, 54, 74],⟨areaIndex (2,4,8),false,(590097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, false⟩,[53, 2, 89, 92, 51, 42],⟨areaIndex (3,8,9),false,(598807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[53, 32, 87, 93, 27, 82, 79],⟨areaIndex (1,7,8),true,(117613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[53, 6, 32, 22, 100, 25, 86],⟨areaIndex (1,2,7),true,(32593/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,4, false⟩,[52, 61, 88, 89, 20, 69, 68],⟨areaIndex (3,4,8),true,(23829/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[52, 39, 85, 1, 101, 98, 21],⟨areaIndex (0,4,7),true,(168163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[53, 40, 86, 2, 100, 30, 97],⟨areaIndex (0,7,8),true,(6663/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(6663/62500)⟩, ⟨areaIndex (0,4,7),true,(168163/500000)⟩, ⟨areaIndex (3,4,8),true,(23829/200000)⟩,
   ⟨areaIndex (1,2,7),true,(32593/250000)⟩, ⟨areaIndex (1,7,8),true,(117613/1000000)⟩, ⟨areaIndex (3,8,9),false,(598807/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(590097/1000000)⟩, ⟨areaIndex (1,2,8),true,(32999/200000)⟩, ⟨areaIndex (3,4,8),true,(25931/250000)⟩,
   ⟨areaIndex (4,7,9),true,(102689/1000000)⟩, ⟨areaIndex (3,7,9),true,(3011/25000)⟩, ⟨areaIndex (2,5,7),false,(7749/15625)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[54, 41, 87, 3, 85, 18, 2],⟨areaIndex (4,7,8),true,(24571/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[52, 26, 84, 86, 88, 72, 28],⟨areaIndex (3,7,8),true,(2603/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[16, 39, 76, 22, 17, 90],⟨areaIndex (1,5,8),true,(57877/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[53, 33, 20, 80, 107, 106, 105],⟨areaIndex (0,1,7),true,(75947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[54, 34, 21, 81, 65, 101],⟨areaIndex (0,4,7),false,(249813/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[55, 35, 22, 82, 55],⟨areaIndex (4,5,7),false,(127359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[56, 31, 80, 24, 110, 109, 108],⟨areaIndex (0,1,8),true,(112621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[57, 32, 81, 25, 19, 20],⟨areaIndex (3,4,8),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[14, 7, 32, 85, 87, 78, 75],⟨areaIndex (3,7,9),true,(122313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[20, 73, 33, 83, 89, 36],⟨areaIndex (3,5,8),true,(167349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,2, false⟩,[15, 73, 1, 8, 39, 17, 100],⟨areaIndex (1,2,7),true,(14397/100000)⟩⟩, .regular ⟨.polynomial 34,[11, 35],⟨areaIndex (0,2,4),true,(706599/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(706599/1000000)⟩, ⟨areaIndex (1,2,7),true,(14397/100000)⟩, ⟨areaIndex (3,5,8),true,(167349/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(122313/1000000)⟩, ⟨areaIndex (3,4,8),false,(6843/25000)⟩, ⟨areaIndex (0,1,8),true,(112621/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(127359/250000)⟩, ⟨areaIndex (0,4,7),false,(249813/500000)⟩, ⟨areaIndex (0,1,7),true,(75947/500000)⟩,
   ⟨areaIndex (1,5,8),true,(57877/500000)⟩, ⟨areaIndex (3,7,8),true,(2603/25000)⟩, ⟨areaIndex (4,7,8),true,(24571/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[12, 75],⟨areaIndex (0,4,9),true,(353229/500000)⟩⟩, .regular ⟨.polynomial 36,[11, 77],⟨areaIndex (2,3,5),true,(70397/100000)⟩⟩,
   .regular ⟨.polynomial 0,[13, 78],⟨areaIndex (2,4,5),true,(144541/200000)⟩⟩, .regular ⟨.polynomial 37,[8, 110, 100],⟨areaIndex (0,1,4),true,(298621/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[77, 17, 93],⟨areaIndex (0,2,7),false,(452251/1000000)⟩⟩, .regular ⟨.polynomial 39,[115, 112, 19],⟨areaIndex (0,3,4),true,(61029/200000)⟩⟩,
   .regular ⟨.polynomial 40,[116, 110, 8],⟨areaIndex (0,3,5),true,(353349/1000000)⟩⟩, .regular ⟨.polynomial 41,[14, 19, 18],⟨areaIndex (0,4,8),false,(270163/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[112, 20, 84],⟨areaIndex (0,5,7),true,(4572/15625)⟩⟩, .regular ⟨.polynomial 43,[10, 49, 98],⟨areaIndex (1,2,4),true,(18319/50000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 26, 86],⟨areaIndex (1,5,7),true,(326367/1000000)⟩⟩, .regular ⟨.polynomial 45,[21, 14, 86],⟨areaIndex (3,8,9),true,(319433/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(319433/1000000)⟩, ⟨areaIndex (1,5,7),true,(326367/1000000)⟩, ⟨areaIndex (1,2,4),true,(18319/50000)⟩,
   ⟨areaIndex (0,5,7),true,(4572/15625)⟩, ⟨areaIndex (0,4,8),false,(270163/1000000)⟩, ⟨areaIndex (0,3,5),true,(353349/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(61029/200000)⟩, ⟨areaIndex (0,2,7),false,(452251/1000000)⟩, ⟨areaIndex (0,1,4),true,(298621/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(144541/200000)⟩, ⟨areaIndex (2,3,5),true,(70397/100000)⟩, ⟨areaIndex (0,4,9),true,(353229/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[23, 33, 87],⟨areaIndex (4,8,9),true,(19909/62500)⟩⟩, .regular ⟨.polynomial 4,[129, 58, 13, 115, 78],⟨areaIndex (0,2,9),true,(95859/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 43, 41, 103, 76],⟨areaIndex (1,2,7),true,(150453/1000000)⟩⟩, .regular ⟨.polynomial 6,[108, 44, 13, 104, 77],⟨areaIndex (2,3,7),true,(1397/12500)⟩⟩,
   .regular ⟨.polynomial 48,[12, 109, 10, 6, 89],⟨areaIndex (1,3,4),true,(166931/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 62, 16, 106, 90],⟨areaIndex (4,7,9),true,(110059/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 5, 125, 100, 86],⟨areaIndex (3,4,8),true,(60133/500000)⟩⟩, .regular ⟨.polynomial 50,[133, 17, 12, 46, 83],⟨areaIndex (0,2,5),true,(182633/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[47, 96, 9, 106, 43],⟨areaIndex (1,5,8),true,(30607/250000)⟩⟩, .regular ⟨.polynomial 10,[19, 97, 107, 60, 44],⟨areaIndex (3,5,8),true,(84609/500000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 51, 13, 111, 28],⟨areaIndex (0,2,7),true,(237703/1000000)⟩⟩, .regular ⟨.polynomial 53,[133, 60, 130, 1, 27],⟨areaIndex (0,5,8),true,(61917/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(61917/500000)⟩, ⟨areaIndex (0,2,7),true,(237703/1000000)⟩, ⟨areaIndex (3,5,8),true,(84609/500000)⟩,
   ⟨areaIndex (1,5,8),true,(30607/250000)⟩, ⟨areaIndex (0,2,5),true,(182633/1000000)⟩, ⟨areaIndex (3,4,8),true,(60133/500000)⟩,
   ⟨areaIndex (4,7,9),true,(110059/1000000)⟩, ⟨areaIndex (1,3,4),true,(166931/1000000)⟩, ⟨areaIndex (2,3,7),true,(1397/12500)⟩,
   ⟨areaIndex (1,2,7),true,(150453/1000000)⟩, ⟨areaIndex (0,2,9),true,(95859/1000000)⟩, ⟨areaIndex (4,8,9),true,(19909/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[134, 11, 131, 12, 28],⟨areaIndex (0,8,9),true,(216761/1000000)⟩⟩, .regular ⟨.polynomial 14,[11, 107, 24, 116, 94],⟨areaIndex (2,4,9),true,(94793/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[23, 38, 55, 133, 115, 2, 32],⟨areaIndex (0,2,8),true,(224803/1000000)⟩⟩, .regular ⟨.polynomial 19,[127, 116, 16, 120, 126, 24, 92],⟨areaIndex (3,5,7),true,(52271/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 57, 111, 55, 127, 25, 54],⟨areaIndex (1,4,7),true,(39739/250000)⟩⟩, .regular ⟨.polynomial 21,[29, 105, 118, 5, 42, 115, 24],⟨areaIndex (4,5,8),true,(23993/100000)⟩⟩,
   .regular ⟨.polynomial 22,[30, 105, 4, 42, 16, 41, 98],⟨areaIndex (2,7,8),true,(3981/40000)⟩⟩, .regular ⟨.polynomial 55,[25, 106, 138, 34, 141, 13, 35],⟨areaIndex (0,7,9),true,(45657/250000)⟩⟩,
   .regular ⟨.polynomial 23,[142, 139, 13],⟨areaIndex (0,3,4),true,(153133/500000)⟩⟩, .regular ⟨.polynomial 56,[25, 9, 3],⟨areaIndex (0,4,5),true,(93601/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[19, 133, 18],⟨areaIndex (1,2,3),true,(355213/1000000)⟩⟩, .regular ⟨.polynomial 25,[20, 6, 124],⟨areaIndex (1,2,4),true,(402409/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(402409/1000000)⟩, ⟨areaIndex (1,2,3),true,(355213/1000000)⟩, ⟨areaIndex (0,4,5),true,(93601/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(153133/500000)⟩, ⟨areaIndex (0,7,9),true,(45657/250000)⟩, ⟨areaIndex (2,7,8),true,(3981/40000)⟩,
   ⟨areaIndex (4,5,8),true,(23993/100000)⟩, ⟨areaIndex (1,4,7),true,(39739/250000)⟩, ⟨areaIndex (3,5,7),true,(52271/250000)⟩,
   ⟨areaIndex (0,2,8),true,(224803/1000000)⟩, ⟨areaIndex (2,4,9),true,(94793/1000000)⟩, ⟨areaIndex (0,8,9),true,(216761/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[15, 52, 112],⟨areaIndex (1,5,7),true,(333041/1000000)⟩⟩, .regular ⟨.polynomial 59,[99, 123, 7],⟨areaIndex (2,4,8),false,(548647/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[127, 7, 49],⟨areaIndex (2,4,8),true,(15769/50000)⟩⟩, .regular ⟨.polynomial 29,[125, 8, 115],⟨areaIndex (2,5,7),true,(11421/40000)⟩⟩,
   .regular ⟨.polynomial 60,[51, 22, 115],⟨areaIndex (4,8,9),true,(162957/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(355213/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[40],⟨areaIndex (3,4,5),false,(29603/100000)⟩⟩, .regular ⟨.polynomial 33,[40],⟨areaIndex (2,3,4),false,(55459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[117, 133, 57, 21, 24, 106],⟨areaIndex (2,5,7),false,(86597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[118, 134, 58, 22, 11, 42],⟨areaIndex (4,5,7),true,(285589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,4,9, true⟩,[119, 135, 59, 23, 45, 20],⟨areaIndex (4,7,9),true,(11069/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[117, 25, 23, 157, 55, 146, 10],⟨areaIndex (1,7,8),true,(129687/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(129687/1000000)⟩, ⟨areaIndex (4,7,9),true,(11069/100000)⟩, ⟨areaIndex (4,5,7),true,(285589/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(86597/200000)⟩, ⟨areaIndex (2,3,4),false,(55459/200000)⟩, ⟨areaIndex (3,4,5),false,(29603/100000)⟩,
   ⟨areaIndex (1,2,5),true,(355213/1000000)⟩, ⟨areaIndex (4,8,9),true,(162957/500000)⟩, ⟨areaIndex (2,5,7),true,(11421/40000)⟩,
   ⟨areaIndex (2,4,8),true,(15769/50000)⟩, ⟨areaIndex (2,4,8),false,(548647/1000000)⟩, ⟨areaIndex (1,5,7),true,(333041/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[116, 1, 16, 61, 164, 12, 150],⟨areaIndex (1,2,7),true,(78601/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[117, 8, 24, 156, 117],⟨areaIndex (0,8,9),false,(461223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,4, false⟩,[118, 9, 25, 157, 17, 132],⟨areaIndex (3,4,8),true,(30809/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[117, 35, 150, 2, 47, 51, 18],⟨areaIndex (0,4,7),true,(22189/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[118, 36, 151, 3, 57, 25, 162],⟨areaIndex (0,7,8),true,(56911/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[119, 37, 152, 4, 150, 14, 2],⟨areaIndex (4,7,8),true,(129649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[117, 24, 33, 151, 153, 137, 26],⟨areaIndex (3,7,8),true,(52623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[117, 9, 15, 144, 171, 51, 169],⟨areaIndex (0,1,7),true,(39899/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[118, 10, 16, 145, 129, 22],⟨areaIndex (0,4,7),false,(246589/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[119, 11, 17, 146, 21, 15],⟨areaIndex (1,2,7),true,(41951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[120, 12, 18, 147, 120],⟨areaIndex (4,5,7),false,(125763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[121, 29, 145, 20, 175, 55, 173],⟨areaIndex (0,1,8),true,(114691/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114691/1000000)⟩, ⟨areaIndex (4,5,7),false,(125763/250000)⟩, ⟨areaIndex (1,2,7),true,(41951/250000)⟩,
   ⟨areaIndex (0,4,7),false,(246589/500000)⟩, ⟨areaIndex (0,1,7),true,(39899/250000)⟩, ⟨areaIndex (3,7,8),true,(52623/500000)⟩,
   ⟨areaIndex (4,7,8),true,(129649/1000000)⟩, ⟨areaIndex (0,7,8),true,(56911/500000)⟩, ⟨areaIndex (0,4,7),true,(22189/62500)⟩,
   ⟨areaIndex (3,4,8),true,(30809/250000)⟩, ⟨areaIndex (0,8,9),false,(461223/1000000)⟩, ⟨areaIndex (1,2,7),true,(78601/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[122, 30, 146, 21, 16, 17],⟨areaIndex (3,4,8),false,(259703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[23, 7, 30, 150, 152, 143, 49],⟨areaIndex (3,7,9),true,(65691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[17, 138, 31, 148, 20, 25],⟨areaIndex (1,5,8),true,(36957/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[18, 139, 32, 149, 61, 35],⟨areaIndex (3,5,8),true,(196113/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 33],⟨areaIndex (0,2,4),true,(720197/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 140],⟨areaIndex (0,4,9),true,(89209/125000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 142],⟨areaIndex (2,3,5),true,(88137/125000)⟩⟩, .regular ⟨.polynomial 0,[13, 143],⟨areaIndex (2,4,5),true,(729499/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 175, 165],⟨areaIndex (0,1,4),true,(300691/1000000)⟩⟩, .regular ⟨.polynomial 38,[142, 17, 158],⟨areaIndex (0,2,7),false,(433553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[180, 177, 19],⟨areaIndex (0,3,4),true,(77309/250000)⟩⟩, .regular ⟨.polynomial 40,[181, 47, 7],⟨areaIndex (0,3,5),true,(412947/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(412947/1000000)⟩, ⟨areaIndex (0,3,4),true,(77309/250000)⟩, ⟨areaIndex (0,2,7),false,(433553/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(300691/1000000)⟩, ⟨areaIndex (2,4,5),true,(729499/1000000)⟩, ⟨areaIndex (2,3,5),true,(88137/125000)⟩,
   ⟨areaIndex (0,4,9),true,(89209/125000)⟩, ⟨areaIndex (0,2,4),true,(720197/1000000)⟩, ⟨areaIndex (3,5,8),true,(196113/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(36957/250000)⟩, ⟨areaIndex (3,7,9),true,(65691/500000)⟩, ⟨areaIndex (3,4,8),false,(259703/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 41,[15, 19, 18],⟨areaIndex (0,4,8),false,(249707/1000000)⟩⟩, .regular ⟨.polynomial 42,[49, 20, 149],⟨areaIndex (0,5,7),true,(10333/31250)⟩⟩,
   .regular ⟨.polynomial 43,[16, 45, 163],⟨areaIndex (1,2,4),true,(5247/12500)⟩⟩, .regular ⟨.polynomial 44,[12, 27, 151],⟨areaIndex (1,5,7),true,(74103/200000)⟩⟩,
   .regular ⟨.polynomial 45,[21, 14, 151],⟨areaIndex (3,8,9),true,(82407/250000)⟩⟩, .regular ⟨.polynomial 46,[23, 30, 152],⟨areaIndex (4,8,9),true,(333339/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[194, 52, 13, 180, 143],⟨areaIndex (0,2,9),true,(97687/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 39, 37, 168, 141],⟨areaIndex (1,2,7),true,(10839/62500)⟩⟩,
   .regular ⟨.polynomial 6,[173, 40, 13, 169, 142],⟨areaIndex (2,3,7),true,(112737/1000000)⟩⟩, .regular ⟨.polynomial 48,[12, 174, 10, 6, 154],⟨areaIndex (1,3,4),true,(187633/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[196, 15, 10, 40, 146],⟨areaIndex (0,2,5),true,(42873/200000)⟩⟩, .regular ⟨.polynomial 51,[41, 159, 7, 169, 38],⟨areaIndex (1,5,8),true,(155877/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(155877/1000000)⟩, ⟨areaIndex (0,2,5),true,(42873/200000)⟩, ⟨areaIndex (1,3,4),true,(187633/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(112737/1000000)⟩, ⟨areaIndex (1,2,7),true,(10839/62500)⟩, ⟨areaIndex (0,2,9),true,(97687/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(333339/1000000)⟩, ⟨areaIndex (3,8,9),true,(82407/250000)⟩, ⟨areaIndex (1,5,7),true,(74103/200000)⟩,
   ⟨areaIndex (1,2,4),true,(5247/12500)⟩, ⟨areaIndex (0,5,7),true,(10333/31250)⟩, ⟨areaIndex (0,4,8),false,(249707/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 10,[17, 160, 170, 56, 39],⟨areaIndex (3,5,8),true,(98177/500000)⟩⟩, .regular ⟨.polynomial 52,[33, 45, 11, 174, 26],⟨areaIndex (0,2,7),true,(52527/200000)⟩⟩,
   .regular ⟨.polynomial 61,[34, 171, 54, 175, 16],⟨areaIndex (4,7,9),true,(115329/1000000)⟩⟩, .regular ⟨.polynomial 53,[197, 57, 194, 2, 26],⟨areaIndex (0,5,8),true,(156233/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[198, 10, 195, 11, 27],⟨areaIndex (0,8,9),true,(237409/1000000)⟩⟩, .regular ⟨.polynomial 13,[199, 11, 196, 12, 39],⟨areaIndex (3,4,8),true,(133679/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 172, 24, 181, 159],⟨areaIndex (2,4,9),true,(95861/1000000)⟩⟩, .regular ⟨.polynomial 16,[23, 38, 51, 198, 180, 3, 32],⟨areaIndex (0,2,8),true,(246727/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[192, 181, 16, 185, 191, 24, 157],⟨areaIndex (3,5,7),true,(54159/250000)⟩⟩, .regular ⟨.polynomial 54,[11, 53, 176, 51, 192, 25, 119],⟨areaIndex (1,4,7),true,(170289/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[210, 177, 29, 193, 25, 13, 159],⟨areaIndex (0,3,7),true,(141163/1000000)⟩⟩, .regular ⟨.polynomial 21,[30, 171, 184, 7, 43, 181, 25],⟨areaIndex (4,5,8),true,(52831/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(52831/200000)⟩, ⟨areaIndex (0,3,7),true,(141163/1000000)⟩, ⟨areaIndex (1,4,7),true,(170289/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(54159/250000)⟩, ⟨areaIndex (0,2,8),true,(246727/1000000)⟩, ⟨areaIndex (2,4,9),true,(95861/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(133679/1000000)⟩, ⟨areaIndex (0,8,9),true,(237409/1000000)⟩, ⟨areaIndex (0,5,8),true,(156233/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(115329/1000000)⟩, ⟨areaIndex (0,2,7),true,(52527/200000)⟩, ⟨areaIndex (3,5,8),true,(98177/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 22,[31, 171, 5, 43, 17, 42, 164],⟨areaIndex (2,7,8),true,(51443/500000)⟩⟩, .regular ⟨.polynomial 55,[26, 172, 204, 35, 207, 10, 36],⟨areaIndex (0,7,9),true,(39817/200000)⟩⟩,
   .regular ⟨.polynomial 23,[208, 205, 8],⟨areaIndex (0,3,4),true,(319679/1000000)⟩⟩, .regular ⟨.polynomial 56,[26, 11, 3],⟨areaIndex (0,4,5),true,(170681/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 199, 19],⟨areaIndex (1,2,3),true,(379161/1000000)⟩⟩, .regular ⟨.polynomial 25,[21, 7, 190],⟨areaIndex (1,2,4),true,(436713/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[18, 54, 178],⟨areaIndex (1,5,7),true,(94641/250000)⟩⟩, .regular ⟨.polynomial 59,[165, 189, 7],⟨areaIndex (2,4,8),false,(262211/500000)⟩⟩,
   .regular ⟨.polynomial 28,[193, 7, 50],⟨areaIndex (2,4,8),true,(65107/200000)⟩⟩, .regular ⟨.polynomial 29,[191, 8, 181],⟨areaIndex (2,5,7),true,(144443/500000)⟩⟩,
   .regular ⟨.polynomial 60,[52, 19, 181],⟨areaIndex (4,8,9),true,(168989/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(379161/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(379161/1000000)⟩, ⟨areaIndex (4,8,9),true,(168989/500000)⟩, ⟨areaIndex (2,5,7),true,(144443/500000)⟩,
   ⟨areaIndex (2,4,8),true,(65107/200000)⟩, ⟨areaIndex (2,4,8),false,(262211/500000)⟩, ⟨areaIndex (1,5,7),true,(94641/250000)⟩,
   ⟨areaIndex (1,2,4),true,(436713/1000000)⟩, ⟨areaIndex (1,2,3),true,(379161/1000000)⟩, ⟨areaIndex (0,4,5),true,(170681/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(319679/1000000)⟩, ⟨areaIndex (0,7,9),true,(39817/200000)⟩, ⟨areaIndex (2,7,8),true,(51443/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[41],⟨areaIndex (3,4,5),false,(36863/125000)⟩⟩, .regular ⟨.polynomial 33,[41],⟨areaIndex (2,3,4),false,(270501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[183, 199, 58, 24, 27, 172],⟨areaIndex (2,5,7),false,(20547/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,4,5, false⟩,[184, 200, 59, 25, 11, 43],⟨areaIndex (4,5,7),true,(62357/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[182, 27, 24, 222, 56, 211, 9],⟨areaIndex (1,7,8),true,(138031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[181, 6, 24, 220, 181],⟨areaIndex (0,8,9),false,(449159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[180, 33, 213, 34, 45, 49, 15],⟨areaIndex (0,4,7),true,(90413/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[181, 34, 214, 35, 55, 23, 225],⟨areaIndex (0,7,8),true,(117123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[182, 35, 215, 36, 213, 11, 26],⟨areaIndex (4,7,8),true,(67163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[180, 21, 33, 214, 216, 200, 24],⟨areaIndex (3,7,8),true,(53021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[180, 6, 12, 207, 234, 49, 232],⟨areaIndex (0,1,7),true,(80529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[181, 7, 13, 208, 17, 11],⟨areaIndex (1,2,7),true,(91553/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(91553/500000)⟩, ⟨areaIndex (0,1,7),true,(80529/500000)⟩, ⟨areaIndex (3,7,8),true,(53021/500000)⟩,
   ⟨areaIndex (4,7,8),true,(67163/500000)⟩, ⟨areaIndex (0,7,8),true,(117123/1000000)⟩, ⟨areaIndex (0,4,7),true,(90413/250000)⟩,
   ⟨areaIndex (0,8,9),false,(449159/1000000)⟩, ⟨areaIndex (1,7,8),true,(138031/1000000)⟩, ⟨areaIndex (4,5,7),true,(62357/200000)⟩,
   ⟨areaIndex (2,5,7),false,(20547/50000)⟩, ⟨areaIndex (2,3,4),false,(270501/1000000)⟩, ⟨areaIndex (3,4,5),false,(36863/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[182, 8, 14, 209, 182],⟨areaIndex (4,5,7),false,(499691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[183, 25, 207, 16, 237, 52, 235],⟨areaIndex (0,1,8),true,(114909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[184, 26, 208, 17, 12, 13],⟨areaIndex (3,4,8),false,(128241/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[19, 6, 26, 212, 214, 205, 46],⟨areaIndex (3,7,9),true,(134963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 200, 27, 210, 16, 21],⟨areaIndex (1,5,8),true,(171481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 201, 28, 211, 58, 32],⟨areaIndex (3,5,8),true,(208597/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[10, 29],⟨areaIndex (0,2,4),true,(726859/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 202],⟨areaIndex (0,4,9),true,(716973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 204],⟨areaIndex (2,3,5),true,(176473/250000)⟩⟩, .regular ⟨.polynomial 0,[12, 205],⟨areaIndex (2,4,5),true,(22943/31250)⟩⟩,
   .regular ⟨.polynomial 37,[8, 237, 227],⟨areaIndex (0,1,4),true,(300909/1000000)⟩⟩, .regular ⟨.polynomial 38,[204, 16, 220],⟨areaIndex (0,2,7),false,(17077/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(17077/40000)⟩, ⟨areaIndex (0,1,4),true,(300909/1000000)⟩, ⟨areaIndex (2,4,5),true,(22943/31250)⟩,
   ⟨areaIndex (2,3,5),true,(176473/250000)⟩, ⟨areaIndex (0,4,9),true,(716973/1000000)⟩, ⟨areaIndex (0,2,4),true,(726859/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(208597/1000000)⟩, ⟨areaIndex (1,5,8),true,(171481/1000000)⟩, ⟨areaIndex (3,7,9),true,(134963/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(128241/500000)⟩, ⟨areaIndex (0,1,8),true,(114909/1000000)⟩, ⟨areaIndex (4,5,7),false,(499691/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 40,[242, 44, 6],⟨areaIndex (0,3,5),true,(45783/100000)⟩⟩, .regular ⟨.polynomial 62,[38, 35, 9],⟨areaIndex (0,3,9),true,(475211/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[46, 18, 210],⟨areaIndex (0,5,7),true,(91589/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 41, 224],⟨areaIndex (1,2,4),true,(89279/200000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 23, 212],⟨areaIndex (1,5,7),true,(25157/62500)⟩⟩, .regular ⟨.polynomial 45,[19, 13, 212],⟨areaIndex (3,8,9),true,(66801/200000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 51, 213],⟨areaIndex (4,8,9),true,(68531/200000)⟩⟩, .regular ⟨.polynomial 4,[255, 48, 12, 241, 204],⟨areaIndex (0,2,9),true,(49307/500000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 34, 32, 229, 202],⟨areaIndex (1,2,7),true,(93139/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 234, 42, 5, 214],⟨areaIndex (1,3,4),true,(202293/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[256, 13, 9, 34, 206],⟨areaIndex (0,2,5),true,(120807/500000)⟩⟩, .regular ⟨.polynomial 51,[35, 219, 6, 229, 32],⟨areaIndex (1,5,8),true,(1769/10000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1769/10000)⟩, ⟨areaIndex (0,2,5),true,(120807/500000)⟩, ⟨areaIndex (1,3,4),true,(202293/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(93139/500000)⟩, ⟨areaIndex (0,2,9),true,(49307/500000)⟩, ⟨areaIndex (4,8,9),true,(68531/200000)⟩,
   ⟨areaIndex (3,8,9),true,(66801/200000)⟩, ⟨areaIndex (1,5,7),true,(25157/62500)⟩, ⟨areaIndex (1,2,4),true,(89279/200000)⟩,
   ⟨areaIndex (0,5,7),true,(91589/250000)⟩, ⟨areaIndex (0,3,9),true,(475211/1000000)⟩, ⟨areaIndex (0,3,5),true,(45783/100000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 10,[15, 220, 230, 51, 33],⟨areaIndex (3,5,8),true,(208777/1000000)⟩⟩, .regular ⟨.polynomial 52,[30, 39, 10, 234, 24],⟨areaIndex (0,2,7),true,(55453/200000)⟩⟩,
   .regular ⟨.polynomial 52,[31, 40, 11, 235, 14],⟨areaIndex (4,5,7),true,(324523/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 232, 49, 236, 15],⟨areaIndex (4,7,9),true,(122149/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[258, 52, 255, 3, 25],⟨areaIndex (0,5,8),true,(42871/250000)⟩⟩, .regular ⟨.polynomial 13,[259, 10, 256, 11, 26],⟨areaIndex (0,8,9),true,(49071/200000)⟩⟩,
   .regular ⟨.polynomial 13,[260, 11, 257, 12, 36],⟨areaIndex (3,4,8),true,(17513/125000)⟩⟩, .regular ⟨.polynomial 14,[11, 233, 23, 242, 220],⟨areaIndex (2,4,9),true,(96361/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 36, 46, 259, 241, 3, 31],⟨areaIndex (0,2,8),true,(51553/200000)⟩⟩, .regular ⟨.polynomial 19,[253, 242, 16, 246, 252, 23, 218],⟨areaIndex (3,5,7),true,(222081/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[12, 48, 237, 46, 253, 24, 180],⟨areaIndex (1,4,7),true,(44647/250000)⟩⟩, .regular ⟨.polynomial 63,[56, 240, 237, 9, 21, 244, 223],⟨areaIndex (2,3,7),true,(113289/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(113289/1000000)⟩, ⟨areaIndex (1,4,7),true,(44647/250000)⟩, ⟨areaIndex (3,5,7),true,(222081/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(51553/200000)⟩, ⟨areaIndex (2,4,9),true,(96361/1000000)⟩, ⟨areaIndex (3,4,8),true,(17513/125000)⟩,
   ⟨areaIndex (0,8,9),true,(49071/200000)⟩, ⟨areaIndex (0,5,8),true,(42871/250000)⟩, ⟨areaIndex (4,7,9),true,(122149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(324523/1000000)⟩, ⟨areaIndex (0,2,7),true,(55453/200000)⟩, ⟨areaIndex (3,5,8),true,(208777/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 20,[272, 239, 29, 255, 25, 0, 221],⟨areaIndex (0,3,7),true,(142207/1000000)⟩⟩, .regular ⟨.polynomial 21,[30, 233, 246, 8, 42, 243, 25],⟨areaIndex (4,5,8),true,(274473/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[31, 233, 6, 42, 18, 41, 226],⟨areaIndex (2,7,8),true,(104677/1000000)⟩⟩, .regular ⟨.polynomial 55,[60, 234, 266, 35, 269, 11, 36],⟨areaIndex (0,7,9),true,(209143/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 45, 249],⟨areaIndex (0,2,4),true,(731917/1000000)⟩⟩, .regular ⟨.polynomial 23,[271, 268, 10],⟨areaIndex (0,3,4),true,(40763/125000)⟩⟩,
   .regular ⟨.polynomial 57,[21, 261, 6],⟨areaIndex (1,2,3),true,(392567/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 8, 252],⟨areaIndex (1,2,4),true,(228933/500000)⟩⟩,
   .regular ⟨.polynomial 58,[20, 51, 240],⟨areaIndex (1,5,7),true,(407931/1000000)⟩⟩, .regular ⟨.polynomial 59,[227, 251, 7],⟨areaIndex (2,4,8),false,(64263/125000)⟩⟩,
   .regular ⟨.polynomial 28,[255, 7, 49],⟨areaIndex (2,4,8),true,(332003/1000000)⟩⟩, .regular ⟨.polynomial 29,[253, 8, 243],⟨areaIndex (2,5,7),true,(290677/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(290677/1000000)⟩, ⟨areaIndex (2,4,8),true,(332003/1000000)⟩, ⟨areaIndex (2,4,8),false,(64263/125000)⟩,
   ⟨areaIndex (1,5,7),true,(407931/1000000)⟩, ⟨areaIndex (1,2,4),true,(228933/500000)⟩, ⟨areaIndex (1,2,3),true,(392567/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(40763/125000)⟩, ⟨areaIndex (0,2,4),true,(731917/1000000)⟩, ⟨areaIndex (0,7,9),true,(209143/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(104677/1000000)⟩, ⟨areaIndex (4,5,8),true,(274473/1000000)⟩, ⟨areaIndex (0,3,7),true,(142207/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[51, 20, 243],⟨areaIndex (4,8,9),true,(13979/40000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(392567/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[41],⟨areaIndex (3,4,5),false,(73527/250000)⟩⟩, .regular ⟨.polynomial 33,[41],⟨areaIndex (2,3,4),false,(8307/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[245, 261, 57, 26, 29, 234],⟨areaIndex (2,5,7),false,(401437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[243, 28, 24, 283, 54, 272, 8],⟨areaIndex (1,7,8),true,(142421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[242, 5, 24, 281, 242],⟨areaIndex (0,8,9),false,(218831/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[241, 19, 274, 34, 44, 14, 13],⟨areaIndex (0,4,7),true,(365429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[242, 20, 275, 35, 54, 23, 286],⟨areaIndex (0,7,8),true,(23731/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[243, 21, 276, 36, 274, 10, 26],⟨areaIndex (4,7,8),true,(137671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[241, 20, 34, 275, 277, 261, 24],⟨areaIndex (3,7,8),true,(106617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[241, 32, 11, 268, 295, 48, 293],⟨areaIndex (0,1,7),true,(10097/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(10097/62500)⟩, ⟨areaIndex (3,7,8),true,(106617/1000000)⟩, ⟨areaIndex (4,7,8),true,(137671/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23731/200000)⟩, ⟨areaIndex (0,4,7),true,(365429/1000000)⟩, ⟨areaIndex (0,8,9),false,(218831/500000)⟩,
   ⟨areaIndex (1,7,8),true,(142421/1000000)⟩, ⟨areaIndex (2,5,7),false,(401437/1000000)⟩, ⟨areaIndex (2,3,4),false,(8307/31250)⟩,
   ⟨areaIndex (3,4,5),false,(73527/250000)⟩, ⟨areaIndex (1,2,5),true,(392567/1000000)⟩, ⟨areaIndex (4,8,9),true,(13979/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[242, 33, 12, 269, 16, 10],⟨areaIndex (1,2,7),true,(96191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[243, 34, 13, 270, 243],⟨areaIndex (4,5,7),false,(4979/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[244, 24, 268, 15, 298, 51, 296],⟨areaIndex (0,1,8),true,(28733/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[245, 25, 269, 16, 11, 12],⟨areaIndex (3,4,8),false,(63569/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 6, 25, 273, 275, 266, 46],⟨areaIndex (3,7,9),true,(136597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 261, 26, 271, 15, 20],⟨areaIndex (1,5,8),true,(185449/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 261],⟨areaIndex (0,4,9),true,(143701/200000)⟩⟩, .regular ⟨.polynomial 36,[8, 263],⟨areaIndex (2,3,5),true,(706467/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 264],⟨areaIndex (2,4,5),true,(737521/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 296, 286],⟨areaIndex (0,1,4),true,(75233/250000)⟩⟩,
   .regular ⟨.polynomial 38,[44, 14, 279],⟨areaIndex (0,2,4),true,(367847/500000)⟩⟩, .regular ⟨.polynomial 38,[264, 15, 280],⟨areaIndex (0,2,7),false,(105787/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(105787/250000)⟩, ⟨areaIndex (0,2,4),true,(367847/500000)⟩, ⟨areaIndex (0,1,4),true,(75233/250000)⟩,
   ⟨areaIndex (2,4,5),true,(737521/1000000)⟩, ⟨areaIndex (2,3,5),true,(706467/1000000)⟩, ⟨areaIndex (0,4,9),true,(143701/200000)⟩,
   ⟨areaIndex (1,5,8),true,(185449/1000000)⟩, ⟨areaIndex (3,7,9),true,(136597/1000000)⟩, ⟨areaIndex (3,4,8),false,(63569/250000)⟩,
   ⟨areaIndex (0,1,8),true,(28733/250000)⟩, ⟨areaIndex (4,5,7),false,(4979/10000)⟩, ⟨areaIndex (1,2,7),true,(96191/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 62,[35, 32, 7],⟨areaIndex (0,3,9),true,(487947/1000000)⟩⟩, .regular ⟨.polynomial 42,[44, 16, 269],⟨areaIndex (0,5,7),true,(383139/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 39, 283],⟨areaIndex (1,2,4),true,(46397/100000)⟩⟩, .regular ⟨.polynomial 44,[9, 21, 271],⟨areaIndex (1,5,7),true,(42087/100000)⟩⟩,
   .regular ⟨.polynomial 45,[17, 11, 271],⟨areaIndex (3,8,9),true,(168107/500000)⟩⟩, .regular ⟨.polynomial 46,[19, 49, 272],⟨areaIndex (4,8,9),true,(17641/50000)⟩⟩,
   .regular ⟨.polynomial 4,[314, 46, 7, 300, 263],⟨areaIndex (0,2,9),true,(99733/1000000)⟩⟩, .regular ⟨.polynomial 47,[4, 31, 29, 288, 261],⟨areaIndex (1,2,7),true,(97197/500000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 293, 38, 5, 273],⟨areaIndex (1,3,4),true,(212051/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 277, 5, 287, 28],⟨areaIndex (1,5,8),true,(188447/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[14, 278, 288, 48, 29],⟨areaIndex (3,5,8),true,(107557/500000)⟩⟩, .regular ⟨.polynomial 52,[27, 35, 9, 292, 21],⟨areaIndex (0,2,7),true,(35613/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(35613/125000)⟩, ⟨areaIndex (3,5,8),true,(107557/500000)⟩, ⟨areaIndex (1,5,8),true,(188447/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(212051/1000000)⟩, ⟨areaIndex (1,2,7),true,(97197/500000)⟩, ⟨areaIndex (0,2,9),true,(99733/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(17641/50000)⟩, ⟨areaIndex (3,8,9),true,(168107/500000)⟩, ⟨areaIndex (1,5,7),true,(42087/100000)⟩,
   ⟨areaIndex (1,2,4),true,(46397/100000)⟩, ⟨areaIndex (0,5,7),true,(383139/1000000)⟩, ⟨areaIndex (0,3,9),true,(487947/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 52,[28, 36, 10, 293, 12],⟨areaIndex (4,5,7),true,(167617/500000)⟩⟩, .regular ⟨.polynomial 61,[29, 290, 45, 294, 13],⟨areaIndex (4,7,9),true,(3157/25000)⟩⟩,
   .regular ⟨.polynomial 53,[316, 48, 313, 3, 22],⟨areaIndex (0,5,8),true,(179063/1000000)⟩⟩, .regular ⟨.polynomial 13,[317, 9, 314, 10, 23],⟨areaIndex (0,8,9),true,(25201/100000)⟩⟩,
   .regular ⟨.polynomial 13,[318, 10, 315, 11, 33],⟨areaIndex (3,4,8),true,(73207/500000)⟩⟩, .regular ⟨.polynomial 14,[10, 291, 22, 300, 278],⟨areaIndex (2,4,9),true,(48337/500000)⟩⟩,
   .regular ⟨.polynomial 16,[21, 33, 42, 317, 299, 3, 28],⟨areaIndex (0,2,8),true,(263499/1000000)⟩⟩, .regular ⟨.polynomial 19,[311, 300, 15, 304, 310, 22, 276],⟨areaIndex (3,5,7),true,(56321/250000)⟩⟩,
   .regular ⟨.polynomial 54,[11, 44, 295, 42, 311, 23, 238],⟨areaIndex (1,4,7),true,(183833/1000000)⟩⟩, .regular ⟨.polynomial 63,[51, 298, 295, 9, 20, 302, 281],⟨areaIndex (2,3,7),true,(116121/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[330, 297, 23, 313, 24, 0, 279],⟨areaIndex (0,3,7),true,(9023/62500)⟩⟩, .regular ⟨.polynomial 21,[24, 291, 304, 8, 39, 301, 23],⟨areaIndex (4,5,8),true,(3517/12500)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(3517/12500)⟩, ⟨areaIndex (0,3,7),true,(9023/62500)⟩, ⟨areaIndex (2,3,7),true,(116121/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(183833/1000000)⟩, ⟨areaIndex (3,5,7),true,(56321/250000)⟩, ⟨areaIndex (0,2,8),true,(263499/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(48337/500000)⟩, ⟨areaIndex (3,4,8),true,(73207/500000)⟩, ⟨areaIndex (0,8,9),true,(25201/100000)⟩,
   ⟨areaIndex (0,5,8),true,(179063/1000000)⟩, ⟨areaIndex (4,7,9),true,(3157/25000)⟩, ⟨areaIndex (4,5,7),true,(167617/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 22,[25, 291, 6, 39, 17, 38, 284],⟨areaIndex (2,7,8),true,(10637/100000)⟩⟩, .regular ⟨.polynomial 55,[55, 292, 324, 32, 327, 11, 33],⟨areaIndex (0,7,9),true,(26927/125000)⟩⟩,
   .regular ⟨.polynomial 65,[291, 56, 46],⟨areaIndex (0,2,3),false,(821297/1000000)⟩⟩, .regular ⟨.polynomial 64,[15, 43, 308],⟨areaIndex (0,2,4),true,(743333/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[16, 26, 47],⟨areaIndex (0,2,5),true,(133303/500000)⟩⟩, .regular ⟨.polynomial 23,[331, 328, 12],⟨areaIndex (0,3,4),true,(166207/500000)⟩⟩,
   .regular ⟨.polynomial 57,[22, 321, 8],⟨areaIndex (1,2,3),true,(80703/200000)⟩⟩, .regular ⟨.polynomial 25,[23, 10, 312],⟨areaIndex (1,2,4),true,(471227/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 50, 300],⟨areaIndex (1,5,7),true,(105967/250000)⟩⟩, .regular ⟨.polynomial 59,[287, 311, 9],⟨areaIndex (2,4,8),false,(507217/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[315, 9, 48],⟨areaIndex (2,4,8),true,(337041/1000000)⟩⟩, .regular ⟨.polynomial 29,[313, 10, 303],⟨areaIndex (2,5,7),true,(29237/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(29237/100000)⟩, ⟨areaIndex (2,4,8),true,(337041/1000000)⟩, ⟨areaIndex (2,4,8),false,(507217/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105967/250000)⟩, ⟨areaIndex (1,2,4),true,(471227/1000000)⟩, ⟨areaIndex (1,2,3),true,(80703/200000)⟩,
   ⟨areaIndex (0,3,4),true,(166207/500000)⟩, ⟨areaIndex (0,2,5),true,(133303/500000)⟩, ⟨areaIndex (0,2,4),true,(743333/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(821297/1000000)⟩, ⟨areaIndex (0,7,9),true,(26927/125000)⟩, ⟨areaIndex (2,7,8),true,(10637/100000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 60,[50, 22, 303],⟨areaIndex (4,8,9),true,(356951/1000000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(80703/200000)⟩⟩,
   .regular ⟨.polynomial 32,[42],⟨areaIndex (3,4,5),false,(293533/1000000)⟩⟩, .regular ⟨.polynomial 33,[42],⟨areaIndex (2,3,4),false,(262479/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[305, 321, 56, 28, 11, 294],⟨areaIndex (2,5,7),false,(395023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[303, 30, 26, 343, 53, 332, 8],⟨areaIndex (1,7,8),true,(36179/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[302, 5, 26, 341, 302],⟨areaIndex (0,8,9),false,(215093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[301, 21, 334, 35, 45, 15, 13],⟨areaIndex (0,4,7),true,(184517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[302, 22, 335, 36, 53, 25, 346],⟨areaIndex (0,7,8),true,(119517/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[303, 23, 336, 37, 334, 10, 28],⟨areaIndex (4,7,8),true,(17583/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[301, 22, 36, 335, 337, 321, 26],⟨areaIndex (3,7,8),true,(21391/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[301, 34, 11, 328, 355, 49, 353],⟨areaIndex (0,1,7),true,(161959/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(161959/1000000)⟩, ⟨areaIndex (3,7,8),true,(21391/200000)⟩, ⟨areaIndex (4,7,8),true,(17583/125000)⟩,
   ⟨areaIndex (0,7,8),true,(119517/1000000)⟩, ⟨areaIndex (0,4,7),true,(184517/500000)⟩, ⟨areaIndex (0,8,9),false,(215093/500000)⟩,
   ⟨areaIndex (1,7,8),true,(36179/250000)⟩, ⟨areaIndex (2,5,7),false,(395023/1000000)⟩, ⟨areaIndex (2,3,4),false,(262479/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(293533/1000000)⟩, ⟨areaIndex (1,2,5),true,(80703/200000)⟩, ⟨areaIndex (4,8,9),true,(356951/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[302, 35, 12, 329, 16, 10],⟨areaIndex (1,2,7),true,(198847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[303, 36, 13, 330, 303],⟨areaIndex (4,5,7),false,(496207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[304, 26, 328, 15, 358, 52, 356],⟨areaIndex (0,1,8),true,(22987/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[305, 27, 329, 16, 11, 12],⟨areaIndex (3,4,8),false,(252657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[18, 6, 27, 333, 335, 326, 47],⟨areaIndex (3,7,9),true,(68797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[12, 321, 28, 331, 15, 20],⟨areaIndex (1,5,8),true,(19479/100000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 322],⟨areaIndex (2,3,5),true,(141361/200000)⟩⟩, .regular ⟨.polynomial 0,[9, 323],⟨areaIndex (2,4,5),true,(370257/500000)⟩⟩,
   .regular ⟨.polynomial 37,[5, 355, 345],⟨areaIndex (0,1,4),true,(60187/200000)⟩⟩, .regular ⟨.polynomial 38,[45, 13, 338],⟨areaIndex (0,2,4),true,(373469/500000)⟩⟩,
   .regular ⟨.polynomial 38,[323, 14, 339],⟨areaIndex (0,2,7),false,(419543/1000000)⟩⟩, .regular ⟨.polynomial 62,[36, 33, 6],⟨areaIndex (0,3,9),true,(248689/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(248689/500000)⟩, ⟨areaIndex (0,2,7),false,(419543/1000000)⟩, ⟨areaIndex (0,2,4),true,(373469/500000)⟩,
   ⟨areaIndex (0,1,4),true,(60187/200000)⟩, ⟨areaIndex (2,4,5),true,(370257/500000)⟩, ⟨areaIndex (2,3,5),true,(141361/200000)⟩,
   ⟨areaIndex (1,5,8),true,(19479/100000)⟩, ⟨areaIndex (3,7,9),true,(68797/500000)⟩, ⟨areaIndex (3,4,8),false,(252657/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(22987/200000)⟩, ⟨areaIndex (4,5,7),false,(496207/1000000)⟩, ⟨areaIndex (1,2,7),true,(198847/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 42,[45, 15, 328],⟨areaIndex (0,5,7),true,(19579/50000)⟩⟩, .regular ⟨.polynomial 43,[12, 40, 342],⟨areaIndex (1,2,4),true,(2973/6250)⟩⟩,
   .regular ⟨.polynomial 44,[8, 20, 330],⟨areaIndex (1,5,7),true,(216253/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 10, 330],⟨areaIndex (3,8,9),true,(337549/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 50, 331],⟨areaIndex (4,8,9),true,(44993/125000)⟩⟩, .regular ⟨.polynomial 4,[373, 47, 7, 359, 322],⟨areaIndex (0,2,9),true,(50559/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 349, 0, 351, 39],⟨areaIndex (2,4,9),true,(2479/25000)⟩⟩, .regular ⟨.polynomial 47,[5, 31, 29, 348, 321],⟨areaIndex (1,2,7),true,(50081/250000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 336, 5, 346, 27],⟨areaIndex (1,5,8),true,(196823/1000000)⟩⟩, .regular ⟨.polynomial 10,[14, 337, 347, 49, 28],⟨areaIndex (3,5,8),true,(219441/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[26, 34, 9, 351, 20],⟨areaIndex (0,2,7),true,(290829/1000000)⟩⟩, .regular ⟨.polynomial 52,[27, 35, 10, 352, 12],⟨areaIndex (4,5,7),true,(85993/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(85993/250000)⟩, ⟨areaIndex (0,2,7),true,(290829/1000000)⟩, ⟨areaIndex (3,5,8),true,(219441/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(196823/1000000)⟩, ⟨areaIndex (1,2,7),true,(50081/250000)⟩, ⟨areaIndex (2,4,9),true,(2479/25000)⟩,
   ⟨areaIndex (0,2,9),true,(50559/500000)⟩, ⟨areaIndex (4,8,9),true,(44993/125000)⟩, ⟨areaIndex (3,8,9),true,(337549/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(216253/500000)⟩, ⟨areaIndex (1,2,4),true,(2973/6250)⟩, ⟨areaIndex (0,5,7),true,(19579/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 61,[28, 349, 46, 353, 13],⟨areaIndex (4,7,9),true,(64777/500000)⟩⟩, .regular ⟨.polynomial 53,[375, 49, 372, 3, 21],⟨areaIndex (0,5,8),true,(92169/500000)⟩⟩,
   .regular ⟨.polynomial 13,[376, 9, 373, 10, 22],⟨areaIndex (0,8,9),true,(128369/500000)⟩⟩, .regular ⟨.polynomial 13,[377, 10, 374, 11, 32],⟨areaIndex (3,4,8),true,(150787/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[20, 31, 40, 375, 357, 2, 26],⟨areaIndex (0,2,8),true,(133853/500000)⟩⟩, .regular ⟨.polynomial 68,[362, 29, 47, 9, 19, 368, 50],⟨areaIndex (1,4,7),true,(47253/250000)⟩⟩,
   .regular ⟨.polynomial 19,[370, 359, 15, 363, 369, 22, 335],⟨areaIndex (3,5,7),true,(113709/500000)⟩⟩, .regular ⟨.polynomial 63,[49, 356, 353, 8, 19, 360, 339],⟨areaIndex (2,3,7),true,(11841/100000)⟩⟩,
   .regular ⟨.polynomial 20,[388, 355, 22, 371, 23, 0, 337],⟨areaIndex (0,3,7),true,(36651/250000)⟩⟩, .regular ⟨.polynomial 21,[23, 349, 362, 7, 37, 359, 22],⟨areaIndex (4,5,8),true,(288239/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 349, 15, 37, 16, 36, 342],⟨areaIndex (2,7,8),true,(108551/1000000)⟩⟩, .regular ⟨.polynomial 55,[53, 350, 382, 30, 385, 10, 31],⟨areaIndex (0,7,9),true,(220691/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(220691/1000000)⟩, ⟨areaIndex (2,7,8),true,(108551/1000000)⟩, ⟨areaIndex (4,5,8),true,(288239/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(36651/250000)⟩, ⟨areaIndex (2,3,7),true,(11841/100000)⟩, ⟨areaIndex (3,5,7),true,(113709/500000)⟩,
   ⟨areaIndex (1,4,7),true,(47253/250000)⟩, ⟨areaIndex (0,2,8),true,(133853/500000)⟩, ⟨areaIndex (3,4,8),true,(150787/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(128369/500000)⟩, ⟨areaIndex (0,5,8),true,(92169/500000)⟩, ⟨areaIndex (4,7,9),true,(64777/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 65,[349, 54, 44],⟨areaIndex (0,2,3),false,(405821/500000)⟩⟩, .regular ⟨.polynomial 64,[14, 41, 366],⟨areaIndex (0,2,4),true,(752863/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[15, 25, 45],⟨areaIndex (0,2,5),true,(143693/500000)⟩⟩, .regular ⟨.polynomial 23,[389, 386, 11],⟨areaIndex (0,3,4),true,(336787/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[20, 379, 8],⟨areaIndex (1,2,3),true,(205867/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 11, 370],⟨areaIndex (1,2,4),true,(15073/31250)⟩⟩,
   .regular ⟨.polynomial 58,[21, 48, 358],⟨areaIndex (1,5,7),true,(434539/1000000)⟩⟩, .regular ⟨.polynomial 59,[345, 369, 9],⟨areaIndex (2,4,8),false,(250169/500000)⟩⟩,
   .regular ⟨.polynomial 28,[373, 9, 46],⟨areaIndex (2,4,8),true,(68443/200000)⟩⟩, .regular ⟨.polynomial 29,[371, 10, 361],⟨areaIndex (2,5,7),true,(294551/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 21, 361],⟨areaIndex (4,8,9),true,(181609/500000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(205867/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(205867/500000)⟩, ⟨areaIndex (4,8,9),true,(181609/500000)⟩, ⟨areaIndex (2,5,7),true,(294551/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68443/200000)⟩, ⟨areaIndex (2,4,8),false,(250169/500000)⟩, ⟨areaIndex (1,5,7),true,(434539/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(15073/31250)⟩, ⟨areaIndex (1,2,3),true,(205867/500000)⟩, ⟨areaIndex (0,3,4),true,(336787/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(143693/500000)⟩, ⟨areaIndex (0,2,4),true,(752863/1000000)⟩, ⟨areaIndex (0,2,3),false,(405821/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 32,[41],⟨areaIndex (3,4,5),false,(58639/200000)⟩⟩, .regular ⟨.polynomial 33,[41],⟨areaIndex (2,3,4),false,(129743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[363, 379, 54, 27, 11, 352],⟨areaIndex (2,5,7),false,(194613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[361, 29, 25, 401, 51, 390, 8],⟨areaIndex (1,7,8),true,(73141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[360, 5, 25, 399, 360],⟨areaIndex (0,8,9),false,(423919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[359, 21, 392, 33, 44, 15, 13],⟨areaIndex (0,4,7),true,(92961/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[360, 22, 393, 34, 51, 25, 404],⟨areaIndex (0,7,8),true,(60077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[361, 23, 394, 35, 392, 10, 27],⟨areaIndex (4,7,8),true,(35769/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[359, 22, 35, 393, 395, 379, 25],⟨areaIndex (3,7,8),true,(5359/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[359, 33, 11, 386, 413, 48, 411],⟨areaIndex (0,1,7),true,(81237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[360, 34, 12, 387, 16, 10],⟨areaIndex (1,2,7),true,(12787/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[361, 35, 13, 388, 361],⟨areaIndex (4,5,7),false,(247013/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(247013/500000)⟩, ⟨areaIndex (1,2,7),true,(12787/62500)⟩, ⟨areaIndex (0,1,7),true,(81237/500000)⟩,
   ⟨areaIndex (3,7,8),true,(5359/50000)⟩, ⟨areaIndex (4,7,8),true,(35769/250000)⟩, ⟨areaIndex (0,7,8),true,(60077/500000)⟩,
   ⟨areaIndex (0,4,7),true,(92961/250000)⟩, ⟨areaIndex (0,8,9),false,(423919/1000000)⟩, ⟨areaIndex (1,7,8),true,(73141/500000)⟩,
   ⟨areaIndex (2,5,7),false,(194613/500000)⟩, ⟨areaIndex (2,3,4),false,(129743/500000)⟩, ⟨areaIndex (3,4,5),false,(58639/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[362, 26, 386, 15, 10, 11],⟨areaIndex (3,4,8),false,(62811/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[17, 5, 26, 390, 392, 383, 45],⟨areaIndex (3,7,9),true,(27691/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[11, 378, 27, 388, 14, 19],⟨areaIndex (1,5,8),true,(50551/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[12, 379, 28, 389, 56, 32],⟨areaIndex (3,5,8),true,(223219/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 380],⟨areaIndex (2,3,5),true,(70703/100000)⟩⟩, .regular ⟨.polynomial 0,[9, 381],⟨areaIndex (2,4,5),true,(371463/500000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 12, 395],⟨areaIndex (0,2,4),true,(755673/1000000)⟩⟩, .regular ⟨.polynomial 38,[380, 13, 396],⟨areaIndex (0,2,7),false,(416733/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[418, 42, 4],⟨areaIndex (0,3,5),true,(500557/1000000)⟩⟩, .regular ⟨.polynomial 62,[36, 33, 7],⟨areaIndex (0,3,9),true,(2023/4000)⟩⟩,
   .regular ⟨.polynomial 42,[44, 15, 386],⟨areaIndex (0,5,7),true,(99373/250000)⟩⟩, .regular ⟨.polynomial 43,[12, 41, 400],⟨areaIndex (1,2,4),true,(121651/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(121651/250000)⟩, ⟨areaIndex (0,5,7),true,(99373/250000)⟩, ⟨areaIndex (0,3,9),true,(2023/4000)⟩,
   ⟨areaIndex (0,3,5),true,(500557/1000000)⟩, ⟨areaIndex (0,2,7),false,(416733/1000000)⟩, ⟨areaIndex (0,2,4),true,(755673/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(371463/500000)⟩, ⟨areaIndex (2,3,5),true,(70703/100000)⟩, ⟨areaIndex (3,5,8),true,(223219/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(50551/250000)⟩, ⟨areaIndex (3,7,9),true,(27691/200000)⟩, ⟨areaIndex (3,4,8),false,(62811/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 44,[9, 20, 388],⟨areaIndex (1,5,7),true,(220743/500000)⟩⟩, .regular ⟨.polynomial 45,[16, 11, 388],⟨areaIndex (3,8,9),true,(67727/200000)⟩⟩,
   .regular ⟨.polynomial 46,[18, 49, 389],⟨areaIndex (4,8,9),true,(36563/100000)⟩⟩, .regular ⟨.polynomial 4,[431, 56, 8, 417, 380],⟨areaIndex (0,2,9),true,(102463/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 407, 0, 409, 39],⟨areaIndex (2,4,9),true,(3173/31250)⟩⟩, .regular ⟨.polynomial 47,[5, 31, 29, 406, 379],⟨areaIndex (1,2,7),true,(103009/500000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 400, 38, 1, 386],⟨areaIndex (2,3,4),true,(118701/1000000)⟩⟩, .regular ⟨.polynomial 51,[31, 395, 6, 405, 28],⟨areaIndex (1,5,8),true,(25483/125000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 396, 406, 49, 29],⟨areaIndex (3,5,8),true,(223273/1000000)⟩⟩, .regular ⟨.polynomial 52,[27, 35, 10, 410, 21],⟨areaIndex (0,2,7),true,(29653/100000)⟩⟩,
   .regular ⟨.polynomial 52,[28, 36, 11, 411, 14],⟨areaIndex (4,5,7),true,(351529/1000000)⟩⟩, .regular ⟨.polynomial 61,[29, 408, 47, 412, 15],⟨areaIndex (4,7,9),true,(16529/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(16529/125000)⟩, ⟨areaIndex (4,5,7),true,(351529/1000000)⟩, ⟨areaIndex (0,2,7),true,(29653/100000)⟩,
   ⟨areaIndex (3,5,8),true,(223273/1000000)⟩, ⟨areaIndex (1,5,8),true,(25483/125000)⟩, ⟨areaIndex (2,3,4),true,(118701/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(103009/500000)⟩, ⟨areaIndex (2,4,9),true,(3173/31250)⟩, ⟨areaIndex (0,2,9),true,(102463/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(36563/100000)⟩, ⟨areaIndex (3,8,9),true,(67727/200000)⟩, ⟨areaIndex (1,5,7),true,(220743/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 53,[434, 50, 431, 3, 23],⟨areaIndex (0,5,8),true,(9467/50000)⟩⟩, .regular ⟨.polynomial 13,[435, 10, 432, 11, 24],⟨areaIndex (0,8,9),true,(260689/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[436, 11, 433, 12, 33],⟨areaIndex (3,4,8),true,(77251/500000)⟩⟩, .regular ⟨.polynomial 16,[21, 32, 41, 434, 416, 2, 27],⟨areaIndex (0,2,8),true,(135891/500000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 30, 48, 10, 21, 427, 51],⟨areaIndex (1,4,7),true,(97917/500000)⟩⟩, .regular ⟨.polynomial 70,[20, 418, 18, 10, 56, 23, 402],⟨areaIndex (3,5,7),true,(14367/62500)⟩⟩,
   .regular ⟨.polynomial 63,[50, 415, 412, 8, 20, 419, 398],⟨areaIndex (2,3,7),true,(120359/1000000)⟩⟩, .regular ⟨.polynomial 20,[447, 414, 24, 430, 82, 0, 396],⟨areaIndex (0,3,7),true,(148407/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[25, 408, 421, 7, 38, 418, 24],⟨areaIndex (4,5,8),true,(2351/8000)⟩⟩, .regular ⟨.polynomial 22,[26, 408, 16, 38, 17, 37, 401],⟨areaIndex (2,7,8),true,(55183/500000)⟩⟩,
   .regular ⟨.polynomial 55,[54, 409, 441, 32, 444, 10, 33],⟨areaIndex (0,7,9),true,(224861/1000000)⟩⟩, .regular ⟨.polynomial 65,[408, 55, 45],⟨areaIndex (0,2,3),false,(201069/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,3),false,(201069/250000)⟩, ⟨areaIndex (0,7,9),true,(224861/1000000)⟩, ⟨areaIndex (2,7,8),true,(55183/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2351/8000)⟩, ⟨areaIndex (0,3,7),true,(148407/1000000)⟩, ⟨areaIndex (2,3,7),true,(120359/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(14367/62500)⟩, ⟨areaIndex (1,4,7),true,(97917/500000)⟩, ⟨areaIndex (0,2,8),true,(135891/500000)⟩,
   ⟨areaIndex (3,4,8),true,(77251/500000)⟩, ⟨areaIndex (0,8,9),true,(260689/1000000)⟩, ⟨areaIndex (0,5,8),true,(9467/50000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 64,[14, 42, 425],⟨areaIndex (0,2,4),true,(380687/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 26, 46],⟨areaIndex (0,2,5),true,(76199/250000)⟩⟩,
   .regular ⟨.polynomial 23,[448, 445, 11],⟨areaIndex (0,3,4),true,(170251/500000)⟩⟩, .regular ⟨.polynomial 57,[21, 438, 8],⟨areaIndex (1,2,3),true,(419377/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 11, 429],⟨areaIndex (1,2,4),true,(123713/250000)⟩⟩, .regular ⟨.polynomial 58,[21, 49, 417],⟨areaIndex (1,5,7),true,(221573/500000)⟩⟩,
   .regular ⟨.polynomial 28,[431, 8, 46],⟨areaIndex (2,4,8),true,(173221/500000)⟩⟩, .regular ⟨.polynomial 29,[429, 9, 419],⟨areaIndex (2,5,7),true,(148183/500000)⟩⟩,
   .regular ⟨.polynomial 60,[48, 20, 419],⟨areaIndex (4,8,9),true,(92077/250000)⟩⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(419377/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[41],⟨areaIndex (3,4,5),false,(29297/100000)⟩⟩, .regular ⟨.polynomial 33,[28],⟨areaIndex (2,4,5),false,(881299/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(881299/1000000)⟩, ⟨areaIndex (3,4,5),false,(29297/100000)⟩, ⟨areaIndex (1,2,5),true,(419377/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(92077/250000)⟩, ⟨areaIndex (2,5,7),true,(148183/500000)⟩, ⟨areaIndex (2,4,8),true,(173221/500000)⟩,
   ⟨areaIndex (1,5,7),true,(221573/500000)⟩, ⟨areaIndex (1,2,4),true,(123713/250000)⟩, ⟨areaIndex (1,2,3),true,(419377/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(170251/500000)⟩, ⟨areaIndex (0,2,5),true,(76199/250000)⟩, ⟨areaIndex (0,2,4),true,(380687/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 33,[42],⟨areaIndex (2,3,4),false,(128537/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[422, 438, 55, 27, 11, 1],⟨areaIndex (2,5,7),false,(6007/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[420, 29, 25, 460, 52, 449, 8],⟨areaIndex (1,7,8),true,(73811/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[419, 6, 25, 458, 419],⟨areaIndex (0,8,9),false,(418829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[418, 21, 451, 34, 103, 15, 13],⟨areaIndex (0,4,7),true,(187191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[419, 22, 452, 35, 110, 25, 463],⟨areaIndex (0,7,8),true,(120761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[420, 23, 453, 36, 451, 11, 27],⟨areaIndex (4,7,8),true,(145219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[418, 22, 35, 452, 454, 438, 25],⟨areaIndex (3,7,8),true,(107439/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 33, 12, 445, 472, 107, 470],⟨areaIndex (0,1,7),true,(6517/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 34, 13, 446, 16, 11],⟨areaIndex (1,2,7),true,(42133/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 35, 14, 447, 10],⟨areaIndex (4,5,7),false,(491933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 26, 445, 16, 475, 110, 473],⟨areaIndex (0,1,8),true,(57471/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(57471/500000)⟩, ⟨areaIndex (4,5,7),false,(491933/1000000)⟩, ⟨areaIndex (1,2,7),true,(42133/200000)⟩,
   ⟨areaIndex (0,1,7),true,(6517/40000)⟩, ⟨areaIndex (3,7,8),true,(107439/1000000)⟩, ⟨areaIndex (4,7,8),true,(145219/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(120761/1000000)⟩, ⟨areaIndex (0,4,7),true,(187191/500000)⟩, ⟨areaIndex (0,8,9),false,(418829/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(73811/500000)⟩, ⟨areaIndex (2,5,7),false,(6007/15625)⟩, ⟨areaIndex (2,3,4),false,(128537/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[12, 27, 446, 17, 12],⟨areaIndex (2,4,8),false,(61803/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 28, 447, 18, 12, 14],⟨areaIndex (3,4,8),false,(50017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 7, 28, 451, 453, 444, 48],⟨areaIndex (3,7,9),true,(139203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 439, 29, 449, 17, 21],⟨areaIndex (1,5,8),true,(26081/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 440, 30, 450, 59, 34],⟨areaIndex (3,5,8),true,(226641/1000000)⟩⟩, .regular ⟨.polynomial 36,[9, 441],⟨areaIndex (2,3,5),true,(707289/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 442],⟨areaIndex (2,4,5),true,(745069/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 474, 464],⟨areaIndex (0,1,4),true,(150471/500000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 15, 457],⟨areaIndex (0,2,4),true,(95489/125000)⟩⟩, .regular ⟨.polynomial 38,[442, 16, 458],⟨areaIndex (0,2,7),false,(82839/200000)⟩⟩,
   .regular ⟨.polynomial 40,[480, 45, 5],⟨areaIndex (0,3,5),true,(508981/1000000)⟩⟩, .regular ⟨.polynomial 62,[39, 36, 8],⟨areaIndex (0,3,9),true,(512471/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(512471/1000000)⟩, ⟨areaIndex (0,3,5),true,(508981/1000000)⟩, ⟨areaIndex (0,2,7),false,(82839/200000)⟩,
   ⟨areaIndex (0,2,4),true,(95489/125000)⟩, ⟨areaIndex (0,1,4),true,(150471/500000)⟩, ⟨areaIndex (2,4,5),true,(745069/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(707289/1000000)⟩, ⟨areaIndex (3,5,8),true,(226641/1000000)⟩, ⟨areaIndex (1,5,8),true,(26081/125000)⟩,
   ⟨areaIndex (3,7,9),true,(139203/1000000)⟩, ⟨areaIndex (3,4,8),false,(50017/200000)⟩, ⟨areaIndex (2,4,8),false,(61803/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 42,[47, 18, 448],⟨areaIndex (0,5,7),true,(403101/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 44, 462],⟨areaIndex (1,2,4),true,(499499/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 23, 450],⟨areaIndex (1,5,7),true,(44927/100000)⟩⟩, .regular ⟨.polynomial 45,[19, 12, 450],⟨areaIndex (3,8,9),true,(169821/500000)⟩⟩,
   .regular ⟨.polynomial 46,[21, 52, 451],⟨areaIndex (4,8,9),true,(370451/1000000)⟩⟩, .regular ⟨.polynomial 4,[493, 60, 8, 479, 442],⟨areaIndex (0,2,9),true,(20747/200000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 469, 0, 59, 42],⟨areaIndex (2,4,9),true,(51821/500000)⟩⟩, .regular ⟨.polynomial 47,[5, 35, 33, 468, 31],⟨areaIndex (1,2,7),true,(53057/250000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 462, 41, 1, 448],⟨areaIndex (2,3,4),true,(24163/200000)⟩⟩, .regular ⟨.polynomial 51,[35, 457, 6, 467, 31],⟨areaIndex (1,5,8),true,(21013/100000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 458, 468, 52, 32],⟨areaIndex (3,5,8),true,(14169/62500)⟩⟩, .regular ⟨.polynomial 52,[30, 39, 10, 472, 24],⟨areaIndex (0,2,7),true,(301753/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(301753/1000000)⟩, ⟨areaIndex (3,5,8),true,(14169/62500)⟩, ⟨areaIndex (1,5,8),true,(21013/100000)⟩,
   ⟨areaIndex (2,3,4),true,(24163/200000)⟩, ⟨areaIndex (1,2,7),true,(53057/250000)⟩, ⟨areaIndex (2,4,9),true,(51821/500000)⟩,
   ⟨areaIndex (0,2,9),true,(20747/200000)⟩, ⟨areaIndex (4,8,9),true,(370451/1000000)⟩, ⟨areaIndex (3,8,9),true,(169821/500000)⟩,
   ⟨areaIndex (1,5,7),true,(44927/100000)⟩, ⟨areaIndex (1,2,4),true,(499499/1000000)⟩, ⟨areaIndex (0,5,7),true,(403101/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 52,[31, 40, 11, 473, 14],⟨areaIndex (4,5,7),true,(358387/1000000)⟩⟩, .regular ⟨.polynomial 61,[32, 470, 50, 474, 15],⟨areaIndex (4,7,9),true,(134549/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[496, 53, 493, 3, 24],⟨areaIndex (0,5,8),true,(193589/1000000)⟩⟩, .regular ⟨.polynomial 13,[497, 10, 494, 11, 25],⟨areaIndex (0,8,9),true,(4126/15625)⟩⟩,
   .regular ⟨.polynomial 13,[498, 11, 495, 12, 36],⟨areaIndex (3,4,8),true,(78837/500000)⟩⟩, .regular ⟨.polynomial 16,[22, 35, 45, 496, 478, 2, 30],⟨areaIndex (0,2,8),true,(275527/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 33, 51, 10, 21, 489, 54],⟨areaIndex (1,4,7),true,(6333/31250)⟩⟩, .regular ⟨.polynomial 70,[20, 480, 18, 10, 59, 24, 464],⟨areaIndex (3,5,7),true,(234363/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[53, 477, 474, 8, 20, 481, 460],⟨areaIndex (2,3,7),true,(61007/500000)⟩⟩, .regular ⟨.polynomial 20,[509, 476, 24, 492, 25, 0, 458],⟨areaIndex (0,3,7),true,(75019/500000)⟩⟩,
   .regular ⟨.polynomial 21,[25, 470, 483, 7, 41, 480, 24],⟨areaIndex (4,5,8),true,(5981/20000)⟩⟩, .regular ⟨.polynomial 22,[26, 470, 16, 41, 17, 40, 463],⟨areaIndex (2,7,8),true,(22411/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(22411/200000)⟩, ⟨areaIndex (4,5,8),true,(5981/20000)⟩, ⟨areaIndex (0,3,7),true,(75019/500000)⟩,
   ⟨areaIndex (2,3,7),true,(61007/500000)⟩, ⟨areaIndex (3,5,7),true,(234363/1000000)⟩, ⟨areaIndex (1,4,7),true,(6333/31250)⟩,
   ⟨areaIndex (0,2,8),true,(275527/1000000)⟩, ⟨areaIndex (3,4,8),true,(78837/500000)⟩, ⟨areaIndex (0,8,9),true,(4126/15625)⟩,
   ⟨areaIndex (0,5,8),true,(193589/1000000)⟩, ⟨areaIndex (4,7,9),true,(134549/1000000)⟩, ⟨areaIndex (4,5,7),true,(358387/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 55,[57, 471, 503, 33, 506, 10, 34],⟨areaIndex (0,7,9),true,(28553/125000)⟩⟩, .regular ⟨.polynomial 65,[470, 58, 48],⟨areaIndex (0,2,3),false,(798149/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 45, 487],⟨areaIndex (0,2,4),true,(153827/200000)⟩⟩, .regular ⟨.polynomial 66,[15, 26, 49],⟨areaIndex (0,2,5),true,(160203/500000)⟩⟩,
   .regular ⟨.polynomial 23,[510, 507, 11],⟨areaIndex (0,3,4),true,(171837/500000)⟩⟩, .regular ⟨.polynomial 57,[21, 500, 8],⟨areaIndex (1,2,3),true,(213621/500000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 11, 491],⟨areaIndex (1,2,4),true,(126971/250000)⟩⟩, .regular ⟨.polynomial 58,[21, 52, 479],⟨areaIndex (1,5,7),true,(7043/15625)⟩⟩,
   .regular ⟨.polynomial 27,[493, 60, 19],⟨areaIndex (2,4,5),true,(747753/1000000)⟩⟩, .regular ⟨.polynomial 28,[494, 9, 50],⟨areaIndex (2,4,8),true,(175137/500000)⟩⟩,
   .regular ⟨.polynomial 29,[492, 10, 482],⟨areaIndex (2,5,7),true,(59611/200000)⟩⟩, .regular ⟨.polynomial 60,[52, 21, 482],⟨areaIndex (4,8,9),true,(11649/31250)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(11649/31250)⟩, ⟨areaIndex (2,5,7),true,(59611/200000)⟩, ⟨areaIndex (2,4,8),true,(175137/500000)⟩,
   ⟨areaIndex (2,4,5),true,(747753/1000000)⟩, ⟨areaIndex (1,5,7),true,(7043/15625)⟩, ⟨areaIndex (1,2,4),true,(126971/250000)⟩,
   ⟨areaIndex (1,2,3),true,(213621/500000)⟩, ⟨areaIndex (0,3,4),true,(171837/500000)⟩, ⟨areaIndex (0,2,5),true,(160203/500000)⟩,
   ⟨areaIndex (0,2,4),true,(153827/200000)⟩, ⟨areaIndex (0,2,3),false,(798149/1000000)⟩, ⟨areaIndex (0,7,9),true,(28553/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(213621/500000)⟩⟩, .regular ⟨.polynomial 32,[43],⟨areaIndex (3,4,5),false,(292711/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[29],⟨areaIndex (2,4,5),false,(175837/200000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(252247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[485, 501, 59, 28, 12, 1],⟨areaIndex (2,5,7),false,(379271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[483, 30, 26, 523, 56, 512, 9],⟨areaIndex (1,7,8),true,(148813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[482, 6, 26, 521, 482],⟨areaIndex (0,8,9),false,(414369/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[481, 22, 514, 35, 47, 16, 14],⟨areaIndex (0,4,7),true,(1507/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[482, 23, 515, 36, 56, 26, 526],⟨areaIndex (0,7,8),true,(121317/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[483, 24, 516, 37, 514, 11, 28],⟨areaIndex (4,7,8),true,(147253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[481, 23, 36, 515, 517, 501, 26],⟨areaIndex (3,7,8),true,(13489/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[8, 34, 12, 508, 535, 51, 533],⟨areaIndex (0,1,7),true,(32699/200000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32699/200000)⟩, ⟨areaIndex (3,7,8),true,(13489/125000)⟩, ⟨areaIndex (4,7,8),true,(147253/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(121317/1000000)⟩, ⟨areaIndex (0,4,7),true,(1507/4000)⟩, ⟨areaIndex (0,8,9),false,(414369/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(148813/1000000)⟩, ⟨areaIndex (2,5,7),false,(379271/1000000)⟩, ⟨areaIndex (2,3,4),false,(252247/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(175837/200000)⟩, ⟨areaIndex (3,4,5),false,(292711/1000000)⟩, ⟨areaIndex (1,2,5),true,(213621/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[9, 35, 13, 509, 17, 11],⟨areaIndex (1,2,7),true,(54343/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 36, 14, 510, 10],⟨areaIndex (4,5,7),false,(48813/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 27, 508, 16, 538, 54, 536],⟨areaIndex (0,1,8),true,(28749/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[12, 28, 509, 17, 12],⟨areaIndex (2,4,8),false,(97427/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 29, 510, 18, 12, 14],⟨areaIndex (3,4,8),false,(49597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 7, 29, 514, 516, 507, 49],⟨areaIndex (3,7,9),true,(70043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[13, 502, 30, 512, 17, 22],⟨areaIndex (1,5,8),true,(21529/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 503, 31, 513, 61, 35],⟨areaIndex (3,5,8),true,(230899/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[15, 504, 32, 514, 517, 6],⟨areaIndex (4,7,8),false,(11297/50000)⟩⟩, .regular ⟨.polynomial 36,[10, 505],⟨areaIndex (2,3,5),true,(353881/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 537, 527],⟨areaIndex (0,1,4),true,(75249/250000)⟩⟩, .regular ⟨.polynomial 38,[47, 15, 520],⟨areaIndex (0,2,4),true,(771503/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(771503/1000000)⟩, ⟨areaIndex (0,1,4),true,(75249/250000)⟩, ⟨areaIndex (2,3,5),true,(353881/500000)⟩,
   ⟨areaIndex (4,7,8),false,(11297/50000)⟩, ⟨areaIndex (3,5,8),true,(230899/1000000)⟩, ⟨areaIndex (1,5,8),true,(21529/100000)⟩,
   ⟨areaIndex (3,7,9),true,(70043/500000)⟩, ⟨areaIndex (3,4,8),false,(49597/200000)⟩, ⟨areaIndex (2,4,8),false,(97427/200000)⟩,
   ⟨areaIndex (0,1,8),true,(28749/250000)⟩, ⟨areaIndex (4,5,7),false,(48813/100000)⟩, ⟨areaIndex (1,2,7),true,(54343/250000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 38,[505, 16, 521],⟨areaIndex (0,2,7),false,(411827/1000000)⟩⟩, .regular ⟨.polynomial 40,[543, 46, 5],⟨areaIndex (0,3,5),true,(32343/62500)⟩⟩,
   .regular ⟨.polynomial 62,[40, 37, 8],⟨areaIndex (0,3,9),true,(129637/250000)⟩⟩, .regular ⟨.polynomial 42,[48, 18, 511],⟨areaIndex (0,5,7),true,(203953/500000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 45, 525],⟨areaIndex (1,2,4),true,(128257/250000)⟩⟩, .regular ⟨.polynomial 44,[10, 23, 513],⟨areaIndex (1,5,7),true,(457103/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[527, 31, 53],⟨areaIndex (2,4,5),true,(374721/500000)⟩⟩, .regular ⟨.polynomial 45,[20, 13, 514],⟨areaIndex (3,8,9),true,(170499/500000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 54, 515],⟨areaIndex (4,8,9),true,(187401/500000)⟩⟩, .regular ⟨.polynomial 4,[557, 62, 9, 543, 506],⟨areaIndex (0,2,9),true,(52449/500000)⟩⟩,
   .regular ⟨.polynomial 67,[10, 533, 0, 61, 44],⟨areaIndex (2,4,9),true,(105773/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 36, 34, 532, 32],⟨areaIndex (1,2,7),true,(54779/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(54779/250000)⟩, ⟨areaIndex (2,4,9),true,(105773/1000000)⟩, ⟨areaIndex (0,2,9),true,(52449/500000)⟩,
   ⟨areaIndex (4,8,9),true,(187401/500000)⟩, ⟨areaIndex (3,8,9),true,(170499/500000)⟩, ⟨areaIndex (2,4,5),true,(374721/500000)⟩,
   ⟨areaIndex (1,5,7),true,(457103/1000000)⟩, ⟨areaIndex (1,2,4),true,(128257/250000)⟩, ⟨areaIndex (0,5,7),true,(203953/500000)⟩,
   ⟨areaIndex (0,3,9),true,(129637/250000)⟩, ⟨areaIndex (0,3,5),true,(32343/62500)⟩, ⟨areaIndex (0,2,7),false,(411827/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 69,[12, 526, 43, 1, 512],⟨areaIndex (2,3,4),true,(122823/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 521, 7, 531, 32],⟨areaIndex (1,5,8),true,(216847/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[16, 522, 532, 54, 33],⟨areaIndex (3,5,8),true,(46203/200000)⟩⟩, .regular ⟨.polynomial 52,[31, 40, 11, 536, 25],⟨areaIndex (0,2,7),true,(307761/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 41, 12, 537, 15],⟨areaIndex (4,5,7),true,(182391/500000)⟩⟩, .regular ⟨.polynomial 61,[33, 534, 52, 538, 16],⟨areaIndex (4,7,9),true,(68331/500000)⟩⟩,
   .regular ⟨.polynomial 13,[560, 9, 557, 10, 25],⟨areaIndex (0,8,9),true,(268441/1000000)⟩⟩, .regular ⟨.polynomial 13,[561, 10, 558, 11, 36],⟨areaIndex (3,4,8),true,(40163/250000)⟩⟩,
   .regular ⟨.polynomial 71,[559, 528, 35, 57, 23],⟨areaIndex (0,5,8),true,(198853/1000000)⟩⟩, .regular ⟨.polynomial 16,[14, 36, 46, 560, 542, 0, 31],⟨areaIndex (0,2,8),true,(140467/500000)⟩⟩,
   .regular ⟨.polynomial 68,[9, 34, 53, 10, 22, 553, 56],⟨areaIndex (1,4,7),true,(209403/1000000)⟩⟩, .regular ⟨.polynomial 70,[21, 544, 19, 10, 61, 16, 528],⟨areaIndex (3,5,7),true,(238971/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(238971/1000000)⟩, ⟨areaIndex (1,4,7),true,(209403/1000000)⟩, ⟨areaIndex (0,2,8),true,(140467/500000)⟩,
   ⟨areaIndex (0,5,8),true,(198853/1000000)⟩, ⟨areaIndex (3,4,8),true,(40163/250000)⟩, ⟨areaIndex (0,8,9),true,(268441/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(68331/500000)⟩, ⟨areaIndex (4,5,7),true,(182391/500000)⟩, ⟨areaIndex (0,2,7),true,(307761/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(46203/200000)⟩, ⟨areaIndex (1,5,8),true,(216847/1000000)⟩, ⟨areaIndex (2,3,4),true,(122823/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[55, 541, 538, 8, 21, 545, 524],⟨areaIndex (2,3,7),true,(61813/500000)⟩⟩, .regular ⟨.polynomial 20,[573, 540, 25, 556, 26, 0, 522],⟨areaIndex (0,3,7),true,(151581/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[26, 534, 547, 5, 42, 544, 25],⟨areaIndex (4,5,8),true,(304207/1000000)⟩⟩, .regular ⟨.polynomial 22,[27, 534, 16, 42, 17, 41, 527],⟨areaIndex (2,7,8),true,(2273/20000)⟩⟩,
   .regular ⟨.polynomial 55,[59, 535, 567, 34, 570, 10, 35],⟨areaIndex (0,7,9),true,(7271/31250)⟩⟩, .regular ⟨.polynomial 65,[534, 60, 49],⟨areaIndex (0,2,3),false,(15803/20000)⟩⟩,
   .regular ⟨.polynomial 64,[14, 46, 551],⟨areaIndex (0,2,4),true,(777511/1000000)⟩⟩, .regular ⟨.polynomial 66,[15, 27, 50],⟨areaIndex (0,2,5),true,(84099/250000)⟩⟩,
   .regular ⟨.polynomial 23,[574, 571, 12],⟨areaIndex (0,3,4),true,(86663/250000)⟩⟩, .regular ⟨.polynomial 57,[21, 564, 8],⟨areaIndex (1,2,3),true,(217871/500000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 11, 555],⟨areaIndex (1,2,4),true,(521519/1000000)⟩⟩, .regular ⟨.polynomial 72,[564, 21, 8],⟨areaIndex (1,4,5),true,(307027/500000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(307027/500000)⟩, ⟨areaIndex (1,2,4),true,(521519/1000000)⟩, ⟨areaIndex (1,2,3),true,(217871/500000)⟩,
   ⟨areaIndex (0,3,4),true,(86663/250000)⟩, ⟨areaIndex (0,2,5),true,(84099/250000)⟩, ⟨areaIndex (0,2,4),true,(777511/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(15803/20000)⟩, ⟨areaIndex (0,7,9),true,(7271/31250)⟩, ⟨areaIndex (2,7,8),true,(2273/20000)⟩,
   ⟨areaIndex (4,5,8),true,(304207/1000000)⟩, ⟨areaIndex (0,3,7),true,(151581/1000000)⟩, ⟨areaIndex (2,3,7),true,(61813/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 58,[22, 54, 544],⟨areaIndex (1,5,7),true,(22933/50000)⟩⟩, .regular ⟨.polynomial 27,[558, 62, 20],⟨areaIndex (2,4,5),true,(755837/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[559, 10, 52],⟨areaIndex (2,4,8),true,(353903/1000000)⟩⟩, .regular ⟨.polynomial 29,[557, 11, 547],⟨areaIndex (2,5,7),true,(5993/20000)⟩⟩,
   .regular ⟨.polynomial 60,[54, 22, 547],⟨areaIndex (4,8,9),true,(75383/200000)⟩⟩, .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(217871/500000)⟩⟩,
   .regular ⟨.polynomial 32,[44],⟨areaIndex (3,4,5),false,(146119/500000)⟩⟩, .regular ⟨.polynomial 33,[30],⟨areaIndex (2,4,5),false,(877177/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (2,3,4),false,(244163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[550, 566, 61, 29, 13, 1],⟨areaIndex (2,5,7),false,(74857/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[548, 31, 25, 588, 58, 577, 9],⟨areaIndex (1,7,8),true,(7507/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[547, 29, 18, 63, 14, 561],⟨areaIndex (3,4,7),true,(18727/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(18727/200000)⟩, ⟨areaIndex (1,7,8),true,(7507/50000)⟩, ⟨areaIndex (2,5,7),false,(74857/200000)⟩,
   ⟨areaIndex (2,3,4),false,(244163/1000000)⟩, ⟨areaIndex (2,4,5),false,(877177/1000000)⟩, ⟨areaIndex (3,4,5),false,(146119/500000)⟩,
   ⟨areaIndex (1,2,5),true,(217871/500000)⟩, ⟨areaIndex (4,8,9),true,(75383/200000)⟩, ⟨areaIndex (2,5,7),true,(5993/20000)⟩,
   ⟨areaIndex (2,4,8),true,(353903/1000000)⟩, ⟨areaIndex (2,4,5),true,(755837/1000000)⟩, ⟨areaIndex (1,5,7),true,(22933/50000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[548, 7, 29, 587, 548],⟨areaIndex (0,8,9),false,(205111/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[547, 24, 580, 37, 50, 18, 16],⟨areaIndex (0,4,7),true,(189633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[548, 25, 581, 38, 59, 28, 592],⟨areaIndex (0,7,8),true,(61051/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[549, 26, 582, 39, 580, 12, 31],⟨areaIndex (4,7,8),true,(74661/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[547, 25, 38, 581, 583, 4, 28],⟨areaIndex (3,7,8),true,(21711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[9, 36, 13, 574, 601, 54, 599],⟨areaIndex (0,1,7),true,(41013/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[10, 37, 14, 575, 19, 12],⟨areaIndex (1,2,7),true,(7011/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[11, 38, 15, 576, 552, 19],⟨areaIndex (1,4,7),false,(22717/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 39, 16, 577, 11, 13],⟨areaIndex (3,4,7),false,(34483/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[13, 40, 17, 578, 13],⟨areaIndex (4,5,7),false,(484527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[14, 31, 576, 19, 606, 59, 604],⟨areaIndex (0,1,8),true,(28763/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[15, 32, 577, 20, 15],⟨areaIndex (2,4,8),false,(47997/100000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(47997/100000)⟩, ⟨areaIndex (0,1,8),true,(28763/250000)⟩, ⟨areaIndex (4,5,7),false,(484527/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(34483/200000)⟩, ⟨areaIndex (1,4,7),false,(22717/62500)⟩, ⟨areaIndex (1,2,7),true,(7011/31250)⟩,
   ⟨areaIndex (0,1,7),true,(41013/250000)⟩, ⟨areaIndex (3,7,8),true,(21711/200000)⟩, ⟨areaIndex (4,7,8),true,(74661/500000)⟩,
   ⟨areaIndex (0,7,8),true,(61051/500000)⟩, ⟨areaIndex (0,4,7),true,(189633/500000)⟩, ⟨areaIndex (0,8,9),false,(205111/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[16, 33, 578, 21, 15, 17],⟨areaIndex (3,4,8),false,(122291/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,9, true⟩,[1, 9, 33, 582, 584, 575, 53],⟨areaIndex (3,7,9),true,(35263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[16, 570, 34, 580, 20, 25],⟨areaIndex (1,5,8),true,(44447/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,4,7, false⟩,[17, 571, 35, 581, 584, 5],⟨areaIndex (4,7,8),false,(44127/200000)⟩⟩,
   .regular ⟨.polynomial 36,[11, 572],⟨areaIndex (2,3,5),true,(141681/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 604, 594],⟨areaIndex (0,1,4),true,(75263/250000)⟩⟩,
   .regular ⟨.polynomial 38,[50, 16, 587],⟨areaIndex (0,2,4),true,(780027/1000000)⟩⟩, .regular ⟨.polynomial 38,[572, 17, 588],⟨areaIndex (0,2,7),false,(409311/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 39, 6],⟨areaIndex (0,3,9),true,(105061/200000)⟩⟩, .regular ⟨.polynomial 42,[48, 18, 577],⟨areaIndex (0,5,7),true,(82791/200000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 47, 591],⟨areaIndex (1,2,4),true,(105351/200000)⟩⟩, .regular ⟨.polynomial 44,[8, 24, 579],⟨areaIndex (1,5,7),true,(3723/8000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(3723/8000)⟩, ⟨areaIndex (1,2,4),true,(105351/200000)⟩, ⟨areaIndex (0,5,7),true,(82791/200000)⟩,
   ⟨areaIndex (0,3,9),true,(105061/200000)⟩, ⟨areaIndex (0,2,7),false,(409311/1000000)⟩, ⟨areaIndex (0,2,4),true,(780027/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(75263/250000)⟩, ⟨areaIndex (2,3,5),true,(141681/200000)⟩, ⟨areaIndex (4,7,8),false,(44127/200000)⟩,
   ⟨areaIndex (1,5,8),true,(44447/200000)⟩, ⟨areaIndex (3,7,9),true,(35263/250000)⟩, ⟨areaIndex (3,4,8),false,(122291/500000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 2,[593, 32, 55],⟨areaIndex (2,4,5),true,(94679/125000)⟩⟩, .regular ⟨.polynomial 45,[20, 11, 580],⟨areaIndex (3,8,9),true,(342607/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[22, 56, 581],⟨areaIndex (4,8,9),true,(47373/125000)⟩⟩, .regular ⟨.polynomial 4,[623, 64, 8, 609, 572],⟨areaIndex (0,2,9),true,(4247/40000)⟩⟩,
   .regular ⟨.polynomial 67,[9, 599, 0, 63, 46],⟨areaIndex (2,4,9),true,(13539/125000)⟩⟩, .regular ⟨.polynomial 47,[6, 37, 35, 598, 33],⟨areaIndex (1,2,7),true,(226141/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[11, 592, 45, 1, 578],⟨areaIndex (2,3,4),true,(125081/1000000)⟩⟩, .regular ⟨.polynomial 73,[46, 61, 29, 593, 579],⟨areaIndex (3,4,7),true,(93901/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[38, 588, 8, 598, 34],⟨areaIndex (1,5,8),true,(223903/1000000)⟩⟩, .regular ⟨.polynomial 10,[16, 589, 599, 57, 35],⟨areaIndex (3,5,8),true,(117699/500000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 42, 12, 603, 24],⟨areaIndex (0,2,7),true,(314007/1000000)⟩⟩, .regular ⟨.polynomial 52,[33, 43, 13, 604, 15],⟨areaIndex (4,5,7),true,(371709/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(371709/1000000)⟩, ⟨areaIndex (0,2,7),true,(314007/1000000)⟩, ⟨areaIndex (3,5,8),true,(117699/500000)⟩,
   ⟨areaIndex (1,5,8),true,(223903/1000000)⟩, ⟨areaIndex (3,4,7),true,(93901/1000000)⟩, ⟨areaIndex (2,3,4),true,(125081/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(226141/1000000)⟩, ⟨areaIndex (2,4,9),true,(13539/125000)⟩, ⟨areaIndex (0,2,9),true,(4247/40000)⟩,
   ⟨areaIndex (4,8,9),true,(47373/125000)⟩, ⟨areaIndex (3,8,9),true,(342607/1000000)⟩, ⟨areaIndex (2,4,5),true,(94679/125000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 61,[34, 601, 55, 605, 16],⟨areaIndex (4,7,9),true,(139039/1000000)⟩⟩, .regular ⟨.polynomial 13,[627, 10, 624, 11, 24],⟨areaIndex (0,8,9),true,(137189/500000)⟩⟩,
   .regular ⟨.polynomial 13,[628, 11, 625, 12, 37],⟨areaIndex (3,4,8),true,(163589/1000000)⟩⟩, .regular ⟨.polynomial 71,[626, 595, 36, 60, 23],⟨areaIndex (0,5,8),true,(3243/15625)⟩⟩,
   .regular ⟨.polynomial 16,[15, 37, 48, 627, 609, 0, 30],⟨areaIndex (0,2,8),true,(144113/500000)⟩⟩, .regular ⟨.polynomial 68,[10, 35, 56, 11, 22, 620, 59],⟨areaIndex (1,4,7),true,(216989/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[57, 607, 604, 7, 21, 611, 590],⟨areaIndex (2,3,7),true,(25063/200000)⟩⟩, .regular ⟨.polynomial 20,[639, 11, 24, 622, 25, 0, 588],⟨areaIndex (0,3,7),true,(1227/8000)⟩⟩,
   .regular ⟨.polynomial 21,[25, 600, 613, 4, 42, 610, 24],⟨areaIndex (4,5,8),true,(155281/500000)⟩⟩, .regular ⟨.polynomial 22,[26, 600, 16, 42, 17, 41, 593],⟨areaIndex (2,7,8),true,(115461/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[61, 601, 633, 32, 636, 9, 33],⟨areaIndex (0,7,9),true,(238313/1000000)⟩⟩, .regular ⟨.polynomial 64,[12, 45, 616],⟨areaIndex (0,2,4),true,(786273/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(786273/1000000)⟩, ⟨areaIndex (0,7,9),true,(238313/1000000)⟩, ⟨areaIndex (2,7,8),true,(115461/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(155281/500000)⟩, ⟨areaIndex (0,3,7),true,(1227/8000)⟩, ⟨areaIndex (2,3,7),true,(25063/200000)⟩,
   ⟨areaIndex (1,4,7),true,(216989/1000000)⟩, ⟨areaIndex (0,2,8),true,(144113/500000)⟩, ⟨areaIndex (0,5,8),true,(3243/15625)⟩,
   ⟨areaIndex (3,4,8),true,(163589/1000000)⟩, ⟨areaIndex (0,8,9),true,(137189/500000)⟩, ⟨areaIndex (4,7,9),true,(139039/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 66,[13, 26, 50],⟨areaIndex (0,2,5),true,(353677/1000000)⟩⟩, .regular ⟨.polynomial 23,[639, 636, 10],⟨areaIndex (0,3,4),true,(349589/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[640, 10, 16],⟨areaIndex (0,3,5),true,(10719/20000)⟩⟩, .regular ⟨.polynomial 24,[7, 4, 37],⟨areaIndex (0,3,9),true,(26637/50000)⟩⟩,
   .regular ⟨.polynomial 75,[50, 5, 15],⟨areaIndex (0,4,9),true,(378309/500000)⟩⟩, .regular ⟨.polynomial 76,[13, 50, 609],⟨areaIndex (0,5,7),true,(211327/500000)⟩⟩,
   .regular ⟨.polynomial 57,[24, 633, 11],⟨areaIndex (1,2,3),true,(55557/125000)⟩⟩, .regular ⟨.polynomial 25,[25, 13, 624],⟨areaIndex (1,2,4),true,(53613/100000)⟩⟩,
   .regular ⟨.polynomial 77,[635, 48, 47],⟨areaIndex (1,3,4),false,(442887/1000000)⟩⟩, .regular ⟨.polynomial 72,[634, 24, 12],⟨areaIndex (1,4,5),true,(125493/200000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 59, 614],⟨areaIndex (1,5,7),true,(467043/1000000)⟩⟩, .regular ⟨.polynomial 27,[628, 67, 23],⟨areaIndex (2,4,5),true,(764359/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(764359/1000000)⟩, ⟨areaIndex (1,5,7),true,(467043/1000000)⟩, ⟨areaIndex (1,4,5),true,(125493/200000)⟩,
   ⟨areaIndex (1,3,4),false,(442887/1000000)⟩, ⟨areaIndex (1,2,4),true,(53613/100000)⟩, ⟨areaIndex (1,2,3),true,(55557/125000)⟩,
   ⟨areaIndex (0,5,7),true,(211327/500000)⟩, ⟨areaIndex (0,4,9),true,(378309/500000)⟩, ⟨areaIndex (0,3,9),true,(26637/50000)⟩,
   ⟨areaIndex (0,3,5),true,(10719/20000)⟩, ⟨areaIndex (0,3,4),true,(349589/1000000)⟩, ⟨areaIndex (0,2,5),true,(353677/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 28,[629, 14, 56],⟨areaIndex (2,4,8),true,(357783/1000000)⟩⟩, .regular ⟨.polynomial 29,[627, 15, 617],⟨areaIndex (2,5,7),true,(301461/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(55557/125000)⟩⟩, .regular ⟨.polynomial 33,[32],⟨areaIndex (2,4,5),false,(874919/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4],⟨areaIndex (2,3,4),false,(235641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,5, false⟩,[618, 634, 63, 30, 16, 1],⟨areaIndex (2,5,7),false,(36891/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[612, 23, 645, 36, 48, 18, 16],⟨areaIndex (0,4,7),true,(38189/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[613, 24, 646, 37, 56, 26, 657],⟨areaIndex (0,7,8),true,(123143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,1,5, true⟩,[2, 624, 22, 634, 5, 9],⟨areaIndex (1,5,8),true,(229783/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(229783/1000000)⟩, ⟨areaIndex (0,7,8),true,(123143/1000000)⟩, ⟨areaIndex (0,4,7),true,(38189/100000)⟩,
   ⟨areaIndex (2,5,7),false,(36891/100000)⟩, ⟨areaIndex (2,3,4),false,(235641/1000000)⟩, ⟨areaIndex (2,4,5),false,(874919/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(55557/125000)⟩, ⟨areaIndex (2,5,7),true,(301461/1000000)⟩, ⟨areaIndex (2,4,8),true,(357783/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(786273/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(314007/1000000)⟩, ⟨areaIndex (0,3,4),true,(349589/1000000)⟩, ⟨areaIndex (0,3,5),true,(10719/20000)⟩,
   ⟨areaIndex (0,3,9),true,(26637/50000)⟩, ⟨areaIndex (0,4,7),true,(38189/100000)⟩, ⟨areaIndex (0,4,9),true,(378309/500000)⟩,
   ⟨areaIndex (0,5,7),true,(211327/500000)⟩, ⟨areaIndex (0,5,8),true,(3243/15625)⟩, ⟨areaIndex (0,7,8),true,(123143/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(238313/1000000)⟩, ⟨areaIndex (0,8,9),true,(137189/500000)⟩, ⟨areaIndex (1,2,3),true,(55557/125000)⟩,
   ⟨areaIndex (1,2,4),true,(53613/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),false,(442887/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(125493/200000)⟩, ⟨areaIndex (1,5,8),true,(229783/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(235641/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(764359/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(357783/1000000)⟩, ⟨areaIndex (2,5,7),true,(301461/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(371709/1000000)⟩, ⟨areaIndex (4,5,8),true,(155281/500000)⟩]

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
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hsub : exported.all (state50.contains) = true := by decide +kernel
  intro e he
  exact hb51 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpmmppStage0
