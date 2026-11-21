module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(313791/500000)), ((21139/200000),(292259/1000000)), ((110019/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(292259/1000000)), ((303021/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((325701/1000000),(761339/1000000)), ((151047/1000000),(24807/40000)), ((431539/1000000),(32503/40000)), ((463523/1000000),(429951/500000)), ((308297/500000),(1)), ((119863/1000000),(740911/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(807670561091/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(110184224397/250000000000)⟩, ⟨areaIndex (2,3,4),false,(863207567/1000000000)⟩,
   ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,9),false,(287429754251/500000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,2,8),false,(93724879841/125000000000)⟩, ⟨areaIndex (0,2,4),false,(405469788283/500000000000)⟩, ⟨areaIndex (0,2,3),false,(436955241093/500000000000)⟩,
   ⟨areaIndex (0,1,4),false,(292259/1000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(707741/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,4),true,(147817/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(115112251629/500000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807670561091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (110184224397/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (863207567/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (287429754251/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (93724879841/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (405469788283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436955241093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (292259/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (707741/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (147817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (115112251629/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,4,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨7,0,3,4,9⟩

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

def relation19 : Relation := .six 0 7 2 4 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 3 2 4 8 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 2 3 4 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 7 2 3 4 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 7 2 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 7 1 3 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 1 2 3 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 0 1 4 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 2 3 4 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,7,8)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (2,4,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (3,4,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (4,7,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,1,3) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 0 1 2 3 4 9

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 1 8 0 2 7 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 3 5 1 2 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,2,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,2,8,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (1,7,8,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 7 1 3 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 7 1 4 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .affine (1,2,4,9)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,3,7)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,3,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 27],⟨areaIndex (7,8,9),false,(207821/1000000)⟩⟩, .regular ⟨.polynomial 1,[8, 48, 16],⟨areaIndex (0,4,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 42, 25],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[5, 32, 26],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩,
   .regular ⟨.polynomial 4,[4, 30, 18],⟨areaIndex (2,4,8),false,(621671/1000000)⟩⟩, .regular ⟨.polynomial 4,[5, 34, 19],⟨areaIndex (2,8,9),false,(435671/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 43, 61, 50, 12],⟨areaIndex (0,1,9),true,(47927/500000)⟩⟩, .regular ⟨.polynomial 6,[53, 38, 51, 41, 7],⟨areaIndex (1,2,3),true,(96931/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[40, 36, 39, 37, 10],⟨areaIndex (2,8,9),true,(26207/250000)⟩⟩, .regular ⟨.polynomial 8,[39, 0, 37, 36, 4],⟨areaIndex (2,7,9),true,(59751/500000)⟩⟩,
   .regular ⟨.polynomial 9,[62, 24, 59, 39, 10],⟨areaIndex (0,4,8),true,(266243/1000000)⟩⟩, .regular ⟨.polynomial 10,[57, 25, 48, 40, 11],⟨areaIndex (1,4,8),true,(128377/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(128377/500000)⟩, ⟨areaIndex (0,4,8),true,(266243/1000000)⟩, ⟨areaIndex (2,7,9),true,(59751/500000)⟩,
   ⟨areaIndex (2,8,9),true,(26207/250000)⟩, ⟨areaIndex (1,2,3),true,(96931/1000000)⟩, ⟨areaIndex (0,1,9),true,(47927/500000)⟩,
   ⟨areaIndex (2,8,9),false,(435671/1000000)⟩, ⟨areaIndex (2,4,8),false,(621671/1000000)⟩, ⟨areaIndex (2,3,8),false,(61401/125000)⟩,
   ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (0,4,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(207821/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[46, 26, 41, 34, 12],⟨areaIndex (3,4,8),true,(112037/1000000)⟩⟩, .regular ⟨.polynomial 12,[64, 28, 60, 37, 11],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 4, 49, 41, 13],⟨areaIndex (1,2,7),true,(47547/500000)⟩⟩, .regular ⟨.polynomial 14,[8, 43, 64, 59, 18],⟨areaIndex (0,2,9),true,(73277/500000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 31, 63, 53, 23],⟨areaIndex (1,7,9),true,(103717/1000000)⟩⟩, .regular ⟨.polynomial 16,[20, 11, 61, 31, 45],⟨areaIndex (1,8,9),false,(274477/500000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 67, 31, 73, 1, 7, 0],⟨areaIndex (0,4,7),true,(185781/1000000)⟩⟩, .regular ⟨.polynomial 18,[65, 66, 47, 72, 63, 0, 22],⟨areaIndex (0,2,7),true,(106861/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[49, 67, 34, 0, 48, 68, 14],⟨areaIndex (0,4,7),true,(230511/1000000)⟩⟩, .regular ⟨.polynomial 20,[50, 60, 35, 13, 49, 61, 25],⟨areaIndex (2,8,9),true,(255603/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 26, 51, 61, 36, 14, 50],⟨areaIndex (1,3,8),false,(1597/3125)⟩⟩, .regular ⟨.polynomial 21,[57, 59, 10, 8, 52, 64, 19],⟨areaIndex (1,4,7),true,(102953/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(102953/500000)⟩, ⟨areaIndex (1,3,8),false,(1597/3125)⟩, ⟨areaIndex (2,8,9),true,(255603/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(230511/1000000)⟩, ⟨areaIndex (0,2,7),true,(106861/1000000)⟩, ⟨areaIndex (0,4,7),true,(185781/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(274477/500000)⟩, ⟨areaIndex (1,7,9),true,(103717/1000000)⟩, ⟨areaIndex (0,2,9),true,(73277/500000)⟩,
   ⟨areaIndex (1,2,7),true,(47547/500000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (3,4,8),true,(112037/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[46, 9, 52, 65, 55, 0, 26],⟨areaIndex (1,7,9),true,(107199/1000000)⟩⟩, .regular ⟨.polynomial 23,[54, 0, 39, 10, 53, 61, 19],⟨areaIndex (1,4,7),true,(59273/250000)⟩⟩,
   .regular ⟨.polynomial 24,[69, 53, 13, 11, 66, 56, 23],⟨areaIndex (2,3,7),true,(98047/500000)⟩⟩, .regular ⟨.polynomial 25,[19, 41, 67, 55, 72, 49, 30],⟨areaIndex (2,3,8),true,(255603/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[83, 41, 77, 64, 21, 44, 31],⟨areaIndex (0,7,8),true,(93129/1000000)⟩⟩, .regular ⟨.polynomial 27,[51, 56, 57, 48, 60, 45, 31],⟨areaIndex (7,8,9),true,(94809/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[81, 77, 16],⟨areaIndex (0,3,9),true,(144063/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 38, 45],⟨areaIndex (0,8,9),false,(260447/500000)⟩⟩,
   .regular ⟨.polynomial 30,[3, 79, 2],⟨areaIndex (0,8,9),true,(140469/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 69, 60],⟨areaIndex (1,2,8),true,(140547/500000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 12, 48],⟨areaIndex (2,4,8),false,(114767/250000)⟩⟩, .regular ⟨.polynomial 33,[22, 54, 51],⟨areaIndex (3,4,7),true,(298037/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(298037/1000000)⟩, ⟨areaIndex (2,4,8),false,(114767/250000)⟩, ⟨areaIndex (1,2,8),true,(140547/500000)⟩,
   ⟨areaIndex (0,8,9),true,(140469/500000)⟩, ⟨areaIndex (0,8,9),false,(260447/500000)⟩, ⟨areaIndex (0,3,9),true,(144063/500000)⟩,
   ⟨areaIndex (7,8,9),true,(94809/1000000)⟩, ⟨areaIndex (0,7,8),true,(93129/1000000)⟩, ⟨areaIndex (2,3,8),true,(255603/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(98047/500000)⟩, ⟨areaIndex (1,4,7),true,(59273/250000)⟩, ⟨areaIndex (1,7,9),true,(107199/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[52, 50, 6],⟨areaIndex (4,7,9),true,(280809/1000000)⟩⟩, .support 35 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [3, 2] ⟨areaIndex (1,2,4),true,(154953/1000000)⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 15] ⟨areaIndex (1,2,3),true,(140673/1000000)⟩, .regular ⟨.polynomial 37,[64],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 37,[73],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[50, 68, 12, 21, 10, 72, 59],⟨areaIndex (3,7,9),true,(58601/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[49, 5, 89, 21, 49],⟨areaIndex (0,4,7),false,(63291/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,1,4, false⟩,[50, 57, 10, 32, 98, 46],⟨areaIndex (1,4,8),false,(25159/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[12, 14, 91, 15, 101, 10, 88],⟨areaIndex (1,2,7),true,(63291/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[49, 32, 33, 85, 89, 76, 73],⟨areaIndex (2,8,9),true,(17531/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[48, 10, 76, 19, 103, 102, 101],⟨areaIndex (0,1,7),true,(115923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[49, 34, 76, 19, 104, 103, 102],⟨areaIndex (0,1,8),true,(39219/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(39219/250000)⟩, ⟨areaIndex (0,1,7),true,(115923/1000000)⟩, ⟨areaIndex (2,8,9),true,(17531/62500)⟩,
   ⟨areaIndex (1,2,7),true,(63291/500000)⟩, ⟨areaIndex (1,4,8),false,(25159/50000)⟩, ⟨areaIndex (0,4,7),false,(63291/125000)⟩,
   ⟨areaIndex (3,7,9),true,(58601/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,3),true,(140673/1000000)⟩, ⟨areaIndex (1,2,4),true,(154953/1000000)⟩, ⟨areaIndex (4,7,9),true,(280809/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[48, 62, 2, 77, 58, 56],⟨areaIndex (0,2,8),false,(42323/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[49, 63, 3, 78, 33, 56],⟨areaIndex (0,8,9),false,(228943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[50, 64, 4, 79, 11, 54, 89],⟨areaIndex (1,3,8),false,(434079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[51, 65, 5, 80, 95, 54],⟨areaIndex (1,8,9),false,(94339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[52, 66, 6, 81, 54, 83],⟨areaIndex (2,3,8),false,(433503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[53, 67, 7, 82, 53],⟨areaIndex (2,4,8),false,(17367/40000)⟩⟩,
   .regular ⟨.polynomial 0,[81, 24],⟨areaIndex (2,4,9),true,(694659/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 106, 96],⟨areaIndex (0,1,3),true,(301923/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[107, 103, 14],⟨areaIndex (0,3,9),true,(151601/500000)⟩⟩, .regular ⟨.polynomial 40,[12, 93, 84],⟨areaIndex (1,2,8),true,(156291/500000)⟩⟩,
   .regular ⟨.polynomial 41,[115, 107, 113, 42, 68],⟨areaIndex (0,1,9),true,(9869/100000)⟩⟩, .regular ⟨.polynomial 8,[89, 13, 4, 86, 5],⟨areaIndex (2,7,9),true,(208877/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(208877/1000000)⟩, ⟨areaIndex (0,1,9),true,(9869/100000)⟩, ⟨areaIndex (1,2,8),true,(156291/500000)⟩,
   ⟨areaIndex (0,3,9),true,(151601/500000)⟩, ⟨areaIndex (0,1,3),true,(301923/1000000)⟩, ⟨areaIndex (2,4,9),true,(694659/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(17367/40000)⟩, ⟨areaIndex (2,3,8),false,(433503/1000000)⟩, ⟨areaIndex (1,8,9),false,(94339/200000)⟩,
   ⟨areaIndex (1,3,8),false,(434079/1000000)⟩, ⟨areaIndex (0,8,9),false,(228943/500000)⟩, ⟨areaIndex (0,2,8),false,(42323/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[13, 23, 107, 34, 17],⟨areaIndex (1,7,9),true,(53919/500000)⟩⟩, .regular ⟨.polynomial 13,[97, 1, 0, 88, 60],⟨areaIndex (1,2,7),true,(14173/100000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 76, 91, 80, 56],⟨areaIndex (3,4,8),true,(57059/500000)⟩⟩, .regular ⟨.polynomial 14,[4, 8, 112, 107, 66],⟨areaIndex (0,2,9),true,(37207/250000)⟩⟩,
   .regular ⟨.polynomial 44,[86, 121, 9, 8, 65, 76, 66],⟨areaIndex (0,1,9),true,(103767/1000000)⟩⟩, .regular ⟨.polynomial 21,[99, 101, 2, 3, 94, 106, 12],⟨areaIndex (1,4,7),true,(7689/31250)⟩⟩,
   .regular ⟨.polynomial 22,[88, 4, 11, 107, 97, 0, 68],⟨areaIndex (1,7,9),true,(116619/1000000)⟩⟩, .regular ⟨.polynomial 23,[96, 0, 81, 5, 12, 103, 61],⟨areaIndex (1,4,7),true,(12661/50000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 20, 115, 10, 4, 104, 16],⟨areaIndex (0,2,7),true,(4011/25000)⟩⟩, .regular ⟨.polynomial 24,[112, 96, 6, 7, 109, 99, 25],⟨areaIndex (2,3,7),true,(214517/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[32, 90, 99, 112, 12, 95, 30],⟨areaIndex (1,4,8),true,(130709/500000)⟩⟩, .regular ⟨.polynomial 25,[32, 85, 111, 16, 13, 93, 74],⟨areaIndex (2,3,8),true,(5277/20000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(5277/20000)⟩, ⟨areaIndex (1,4,8),true,(130709/500000)⟩, ⟨areaIndex (2,3,7),true,(214517/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(4011/25000)⟩, ⟨areaIndex (1,4,7),true,(12661/50000)⟩, ⟨areaIndex (1,7,9),true,(116619/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(7689/31250)⟩, ⟨areaIndex (0,1,9),true,(103767/1000000)⟩, ⟨areaIndex (0,2,9),true,(37207/250000)⟩,
   ⟨areaIndex (3,4,8),true,(57059/500000)⟩, ⟨areaIndex (1,2,7),true,(14173/100000)⟩, ⟨areaIndex (1,7,9),true,(53919/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 26,[127, 42, 121, 108, 7, 88, 75],⟨areaIndex (0,7,8),true,(47083/500000)⟩⟩, .regular ⟨.polynomial 27,[95, 100, 18, 92, 104, 89, 75],⟨areaIndex (7,8,9),true,(593/6250)⟩⟩,
   .regular ⟨.polynomial 47,[5, 1, 101],⟨areaIndex (0,2,8),true,(173803/500000)⟩⟩, .regular ⟨.polynomial 48,[0, 25, 29],⟨areaIndex (0,2,9),true,(21277/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 112, 103],⟨areaIndex (1,2,8),true,(32773/100000)⟩⟩, .regular ⟨.polynomial 49,[0, 25, 31],⟨areaIndex (1,2,9),true,(136531/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[114, 11, 4],⟨areaIndex (1,8,9),true,(304499/1000000)⟩⟩, .regular ⟨.polynomial 33,[16, 98, 95],⟨areaIndex (3,4,7),true,(150059/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 29] ⟨areaIndex (1,2,3),true,(188667/1000000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[32, 108, 8, 12, 24, 112, 99],⟨areaIndex (3,7,9),true,(30467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[32, 8, 129, 9, 139, 5, 4],⟨areaIndex (1,2,7),true,(149627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[87, 20, 12, 123, 5, 114, 28],⟨areaIndex (2,8,9),true,(17891/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17891/62500)⟩, ⟨areaIndex (1,2,7),true,(149627/1000000)⟩, ⟨areaIndex (3,7,9),true,(30467/250000)⟩,
   ⟨areaIndex (1,2,3),true,(188667/1000000)⟩, ⟨areaIndex (3,4,7),true,(150059/500000)⟩, ⟨areaIndex (1,8,9),true,(304499/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(136531/1000000)⟩, ⟨areaIndex (1,2,8),true,(32773/100000)⟩, ⟨areaIndex (0,2,9),true,(21277/125000)⟩,
   ⟨areaIndex (0,2,8),true,(173803/500000)⟩, ⟨areaIndex (7,8,9),true,(593/6250)⟩, ⟨areaIndex (0,7,8),true,(47083/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[87, 98, 5, 13, 87],⟨areaIndex (1,4,8),false,(248403/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[87, 5, 115, 15, 142, 29, 140],⟨areaIndex (0,1,7),true,(118663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[88, 23, 115, 14, 143, 30, 141],⟨areaIndex (0,1,8),true,(164407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[87, 101, 3, 116, 11, 94],⟨areaIndex (0,8,9),false,(455161/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[88, 102, 4, 117, 7, 92, 127],⟨areaIndex (1,3,8),false,(428553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[89, 103, 5, 118, 11, 92],⟨areaIndex (1,8,9),false,(233341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[90, 104, 6, 119, 90],⟨areaIndex (2,4,8),false,(85683/200000)⟩⟩, .regular ⟨.polynomial 51,[18, 107],⟨areaIndex (0,4,9),true,(10844/15625)⟩⟩,
   .regular ⟨.polynomial 0,[119, 18],⟨areaIndex (2,4,9),true,(69473/100000)⟩⟩, .regular ⟨.polynomial 38,[7, 144, 134],⟨areaIndex (0,1,3),true,(304663/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[145, 141, 12],⟨areaIndex (0,3,9),true,(76967/250000)⟩⟩, .regular ⟨.polynomial 40,[12, 131, 122],⟨areaIndex (1,2,8),true,(335627/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(335627/1000000)⟩, ⟨areaIndex (0,3,9),true,(76967/250000)⟩, ⟨areaIndex (0,1,3),true,(304663/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(69473/100000)⟩, ⟨areaIndex (0,4,9),true,(10844/15625)⟩, ⟨areaIndex (2,4,8),false,(85683/200000)⟩,
   ⟨areaIndex (1,8,9),false,(233341/500000)⟩, ⟨areaIndex (1,3,8),false,(428553/1000000)⟩, ⟨areaIndex (0,8,9),false,(455161/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(164407/1000000)⟩, ⟨areaIndex (0,1,7),true,(118663/1000000)⟩, ⟨areaIndex (1,4,8),false,(248403/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[126, 12, 3, 123, 5],⟨areaIndex (2,7,9),true,(212951/1000000)⟩⟩, .regular ⟨.polynomial 52,[16, 115, 137, 128, 44],⟨areaIndex (1,3,9),true,(100329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 35, 138, 127, 45],⟨areaIndex (1,4,8),true,(53583/200000)⟩⟩, .regular ⟨.polynomial 43,[27, 113, 128, 117, 93],⟨areaIndex (3,4,8),true,(57939/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 7, 8, 22, 103],⟨areaIndex (0,2,9),true,(186563/1000000)⟩⟩, .regular ⟨.polynomial 44,[123, 158, 8, 7, 102, 113, 103],⟨areaIndex (0,1,9),true,(105997/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 19, 9, 143, 133, 34, 104],⟨areaIndex (1,7,9),true,(473/4000)⟩⟩, .regular ⟨.polynomial 23,[132, 0, 117, 20, 10, 139, 97],⟨areaIndex (1,4,7),true,(51193/200000)⟩⟩,
   .regular ⟨.polynomial 45,[7, 17, 151, 8, 3, 140, 14],⟨areaIndex (0,2,7),true,(179081/1000000)⟩⟩, .regular ⟨.polynomial 54,[130, 22, 143, 35, 147, 135, 109],⟨areaIndex (2,5,7),true,(56541/500000)⟩⟩,
   .regular ⟨.polynomial 24,[149, 133, 6, 23, 146, 136, 21],⟨areaIndex (2,3,7),true,(219613/1000000)⟩⟩, .regular ⟨.polynomial 55,[121, 24, 28, 137, 144, 134, 22],⟨areaIndex (2,7,9),true,(53731/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(53731/250000)⟩, ⟨areaIndex (2,3,7),true,(219613/1000000)⟩, ⟨areaIndex (2,5,7),true,(56541/500000)⟩,
   ⟨areaIndex (0,2,7),true,(179081/1000000)⟩, ⟨areaIndex (1,4,7),true,(51193/200000)⟩, ⟨areaIndex (1,7,9),true,(473/4000)⟩,
   ⟨areaIndex (0,1,9),true,(105997/1000000)⟩, ⟨areaIndex (0,2,9),true,(186563/1000000)⟩, ⟨areaIndex (3,4,8),true,(57939/500000)⟩,
   ⟨areaIndex (1,4,8),true,(53583/200000)⟩, ⟨areaIndex (1,3,9),true,(100329/1000000)⟩, ⟨areaIndex (2,7,9),true,(212951/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[27, 122, 148, 15, 12, 130, 111],⟨areaIndex (2,3,8),true,(271259/1000000)⟩⟩, .regular ⟨.polynomial 26,[164, 35, 17, 145, 7, 125, 112],⟨areaIndex (0,7,8),true,(11801/125000)⟩⟩,
   .regular ⟨.polynomial 27,[132, 137, 17, 129, 141, 126, 112],⟨areaIndex (7,8,9),true,(94887/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 1, 138],⟨areaIndex (0,2,8),true,(366489/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 24, 28],⟨areaIndex (0,2,9),true,(12349/62500)⟩⟩, .regular ⟨.polynomial 49,[17, 23, 29],⟨areaIndex (1,2,9),true,(155201/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[150, 11, 3],⟨areaIndex (1,8,9),true,(306137/1000000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 26] ⟨areaIndex (1,2,3),true,(97513/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[67, 143, 6, 11, 21, 147, 134],⟨areaIndex (3,7,9),true,(122509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[29, 6, 164, 7, 174, 21, 3],⟨areaIndex (1,2,7),true,(6219/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[122, 18, 19, 158, 4, 149, 25],⟨areaIndex (2,8,9),true,(288783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[122, 133, 4, 20, 122],⟨areaIndex (1,4,8),false,(7737/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(7737/15625)⟩, ⟨areaIndex (2,8,9),true,(288783/1000000)⟩, ⟨areaIndex (1,2,7),true,(6219/40000)⟩,
   ⟨areaIndex (3,7,9),true,(122509/1000000)⟩, ⟨areaIndex (1,2,3),true,(97513/500000)⟩, ⟨areaIndex (1,8,9),true,(306137/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(155201/1000000)⟩, ⟨areaIndex (0,2,9),true,(12349/62500)⟩, ⟨areaIndex (0,2,8),true,(366489/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(94887/1000000)⟩, ⟨areaIndex (0,7,8),true,(11801/125000)⟩, ⟨areaIndex (2,3,8),true,(271259/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[122, 20, 149, 11, 177, 26, 175],⟨areaIndex (0,1,8),true,(165401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[81, 142, 15, 14, 178, 27, 175],⟨areaIndex (0,1,7),true,(119389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[122, 136, 3, 151, 9, 129],⟨areaIndex (0,8,9),false,(45201/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[123, 137, 4, 152, 7, 127, 25],⟨areaIndex (1,3,8),false,(425289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[124, 138, 5, 153, 10, 127],⟨areaIndex (1,8,9),false,(116133/250000)⟩⟩, .regular ⟨.polynomial 51,[15, 141],⟨areaIndex (0,4,9),true,(347129/500000)⟩⟩,
   .regular ⟨.polynomial 0,[153, 15],⟨areaIndex (2,4,9),true,(694737/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 178, 168],⟨areaIndex (0,1,3),true,(305389/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[179, 175, 11],⟨areaIndex (0,3,9),true,(308509/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 165, 156],⟨areaIndex (1,2,8),true,(13659/40000)⟩⟩,
   .regular ⟨.polynomial 52,[14, 148, 170, 161, 77],⟨areaIndex (1,3,9),true,(101693/1000000)⟩⟩, .regular ⟨.polynomial 53,[1, 31, 171, 160, 78],⟨areaIndex (1,4,8),true,(270841/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(270841/1000000)⟩, ⟨areaIndex (1,3,9),true,(101693/1000000)⟩, ⟨areaIndex (1,2,8),true,(13659/40000)⟩,
   ⟨areaIndex (0,3,9),true,(308509/1000000)⟩, ⟨areaIndex (0,1,3),true,(305389/1000000)⟩, ⟨areaIndex (2,4,9),true,(694737/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(347129/500000)⟩, ⟨areaIndex (1,8,9),false,(116133/250000)⟩, ⟨areaIndex (1,3,8),false,(425289/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(45201/100000)⟩, ⟨areaIndex (0,1,7),true,(119389/1000000)⟩, ⟨areaIndex (0,1,8),true,(165401/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[23, 146, 161, 150, 126],⟨areaIndex (3,4,8),true,(5873/50000)⟩⟩, .regular ⟨.polynomial 14,[31, 6, 7, 19, 136],⟨areaIndex (0,2,9),true,(202827/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[156, 191, 7, 6, 135, 146, 136],⟨areaIndex (0,1,9),true,(13323/125000)⟩⟩, .regular ⟨.polynomial 22,[157, 17, 8, 176, 166, 31, 137],⟨areaIndex (1,7,9),true,(14897/125000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 0, 150, 18, 9, 172, 130],⟨areaIndex (1,4,7),true,(16113/62500)⟩⟩, .regular ⟨.polynomial 45,[29, 16, 184, 7, 3, 173, 12],⟨areaIndex (0,2,7),true,(37099/200000)⟩⟩,
   .regular ⟨.polynomial 54,[163, 20, 176, 31, 180, 168, 142],⟨areaIndex (2,5,7),true,(114293/1000000)⟩⟩, .regular ⟨.polynomial 24,[182, 166, 6, 21, 179, 169, 19],⟨areaIndex (2,3,7),true,(44441/200000)⟩⟩,
   .regular ⟨.polynomial 55,[154, 22, 25, 170, 177, 167, 20],⟨areaIndex (2,7,9),true,(217041/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 155, 181, 14, 11, 163, 144],⟨areaIndex (2,3,8),true,(272531/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[197, 31, 16, 178, 7, 158, 145],⟨areaIndex (0,7,8),true,(18899/200000)⟩⟩, .regular ⟨.polynomial 27,[165, 170, 16, 162, 174, 159, 145],⟨areaIndex (7,8,9),true,(11861/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(11861/125000)⟩, ⟨areaIndex (0,7,8),true,(18899/200000)⟩, ⟨areaIndex (2,3,8),true,(272531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(217041/1000000)⟩, ⟨areaIndex (2,3,7),true,(44441/200000)⟩, ⟨areaIndex (2,5,7),true,(114293/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(37099/200000)⟩, ⟨areaIndex (1,4,7),true,(16113/62500)⟩, ⟨areaIndex (1,7,9),true,(14897/125000)⟩,
   ⟨areaIndex (0,1,9),true,(13323/125000)⟩, ⟨areaIndex (0,2,9),true,(202827/1000000)⟩, ⟨areaIndex (3,4,8),true,(5873/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[6, 1, 171],⟨areaIndex (0,2,8),true,(37299/100000)⟩⟩, .regular ⟨.polynomial 48,[0, 22, 26],⟨areaIndex (0,2,9),true,(209763/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 21, 27],⟨areaIndex (1,2,9),true,(82863/500000)⟩⟩, .regular ⟨.polynomial 50,[183, 11, 3],⟨areaIndex (1,8,9),true,(38383/125000)⟩⟩,
   .regular ⟨.polynomial 34,[164, 162, 4],⟨areaIndex (4,7,9),true,(35111/125000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [19, 25] ⟨areaIndex (1,2,3),true,(99757/500000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[101, 177, 7, 12, 21, 181, 168],⟨areaIndex (3,7,9),true,(122597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[28, 7, 198, 8, 208, 21, 4],⟨areaIndex (1,2,7),true,(79663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[156, 19, 20, 192, 5, 183, 25],⟨areaIndex (2,8,9),true,(145139/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[156, 167, 5, 21, 156],⟨areaIndex (1,4,8),false,(494241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[156, 21, 183, 12, 211, 26, 209],⟨areaIndex (0,1,8),true,(82827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[115, 176, 16, 15, 212, 27, 209],⟨areaIndex (0,1,7),true,(119763/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(119763/1000000)⟩, ⟨areaIndex (0,1,8),true,(82827/500000)⟩, ⟨areaIndex (1,4,8),false,(494241/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(145139/500000)⟩, ⟨areaIndex (1,2,7),true,(79663/500000)⟩, ⟨areaIndex (3,7,9),true,(122597/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(99757/500000)⟩, ⟨areaIndex (4,7,9),true,(35111/125000)⟩, ⟨areaIndex (1,8,9),true,(38383/125000)⟩,
   ⟨areaIndex (1,2,9),true,(82863/500000)⟩, ⟨areaIndex (0,2,9),true,(209763/1000000)⟩, ⟨areaIndex (0,2,8),true,(37299/100000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[156, 170, 3, 185, 10, 163],⟨areaIndex (0,8,9),false,(450607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[157, 171, 4, 186, 7, 161, 26],⟨areaIndex (1,3,8),false,(424301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[158, 172, 5, 187, 11, 161],⟨areaIndex (1,8,9),false,(11583/25000)⟩⟩, .regular ⟨.polynomial 51,[16, 175],⟨areaIndex (0,4,9),true,(138869/200000)⟩⟩,
   .regular ⟨.polynomial 0,[187, 16],⟨areaIndex (2,4,9),true,(347369/500000)⟩⟩, .regular ⟨.polynomial 38,[5, 212, 202],⟨areaIndex (0,1,3),true,(305763/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[213, 209, 11],⟨areaIndex (0,3,9),true,(308597/1000000)⟩⟩, .regular ⟨.polynomial 40,[11, 199, 190],⟨areaIndex (1,2,8),true,(172663/500000)⟩⟩,
   .regular ⟨.polynomial 41,[221, 4, 219, 18, 174],⟨areaIndex (0,1,9),true,(13371/125000)⟩⟩, .regular ⟨.polynomial 56,[3, 196, 2, 15, 176],⟨areaIndex (1,3,9),true,(102991/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 33, 206, 195, 113],⟨areaIndex (1,4,8),true,(27313/100000)⟩⟩, .regular ⟨.polynomial 43,[25, 181, 196, 185, 161],⟨areaIndex (3,4,8),true,(117731/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(117731/1000000)⟩, ⟨areaIndex (1,4,8),true,(27313/100000)⟩, ⟨areaIndex (1,3,9),true,(102991/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(13371/125000)⟩, ⟨areaIndex (1,2,8),true,(172663/500000)⟩, ⟨areaIndex (0,3,9),true,(308597/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(305763/1000000)⟩, ⟨areaIndex (2,4,9),true,(347369/500000)⟩, ⟨areaIndex (0,4,9),true,(138869/200000)⟩,
   ⟨areaIndex (1,8,9),false,(11583/25000)⟩, ⟨areaIndex (1,3,8),false,(424301/1000000)⟩, ⟨areaIndex (0,8,9),false,(450607/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[3, 7, 8, 21, 171],⟨areaIndex (0,2,9),true,(26471/125000)⟩⟩, .regular ⟨.polynomial 22,[191, 17, 8, 210, 200, 32, 171],⟨areaIndex (1,7,9),true,(11979/100000)⟩⟩,
   .regular ⟨.polynomial 23,[199, 0, 184, 18, 9, 206, 164],⟨areaIndex (1,4,7),true,(16189/62500)⟩⟩, .regular ⟨.polynomial 45,[30, 16, 218, 7, 2, 207, 12],⟨areaIndex (0,2,7),true,(94711/500000)⟩⟩,
   .regular ⟨.polynomial 54,[197, 20, 210, 32, 214, 202, 176],⟨areaIndex (2,5,7),true,(23/200)⟩⟩, .regular ⟨.polynomial 24,[216, 200, 5, 21, 213, 203, 19],⟨areaIndex (2,3,7),true,(27953/125000)⟩⟩,
   .regular ⟨.polynomial 55,[188, 22, 26, 204, 211, 201, 20],⟨areaIndex (2,7,9),true,(218347/1000000)⟩⟩, .regular ⟨.polynomial 25,[25, 189, 215, 14, 11, 197, 178],⟨areaIndex (2,3,8),true,(136699/500000)⟩⟩,
   .regular ⟨.polynomial 26,[231, 32, 16, 212, 11, 192, 179],⟨areaIndex (0,7,8),true,(5909/62500)⟩⟩, .regular ⟨.polynomial 47,[5, 0, 204],⟨areaIndex (0,2,8),true,(188483/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 21, 25],⟨areaIndex (0,2,9),true,(216637/1000000)⟩⟩, .regular ⟨.polynomial 57,[184, 182, 18],⟨areaIndex (1,2,4),false,(774427/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,4),false,(774427/1000000)⟩, ⟨areaIndex (0,2,9),true,(216637/1000000)⟩, ⟨areaIndex (0,2,8),true,(188483/500000)⟩,
   ⟨areaIndex (0,7,8),true,(5909/62500)⟩, ⟨areaIndex (2,3,8),true,(136699/500000)⟩, ⟨areaIndex (2,7,9),true,(218347/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(27953/125000)⟩, ⟨areaIndex (2,5,7),true,(23/200)⟩, ⟨areaIndex (0,2,7),true,(94711/500000)⟩,
   ⟨areaIndex (1,4,7),true,(16189/62500)⟩, ⟨areaIndex (1,7,9),true,(11979/100000)⟩, ⟨areaIndex (0,2,9),true,(26471/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 49,[16, 21, 27],⟨areaIndex (1,2,9),true,(43071/250000)⟩⟩, .regular ⟨.polynomial 50,[217, 11, 37],⟨areaIndex (1,8,9),true,(153839/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [18, 24] ⟨areaIndex (1,2,3),true,(101049/500000)⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[134, 210, 6, 11, 20, 214, 201],⟨areaIndex (3,7,9),true,(122609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[27, 40, 231, 7, 241, 20, 3],⟨areaIndex (1,2,7),true,(10107/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[189, 17, 18, 225, 4, 216, 24],⟨areaIndex (2,8,9),true,(72791/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[189, 200, 4, 19, 189],⟨areaIndex (1,4,8),false,(493627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[189, 19, 216, 11, 244, 25, 242],⟨areaIndex (0,1,8),true,(41447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[148, 209, 15, 14, 245, 26, 242],⟨areaIndex (0,1,7),true,(14997/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[189, 203, 3, 218, 10, 196],⟨areaIndex (0,8,9),false,(56227/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[190, 204, 4, 219, 7, 194, 24],⟨areaIndex (1,3,8),false,(84711/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[191, 205, 5, 220, 10, 194],⟨areaIndex (1,8,9),false,(92513/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(92513/200000)⟩, ⟨areaIndex (1,3,8),false,(84711/200000)⟩, ⟨areaIndex (0,8,9),false,(56227/125000)⟩,
   ⟨areaIndex (0,1,7),true,(14997/125000)⟩, ⟨areaIndex (0,1,8),true,(41447/250000)⟩, ⟨areaIndex (1,4,8),false,(493627/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(72791/250000)⟩, ⟨areaIndex (1,2,7),true,(10107/62500)⟩, ⟨areaIndex (3,7,9),true,(122609/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(101049/500000)⟩, ⟨areaIndex (1,8,9),true,(153839/500000)⟩, ⟨areaIndex (1,2,9),true,(43071/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 51,[15, 208],⟨areaIndex (0,4,9),true,(347197/500000)⟩⟩, .regular ⟨.polynomial 38,[4, 244, 234],⟨areaIndex (0,1,3),true,(38247/125000)⟩⟩,
   .regular ⟨.polynomial 39,[245, 241, 10],⟨areaIndex (0,3,9),true,(308609/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 231, 222],⟨areaIndex (1,2,8),true,(5433/15625)⟩⟩,
   .regular ⟨.polynomial 58,[253, 1, 2, 17, 207],⟨areaIndex (0,1,9),true,(108691/1000000)⟩⟩, .regular ⟨.polynomial 56,[3, 228, 2, 14, 208],⟨areaIndex (1,3,9),true,(103929/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 30, 238, 227, 145],⟨areaIndex (1,4,8),true,(136997/500000)⟩⟩, .regular ⟨.polynomial 43,[23, 213, 228, 217, 193],⟨areaIndex (3,4,8),true,(29479/250000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 39, 7, 19, 203],⟨areaIndex (0,2,9),true,(6819/31250)⟩⟩, .regular ⟨.polynomial 22,[223, 16, 40, 242, 232, 30, 203],⟨areaIndex (1,7,9),true,(60089/500000)⟩⟩,
   .regular ⟨.polynomial 23,[231, 0, 216, 17, 41, 238, 196],⟨areaIndex (1,4,7),true,(129891/500000)⟩⟩, .regular ⟨.polynomial 45,[28, 15, 250, 7, 2, 239, 11],⟨areaIndex (0,2,7),true,(192037/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(192037/1000000)⟩, ⟨areaIndex (1,4,7),true,(129891/500000)⟩, ⟨areaIndex (1,7,9),true,(60089/500000)⟩,
   ⟨areaIndex (0,2,9),true,(6819/31250)⟩, ⟨areaIndex (3,4,8),true,(29479/250000)⟩, ⟨areaIndex (1,4,8),true,(136997/500000)⟩,
   ⟨areaIndex (1,3,9),true,(103929/1000000)⟩, ⟨areaIndex (0,1,9),true,(108691/1000000)⟩, ⟨areaIndex (1,2,8),true,(5433/15625)⟩,
   ⟨areaIndex (0,3,9),true,(308609/1000000)⟩, ⟨areaIndex (0,1,3),true,(38247/125000)⟩, ⟨areaIndex (0,4,9),true,(347197/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 54,[229, 19, 242, 30, 246, 234, 208],⟨areaIndex (2,5,7),true,(14427/125000)⟩⟩, .regular ⟨.polynomial 24,[248, 232, 5, 20, 245, 235, 18],⟨areaIndex (2,3,7),true,(56133/250000)⟩⟩,
   .regular ⟨.polynomial 55,[220, 21, 24, 236, 243, 233, 19],⟨areaIndex (2,7,9),true,(13699/62500)⟩⟩, .regular ⟨.polynomial 25,[24, 221, 247, 46, 11, 229, 210],⟨areaIndex (2,3,8),true,(54783/200000)⟩⟩,
   .regular ⟨.polynomial 26,[263, 64, 15, 244, 11, 224, 211],⟨areaIndex (0,7,8),true,(11841/125000)⟩⟩, .regular ⟨.polynomial 47,[5, 0, 236],⟨areaIndex (0,2,8),true,(75953/200000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 20, 24],⟨areaIndex (0,2,9),true,(221113/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 19, 25],⟨areaIndex (1,2,9),true,(176311/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[248, 10, 68],⟨areaIndex (1,8,9),true,(154033/500000)⟩⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 22] ⟨areaIndex (1,2,3),true,(50937/250000)⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[165, 241, 5, 10, 19, 245, 232],⟨areaIndex (3,7,9),true,(122611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[25, 71, 262, 6, 272, 19, 3],⟨areaIndex (1,2,7),true,(81603/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(81603/500000)⟩, ⟨areaIndex (3,7,9),true,(122611/1000000)⟩, ⟨areaIndex (1,2,3),true,(50937/250000)⟩,
   ⟨areaIndex (1,8,9),true,(154033/500000)⟩, ⟨areaIndex (1,2,9),true,(176311/1000000)⟩, ⟨areaIndex (0,2,9),true,(221113/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(75953/200000)⟩, ⟨areaIndex (0,7,8),true,(11841/125000)⟩, ⟨areaIndex (2,3,8),true,(54783/200000)⟩,
   ⟨areaIndex (2,7,9),true,(13699/62500)⟩, ⟨areaIndex (2,3,7),true,(56133/250000)⟩, ⟨areaIndex (2,5,7),true,(14427/125000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[220, 16, 17, 256, 4, 247, 55],⟨areaIndex (2,8,9),true,(291711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[220, 231, 4, 18, 220],⟨areaIndex (1,4,8),false,(493239/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[220, 18, 247, 10, 275, 24, 273],⟨areaIndex (0,1,8),true,(33173/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[179, 240, 14, 13, 276, 25, 273],⟨areaIndex (0,1,7),true,(120101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[220, 234, 3, 249, 9, 227],⟨areaIndex (0,8,9),false,(4493/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[221, 235, 4, 250, 7, 225, 23],⟨areaIndex (1,3,8),false,(423041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[222, 236, 5, 251, 10, 225],⟨areaIndex (1,8,9),false,(231051/500000)⟩⟩, .regular ⟨.polynomial 51,[14, 239],⟨areaIndex (0,4,9),true,(347289/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 275, 265],⟨areaIndex (0,1,3),true,(306101/1000000)⟩⟩, .regular ⟨.polynomial 39,[276, 272, 10],⟨areaIndex (0,3,9),true,(308611/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 262, 253],⟨areaIndex (1,2,8),true,(174603/500000)⟩⟩, .regular ⟨.polynomial 58,[284, 1, 2, 16, 238],⟨areaIndex (0,1,9),true,(11029/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11029/100000)⟩, ⟨areaIndex (1,2,8),true,(174603/500000)⟩, ⟨areaIndex (0,3,9),true,(308611/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306101/1000000)⟩, ⟨areaIndex (0,4,9),true,(347289/500000)⟩, ⟨areaIndex (1,8,9),false,(231051/500000)⟩,
   ⟨areaIndex (1,3,8),false,(423041/1000000)⟩, ⟨areaIndex (0,8,9),false,(4493/10000)⟩, ⟨areaIndex (0,1,7),true,(120101/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(33173/200000)⟩, ⟨areaIndex (1,4,8),false,(493239/1000000)⟩, ⟨areaIndex (2,8,9),true,(291711/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 56,[3, 259, 2, 14, 239],⟨areaIndex (1,3,9),true,(4181/40000)⟩⟩, .regular ⟨.polynomial 53,[2, 29, 269, 258, 176],⟨areaIndex (1,4,8),true,(274549/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 244, 259, 248, 224],⟨areaIndex (3,4,8),true,(118027/1000000)⟩⟩, .regular ⟨.polynomial 14,[3, 70, 7, 19, 234],⟨areaIndex (0,2,9),true,(222613/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[254, 16, 71, 273, 263, 29, 234],⟨areaIndex (1,7,9),true,(120421/1000000)⟩⟩, .regular ⟨.polynomial 23,[262, 0, 247, 17, 72, 269, 227],⟨areaIndex (1,4,7),true,(8133/31250)⟩⟩,
   .regular ⟨.polynomial 45,[27, 15, 281, 7, 2, 270, 11],⟨areaIndex (0,2,7),true,(96877/500000)⟩⟩, .regular ⟨.polynomial 54,[260, 19, 273, 29, 277, 265, 239],⟨areaIndex (2,5,7),true,(57839/500000)⟩⟩,
   .regular ⟨.polynomial 24,[279, 263, 5, 20, 276, 266, 18],⟨areaIndex (2,3,7),true,(225103/1000000)⟩⟩, .regular ⟨.polynomial 55,[251, 21, 24, 267, 274, 264, 19],⟨areaIndex (2,7,9),true,(219711/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[24, 252, 278, 77, 11, 260, 241],⟨areaIndex (2,3,8),true,(137121/500000)⟩⟩, .regular ⟨.polynomial 26,[294, 95, 15, 275, 11, 255, 242],⟨areaIndex (0,7,8),true,(94913/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(94913/1000000)⟩, ⟨areaIndex (2,3,8),true,(137121/500000)⟩, ⟨areaIndex (2,7,9),true,(219711/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(225103/1000000)⟩, ⟨areaIndex (2,5,7),true,(57839/500000)⟩, ⟨areaIndex (0,2,7),true,(96877/500000)⟩,
   ⟨areaIndex (1,4,7),true,(8133/31250)⟩, ⟨areaIndex (1,7,9),true,(120421/1000000)⟩, ⟨areaIndex (0,2,9),true,(222613/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(118027/1000000)⟩, ⟨areaIndex (1,4,8),true,(274549/1000000)⟩, ⟨areaIndex (1,3,9),true,(4181/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[5, 0, 267],⟨areaIndex (0,2,8),true,(381667/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 20, 24],⟨areaIndex (0,2,9),true,(112039/500000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 19, 25],⟨areaIndex (1,2,9),true,(35763/200000)⟩⟩, .regular ⟨.polynomial 50,[279, 10, 99],⟨areaIndex (1,8,9),true,(308309/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [17, 22] ⟨areaIndex (1,2,3),true,(102399/500000)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[24, 101, 292, 5, 302, 18, 2],⟨areaIndex (1,2,7),true,(164159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[250, 15, 16, 286, 3, 277, 85],⟨areaIndex (2,8,9),true,(73013/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[250, 261, 3, 17, 250],⟨areaIndex (1,4,8),false,(123249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[250, 17, 277, 9, 305, 23, 303],⟨areaIndex (0,1,8),true,(16591/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[209, 270, 13, 12, 306, 24, 303],⟨areaIndex (0,1,7),true,(60089/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[250, 264, 3, 279, 8, 257],⟨areaIndex (0,8,9),false,(448959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[251, 265, 4, 280, 6, 255, 22],⟨areaIndex (1,3,8),false,(84543/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(84543/200000)⟩, ⟨areaIndex (0,8,9),false,(448959/1000000)⟩, ⟨areaIndex (0,1,7),true,(60089/500000)⟩,
   ⟨areaIndex (0,1,8),true,(16591/100000)⟩, ⟨areaIndex (1,4,8),false,(123249/250000)⟩, ⟨areaIndex (2,8,9),true,(73013/250000)⟩,
   ⟨areaIndex (1,2,7),true,(164159/1000000)⟩, ⟨areaIndex (1,2,3),true,(102399/500000)⟩, ⟨areaIndex (1,8,9),true,(308309/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(35763/200000)⟩, ⟨areaIndex (0,2,9),true,(112039/500000)⟩, ⟨areaIndex (0,2,8),true,(381667/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[252, 266, 5, 281, 9, 255],⟨areaIndex (1,8,9),false,(461813/1000000)⟩⟩, .regular ⟨.polynomial 51,[13, 269],⟨areaIndex (0,4,9),true,(694763/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 305, 295],⟨areaIndex (0,1,3),true,(153089/500000)⟩⟩, .regular ⟨.polynomial 40,[9, 291, 282],⟨areaIndex (1,2,8),true,(350159/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[313, 30, 1, 14, 267],⟨areaIndex (0,1,9),true,(27837/250000)⟩⟩, .regular ⟨.polynomial 56,[2, 288, 31, 12, 268],⟨areaIndex (1,3,9),true,(13113/125000)⟩⟩,
   .regular ⟨.polynomial 53,[2, 27, 298, 287, 205],⟨areaIndex (1,4,8),true,(137449/500000)⟩⟩, .regular ⟨.polynomial 43,[20, 273, 288, 277, 253],⟨areaIndex (3,4,8),true,(118097/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[3, 99, 6, 17, 263],⟨areaIndex (0,2,9),true,(225417/1000000)⟩⟩, .regular ⟨.polynomial 22,[283, 15, 100, 302, 292, 27, 263],⟨areaIndex (1,7,9),true,(60287/500000)⟩⟩,
   .regular ⟨.polynomial 23,[291, 0, 276, 16, 101, 298, 256],⟨areaIndex (1,4,7),true,(130279/500000)⟩⟩, .regular ⟨.polynomial 45,[25, 14, 310, 7, 2, 299, 10],⟨areaIndex (0,2,7),true,(97421/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97421/500000)⟩, ⟨areaIndex (1,4,7),true,(130279/500000)⟩, ⟨areaIndex (1,7,9),true,(60287/500000)⟩,
   ⟨areaIndex (0,2,9),true,(225417/1000000)⟩, ⟨areaIndex (3,4,8),true,(118097/1000000)⟩, ⟨areaIndex (1,4,8),true,(137449/500000)⟩,
   ⟨areaIndex (1,3,9),true,(13113/125000)⟩, ⟨areaIndex (0,1,9),true,(27837/250000)⟩, ⟨areaIndex (1,2,8),true,(350159/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153089/500000)⟩, ⟨areaIndex (0,4,9),true,(694763/1000000)⟩, ⟨areaIndex (1,8,9),false,(461813/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 54,[289, 18, 302, 27, 306, 294, 268],⟨areaIndex (2,5,7),true,(23169/200000)⟩⟩, .regular ⟨.polynomial 24,[308, 292, 5, 19, 305, 295, 17],⟨areaIndex (2,3,7),true,(45093/200000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 280, 306, 105, 10, 288, 269],⟨areaIndex (2,3,8),true,(274451/1000000)⟩⟩, .regular ⟨.polynomial 26,[322, 123, 13, 303, 10, 283, 270],⟨areaIndex (0,7,8),true,(95043/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[4, 0, 295],⟨areaIndex (0,2,8),true,(76577/200000)⟩⟩, .regular ⟨.polynomial 48,[0, 18, 22],⟨areaIndex (0,2,9),true,(112989/500000)⟩⟩,
   .regular ⟨.polynomial 49,[14, 17, 23],⟨areaIndex (1,2,9),true,(90199/500000)⟩⟩, .regular ⟨.polynomial 50,[307, 9, 127],⟨areaIndex (1,8,9),true,(154231/500000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [16, 20] ⟨areaIndex (1,2,3),true,(205469/1000000)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[22, 129, 320, 5, 330, 17, 2],⟨areaIndex (1,2,7),true,(164771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[278, 14, 15, 314, 3, 305, 113],⟨areaIndex (2,8,9),true,(292267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[278, 289, 3, 16, 278],⟨areaIndex (1,4,8),false,(492843/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(492843/1000000)⟩, ⟨areaIndex (2,8,9),true,(292267/1000000)⟩, ⟨areaIndex (1,2,7),true,(164771/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(205469/1000000)⟩, ⟨areaIndex (1,8,9),true,(154231/500000)⟩, ⟨areaIndex (1,2,9),true,(90199/500000)⟩,
   ⟨areaIndex (0,2,9),true,(112989/500000)⟩, ⟨areaIndex (0,2,8),true,(76577/200000)⟩, ⟨areaIndex (0,7,8),true,(95043/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(274451/1000000)⟩, ⟨areaIndex (2,3,7),true,(45093/200000)⟩, ⟨areaIndex (2,5,7),true,(23169/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[236, 297, 11, 10, 333, 21, 330],⟨areaIndex (0,1,7),true,(120227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[277, 291, 2, 306, 7, 284],⟨areaIndex (0,8,9),false,(22437/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[278, 292, 3, 307, 5, 282, 20],⟨areaIndex (1,3,8),false,(211253/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[279, 293, 4, 308, 8, 282],⟨areaIndex (1,8,9),false,(461631/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[12, 296],⟨areaIndex (0,4,9),true,(694893/1000000)⟩⟩, .regular ⟨.polynomial 38,[4, 332, 322],⟨areaIndex (0,1,3),true,(306227/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 318, 309],⟨areaIndex (1,2,8),true,(350771/1000000)⟩⟩, .regular ⟨.polynomial 58,[340, 57, 1, 13, 294],⟨areaIndex (0,1,9),true,(56013/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 24, 324, 313, 231],⟨areaIndex (1,4,8),true,(275121/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 299, 314, 303, 279],⟨areaIndex (3,4,8),true,(118141/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 125, 5, 15, 289],⟨areaIndex (0,2,9),true,(227199/1000000)⟩⟩, .regular ⟨.polynomial 22,[309, 13, 126, 328, 318, 24, 289],⟨areaIndex (1,7,9),true,(120673/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(120673/1000000)⟩, ⟨areaIndex (0,2,9),true,(227199/1000000)⟩, ⟨areaIndex (3,4,8),true,(118141/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(275121/1000000)⟩, ⟨areaIndex (0,1,9),true,(56013/500000)⟩, ⟨areaIndex (1,2,8),true,(350771/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(306227/1000000)⟩, ⟨areaIndex (0,4,9),true,(694893/1000000)⟩, ⟨areaIndex (1,8,9),false,(461631/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(211253/500000)⟩, ⟨areaIndex (0,8,9),false,(22437/50000)⟩, ⟨areaIndex (0,1,7),true,(120227/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 23,[317, 0, 302, 14, 127, 324, 282],⟨areaIndex (1,4,7),true,(16297/62500)⟩⟩, .regular ⟨.polynomial 54,[314, 15, 327, 23, 331, 319, 293],⟨areaIndex (2,5,7),true,(115951/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[333, 317, 4, 16, 330, 320, 14],⟨areaIndex (2,3,7),true,(7053/31250)⟩⟩, .regular ⟨.polynomial 55,[305, 17, 19, 321, 328, 318, 15],⟨areaIndex (2,7,9),true,(110129/500000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 306, 332, 131, 9, 314, 295],⟨areaIndex (2,3,8),true,(34323/125000)⟩⟩, .regular ⟨.polynomial 26,[348, 149, 12, 329, 9, 309, 296],⟨areaIndex (0,7,8),true,(95127/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 14, 19],⟨areaIndex (1,2,9),true,(181407/1000000)⟩⟩, .regular ⟨.polynomial 50,[331, 7, 151],⟨areaIndex (1,8,9),true,(308561/1000000)⟩⟩,
   .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [13, 17] ⟨areaIndex (1,2,3),true,(2059/10000)⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 153, 344, 3, 354, 14, 2],⟨areaIndex (1,2,7),true,(165163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[302, 12, 13, 338, 3, 329, 137],⟨areaIndex (2,8,9),true,(58481/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[302, 313, 3, 14, 302],⟨areaIndex (1,4,8),false,(61593/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(61593/125000)⟩, ⟨areaIndex (2,8,9),true,(58481/200000)⟩, ⟨areaIndex (1,2,7),true,(165163/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2059/10000)⟩, ⟨areaIndex (1,8,9),true,(308561/1000000)⟩, ⟨areaIndex (1,2,9),true,(181407/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(95127/1000000)⟩, ⟨areaIndex (2,3,8),true,(34323/125000)⟩, ⟨areaIndex (2,7,9),true,(110129/500000)⟩,
   ⟨areaIndex (2,3,7),true,(7053/31250)⟩, ⟨areaIndex (2,5,7),true,(115951/1000000)⟩, ⟨areaIndex (1,4,7),true,(16297/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[302, 14, 329, 7, 357, 18, 355],⟨areaIndex (0,1,8),true,(41489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[261, 322, 11, 10, 358, 19, 355],⟨areaIndex (0,1,7),true,(60129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[302, 316, 3, 331, 15, 309],⟨areaIndex (0,8,9),false,(2243/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[303, 317, 4, 332, 8, 306],⟨areaIndex (1,8,9),false,(92303/200000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 320],⟨areaIndex (0,4,9),true,(694977/1000000)⟩⟩, .regular ⟨.polynomial 38,[3, 356, 346],⟨areaIndex (0,1,3),true,(153129/500000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 342, 333],⟨areaIndex (1,2,8),true,(351163/1000000)⟩⟩, .regular ⟨.polynomial 58,[364, 81, 1, 20, 318],⟨areaIndex (0,1,9),true,(56231/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 22, 348, 337, 255],⟨areaIndex (1,4,8),true,(275263/1000000)⟩⟩, .regular ⟨.polynomial 43,[16, 323, 338, 327, 303],⟨areaIndex (3,4,8),true,(11817/100000)⟩⟩,
   .regular ⟨.polynomial 14,[2, 149, 5, 15, 313],⟨areaIndex (0,2,9),true,(228339/1000000)⟩⟩, .regular ⟨.polynomial 22,[333, 13, 150, 352, 342, 22, 313],⟨areaIndex (1,7,9),true,(3773/31250)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(3773/31250)⟩, ⟨areaIndex (0,2,9),true,(228339/1000000)⟩, ⟨areaIndex (3,4,8),true,(11817/100000)⟩,
   ⟨areaIndex (1,4,8),true,(275263/1000000)⟩, ⟨areaIndex (0,1,9),true,(56231/500000)⟩, ⟨areaIndex (1,2,8),true,(351163/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(153129/500000)⟩, ⟨areaIndex (0,4,9),true,(694977/1000000)⟩, ⟨areaIndex (1,8,9),false,(92303/200000)⟩,
   ⟨areaIndex (0,8,9),false,(2243/5000)⟩, ⟨areaIndex (0,1,7),true,(60129/500000)⟩, ⟨areaIndex (0,1,8),true,(41489/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 23,[341, 0, 326, 14, 151, 348, 306],⟨areaIndex (1,4,7),true,(65219/250000)⟩⟩, .regular ⟨.polynomial 45,[21, 12, 360, 6, 2, 349, 9],⟨areaIndex (0,2,7),true,(97989/500000)⟩⟩,
   .regular ⟨.polynomial 24,[357, 341, 4, 16, 354, 344, 14],⟨areaIndex (2,3,7),true,(45169/200000)⟩⟩, .regular ⟨.polynomial 55,[329, 17, 19, 345, 352, 342, 15],⟨areaIndex (2,7,9),true,(44079/200000)⟩⟩,
   .regular ⟨.polynomial 25,[19, 330, 356, 155, 9, 338, 319],⟨areaIndex (2,3,8),true,(27467/100000)⟩⟩, .regular ⟨.polynomial 26,[372, 173, 12, 353, 9, 333, 320],⟨areaIndex (0,7,8),true,(95181/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[4, 369, 3],⟨areaIndex (0,2,3),true,(514823/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 15, 20],⟨areaIndex (1,2,9),true,(182053/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[356, 8, 176],⟨areaIndex (1,8,9),true,(19289/62500)⟩⟩, .regular ⟨.polynomial 60,[281, 4, 341],⟨areaIndex (2,5,8),false,(53933/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[19, 178, 369, 4, 379, 15, 2],⟨areaIndex (1,2,7),true,(82707/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[326, 337, 2, 14, 326],⟨areaIndex (1,4,8),false,(492681/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(492681/1000000)⟩, ⟨areaIndex (1,2,7),true,(82707/500000)⟩, ⟨areaIndex (2,5,8),false,(53933/100000)⟩,
   ⟨areaIndex (1,8,9),true,(19289/62500)⟩, ⟨areaIndex (1,2,9),true,(182053/1000000)⟩, ⟨areaIndex (0,2,3),true,(514823/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(95181/1000000)⟩, ⟨areaIndex (2,3,8),true,(27467/100000)⟩, ⟨areaIndex (2,7,9),true,(44079/200000)⟩,
   ⟨areaIndex (2,3,7),true,(45169/200000)⟩, ⟨areaIndex (0,2,7),true,(97989/500000)⟩, ⟨areaIndex (1,4,7),true,(65219/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(514823/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(308611/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(694977/1000000)⟩, ⟨areaIndex (1,2,4),false,(774427/1000000)⟩, ⟨areaIndex (1,2,7),true,(82707/500000)⟩,
   ⟨areaIndex (1,2,8),true,(351163/1000000)⟩, ⟨areaIndex (1,2,9),true,(182053/1000000)⟩, ⟨areaIndex (1,4,7),true,(65219/250000)⟩,
   ⟨areaIndex (1,4,8),false,(492681/1000000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(45169/200000)⟩, ⟨areaIndex (2,3,8),true,(27467/100000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(347369/500000)⟩,
   ⟨areaIndex (2,5,8),false,(53933/100000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(44079/200000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(11817/100000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(122611/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(35111/125000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpmppStage0
