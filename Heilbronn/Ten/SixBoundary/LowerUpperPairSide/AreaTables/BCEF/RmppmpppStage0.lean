module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpppStage0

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(221495287309/250000000000)⟩, ⟨areaIndex (2,4,9),false,(807670561091/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(239768233/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(863207567/1000000000)⟩, ⟨areaIndex (1,5,9),false,(194523117629/200000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (0,3,4),false,(84884049911/100000000000)⟩,
   ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(405469788283/500000000000)⟩, ⟨areaIndex (0,1,9),false,(660703420211/1000000000000)⟩,
   ⟨areaIndex (0,1,4),false,(292259/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(707741/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(147817/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(115112251629/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (221495287309/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (807670561091/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (239768233/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (194523117629/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (84884049911/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (405469788283/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (660703420211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation1 : Relation := .fan (2,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,1,2,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 5 2 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 2 4 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 7 2 3 4 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 7 2 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 3 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 0 2 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 4 9 1 2 3 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 7 8 2 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,1,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (1,7,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,4,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (4,7,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def terms27 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms28 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation33 : Relation := .fan (0,1,9) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,3) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,3,5) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,8) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨3,1,2,8,9⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨9,0,2,3,8⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 0 9 2 4 7 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 7 0 1 4 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 4 8 0 2 3 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,2,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (1,2,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .affine (1,3,5,8)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (2,4,7,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (1,3,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,4,8) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 1 7 2 3 8 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 1 7 2 4 8 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 8 0 3 7 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 2 7 1 3 4 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 7 1 3 4 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 7 8 0 1 4 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (0,2,3,7)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (1,2,3,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (1,2,4,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (1,3,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (2,4,7,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def terms68 : SignedPoly := [((1),[(4,5,9),(4,7,9)]), ((-1023/1000),[(4,5,9)]), ((1023/1000),[(4,5,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 5) (c := 0) (d := 7) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms69 : SignedPoly := [((1),[(4,7,9),(4,5,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(5,7,9)])]

def clause69 : Clause := [(terms69.index facts).getD []]

theorem clause69_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause69).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms69 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 7) (c := 0) (d := 5) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms69,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation70 : Relation := .fan (3,4,7) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨1,0,7,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨1,2,3,8,9⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 3 7 0 1 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (1,2,3,7)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (1,4,9) 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 2 7 1 4 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 3 8 1 2 4 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (2,3,4,8)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,8,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,1,2,3,7⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨8,1,2,3,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,1,2,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,1,2,7,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨8,1,3,7,9⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨9,1,2,3,8⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .six 1 8 2 3 4 9

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .six 2 9 3 4 7 8

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,3,4,7)

def clause92 : Clause := [(relation92.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   clause68_holds S hs,
   clause69_holds S hs,
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 24],⟨areaIndex (7,8,9),false,(207821/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 27, 22],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 25, 15],⟨areaIndex (2,4,8),false,(621671/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 29, 16],⟨areaIndex (2,8,9),false,(435671/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[58, 49, 56, 54, 16],⟨areaIndex (0,2,5),true,(102853/1000000)⟩⟩, .regular ⟨.polynomial 4,[47, 33, 45, 35, 6],⟨areaIndex (1,2,3),true,(96931/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 31, 34, 32, 9],⟨areaIndex (2,8,9),true,(26207/250000)⟩⟩, .regular ⟨.polynomial 6,[34, 0, 32, 31, 4],⟨areaIndex (2,7,9),true,(59751/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 29, 44, 38, 15],⟨areaIndex (2,3,8),true,(22659/100000)⟩⟩, .regular ⟨.polynomial 8,[51, 22, 42, 35, 10],⟨areaIndex (1,4,8),true,(128377/500000)⟩⟩,
   .regular ⟨.polynomial 9,[40, 23, 36, 30, 11],⟨areaIndex (3,4,8),true,(112037/1000000)⟩⟩, .regular ⟨.polynomial 10,[43, 3, 42, 35, 10],⟨areaIndex (1,2,7),true,(47547/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(47547/500000)⟩, ⟨areaIndex (3,4,8),true,(112037/1000000)⟩, ⟨areaIndex (1,4,8),true,(128377/500000)⟩,
   ⟨areaIndex (2,3,8),true,(22659/100000)⟩, ⟨areaIndex (2,7,9),true,(59751/500000)⟩, ⟨areaIndex (2,8,9),true,(26207/250000)⟩,
   ⟨areaIndex (1,2,3),true,(96931/1000000)⟩, ⟨areaIndex (0,2,5),true,(102853/1000000)⟩, ⟨areaIndex (2,8,9),false,(435671/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(621671/1000000)⟩, ⟨areaIndex (2,3,8),false,(61401/125000)⟩, ⟨areaIndex (7,8,9),false,(207821/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[1, 7, 38, 60, 3, 57, 15],⟨areaIndex (0,5,8),true,(63969/500000)⟩⟩, .regular ⟨.polynomial 12,[39, 48, 26, 7, 38, 49, 20],⟨areaIndex (2,8,9),true,(255603/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[10, 21, 40, 49, 27, 8, 39],⟨areaIndex (1,3,8),false,(1597/3125)⟩⟩, .regular ⟨.polynomial 13,[45, 47, 4, 3, 41, 52, 13],⟨areaIndex (1,4,7),true,(102953/500000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 4, 41, 53, 44, 0, 19],⟨areaIndex (1,7,9),true,(107199/1000000)⟩⟩, .regular ⟨.polynomial 15,[34, 67, 60, 47, 63, 44, 18],⟨areaIndex (0,3,7),true,(117129/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 43, 34, 68, 64, 44, 21],⟨areaIndex (0,8,9),true,(4051/31250)⟩⟩, .regular ⟨.polynomial 17,[69, 38, 45, 67, 68, 41, 21],⟨areaIndex (0,4,8),true,(130541/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 33, 56, 45, 61, 40, 25],⟨areaIndex (2,3,8),true,(255603/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 45, 46, 39, 49, 35, 24],⟨areaIndex (7,8,9),true,(94809/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[73, 65, 5],⟨areaIndex (0,1,9),true,(293199/1000000)⟩⟩, .regular ⟨.polynomial 21,[70, 10, 42],⟨areaIndex (0,3,5),true,(156969/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(156969/500000)⟩, ⟨areaIndex (0,1,9),true,(293199/1000000)⟩, ⟨areaIndex (7,8,9),true,(94809/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(255603/1000000)⟩, ⟨areaIndex (0,4,8),true,(130541/1000000)⟩, ⟨areaIndex (0,8,9),true,(4051/31250)⟩,
   ⟨areaIndex (0,3,7),true,(117129/1000000)⟩, ⟨areaIndex (1,7,9),true,(107199/1000000)⟩, ⟨areaIndex (1,4,7),true,(102953/500000)⟩,
   ⟨areaIndex (1,3,8),false,(1597/3125)⟩, ⟨areaIndex (2,8,9),true,(255603/1000000)⟩, ⟨areaIndex (0,5,8),true,(63969/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[4, 5, 37],⟨areaIndex (0,4,9),true,(353173/1000000)⟩⟩, .regular ⟨.polynomial 23,[13, 57, 49],⟨areaIndex (1,2,8),true,(140547/500000)⟩⟩,
   .regular ⟨.polynomial 24,[58, 9, 4],⟨areaIndex (1,8,9),true,(9219/31250)⟩⟩, .regular ⟨.polynomial 25,[28, 13, 40],⟨areaIndex (2,4,8),false,(114767/250000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 41, 6],⟨areaIndex (4,7,9),true,(280809/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [3, 1] ⟨areaIndex (1,2,4),true,(154953/1000000)⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [4, 15] ⟨areaIndex (1,2,3),true,(140673/1000000)⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(140673/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[44, 16, 76, 84, 80, 69, 49],⟨areaIndex (3,7,8),true,(119181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[42, 23, 14, 81, 77, 51, 5],⟨areaIndex (7,8,9),true,(14197/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[42, 24, 25, 71, 75, 63, 60],⟨areaIndex (2,8,9),true,(17531/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(17531/62500)⟩, ⟨areaIndex (7,8,9),true,(14197/125000)⟩, ⟨areaIndex (3,7,8),true,(119181/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(140673/1000000)⟩, ⟨areaIndex (1,2,3),true,(140673/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(154953/1000000)⟩, ⟨areaIndex (4,7,9),true,(280809/1000000)⟩, ⟨areaIndex (2,4,8),false,(114767/250000)⟩,
   ⟨areaIndex (1,8,9),true,(9219/31250)⟩, ⟨areaIndex (1,2,8),true,(140547/500000)⟩, ⟨areaIndex (0,4,9),true,(353173/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[41, 49, 9, 26, 6, 37],⟨areaIndex (2,4,8),false,(441137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[40, 26, 63, 16, 32, 13, 82],⟨areaIndex (0,5,8),true,(20711/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[41, 27, 64, 17, 6, 76, 72],⟨areaIndex (1,5,8),true,(150191/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[2, 53, 63, 66, 89, 88],⟨areaIndex (0,2,7),true,(53677/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[3, 54, 64, 67, 70, 19],⟨areaIndex (2,3,7),true,(100097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[4, 55, 65, 68, 66, 5],⟨areaIndex (2,7,9),true,(102721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[43, 13, 0, 69, 96, 95, 19],⟨areaIndex (0,1,7),true,(119281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[44, 56, 7, 69, 53, 52],⟨areaIndex (0,2,8),false,(42323/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[45, 57, 8, 70, 94, 19],⟨areaIndex (0,4,8),true,(37127/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[46, 58, 9, 71, 14, 52, 80],⟨areaIndex (1,3,8),false,(434079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[47, 59, 10, 72, 86, 51],⟨areaIndex (1,8,9),false,(94339/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[48, 60, 11, 73, 50, 75],⟨areaIndex (2,3,8),false,(433503/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(433503/1000000)⟩, ⟨areaIndex (1,8,9),false,(94339/200000)⟩, ⟨areaIndex (1,3,8),false,(434079/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(37127/250000)⟩, ⟨areaIndex (0,2,8),false,(42323/62500)⟩, ⟨areaIndex (0,1,7),true,(119281/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(102721/500000)⟩, ⟨areaIndex (2,3,7),true,(100097/500000)⟩, ⟨areaIndex (0,2,7),true,(53677/500000)⟩,
   ⟨areaIndex (1,5,8),true,(150191/500000)⟩, ⟨areaIndex (0,5,8),true,(20711/125000)⟩, ⟨areaIndex (2,4,8),false,(441137/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[49, 61, 12, 74, 49],⟨areaIndex (2,4,8),false,(17367/40000)⟩⟩, .regular ⟨.polynomial 31,[73, 15],⟨areaIndex (2,3,4),true,(719031/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[74, 16],⟨areaIndex (2,3,5),true,(719031/1000000)⟩⟩, .regular ⟨.polynomial 0,[75, 16],⟨areaIndex (2,4,9),true,(356713/500000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 95, 35],⟨areaIndex (0,1,9),true,(7987/25000)⟩⟩, .regular ⟨.polynomial 34,[13, 35, 12],⟨areaIndex (0,2,3),true,(424677/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 97, 12],⟨areaIndex (0,2,9),true,(101449/250000)⟩⟩, .regular ⟨.polynomial 36,[102, 17, 74],⟨areaIndex (0,3,5),true,(43961/125000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 37, 69],⟨areaIndex (0,4,9),true,(18557/50000)⟩⟩, .regular ⟨.polynomial 38,[94, 89, 23],⟨areaIndex (1,3,8),true,(305181/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[85, 22, 6, 82, 9],⟨areaIndex (2,7,9),true,(212897/1000000)⟩⟩, .regular ⟨.polynomial 7,[28, 48, 1, 9, 66],⟨areaIndex (2,3,8),true,(16437/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(16437/62500)⟩, ⟨areaIndex (2,7,9),true,(212897/1000000)⟩, ⟨areaIndex (1,3,8),true,(305181/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(18557/50000)⟩, ⟨areaIndex (0,3,5),true,(43961/125000)⟩, ⟨areaIndex (0,2,9),true,(101449/250000)⟩,
   ⟨areaIndex (0,2,3),true,(424677/1000000)⟩, ⟨areaIndex (0,1,9),true,(7987/25000)⟩, ⟨areaIndex (2,4,9),true,(356713/500000)⟩,
   ⟨areaIndex (2,3,5),true,(719031/1000000)⟩, ⟨areaIndex (2,3,4),true,(719031/1000000)⟩, ⟨areaIndex (2,4,8),false,(17367/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[29, 76, 2, 88, 12],⟨areaIndex (1,3,9),true,(95649/1000000)⟩⟩, .regular ⟨.polynomial 9,[11, 74, 87, 81, 62],⟨areaIndex (3,4,8),true,(114919/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 11, 6, 30, 68],⟨areaIndex (0,2,5),true,(117497/1000000)⟩⟩, .regular ⟨.polynomial 10,[95, 4, 46, 87, 62],⟨areaIndex (1,2,7),true,(143243/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 2, 6, 90, 16],⟨areaIndex (1,4,8),true,(270929/1000000)⟩⟩, .regular ⟨.polynomial 42,[5, 78, 91, 81, 61],⟨areaIndex (3,4,8),true,(23139/200000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 82, 47, 94, 62],⟨areaIndex (0,3,9),true,(57147/500000)⟩⟩, .regular ⟨.polynomial 44,[94, 48, 91, 10, 93, 110, 76],⟨areaIndex (4,7,8),true,(104493/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[94, 7, 81, 37, 16, 10, 75],⟨areaIndex (2,8,9),true,(71981/250000)⟩⟩, .regular ⟨.polynomial 13,[19, 101, 3, 5, 95, 106, 21],⟨areaIndex (1,4,7),true,(126169/500000)⟩⟩,
   .regular ⟨.polynomial 14,[90, 6, 18, 107, 98, 0, 73],⟨areaIndex (1,7,9),true,(119481/1000000)⟩⟩, .regular ⟨.polynomial 16,[118, 19, 87, 121, 4, 97, 74],⟨areaIndex (0,8,9),true,(8663/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(8663/62500)⟩, ⟨areaIndex (1,7,9),true,(119481/1000000)⟩, ⟨areaIndex (1,4,7),true,(126169/500000)⟩,
   ⟨areaIndex (2,8,9),true,(71981/250000)⟩, ⟨areaIndex (4,7,8),true,(104493/1000000)⟩, ⟨areaIndex (0,3,9),true,(57147/500000)⟩,
   ⟨areaIndex (3,4,8),true,(23139/200000)⟩, ⟨areaIndex (1,4,8),true,(270929/1000000)⟩, ⟨areaIndex (1,2,7),true,(143243/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(117497/1000000)⟩, ⟨areaIndex (3,4,8),true,(114919/1000000)⟩, ⟨areaIndex (1,3,9),true,(95649/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[125, 13, 15, 8, 19, 99, 77],⟨areaIndex (0,2,7),true,(117831/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 88, 17, 99, 10, 7, 40],⟨areaIndex (0,4,8),true,(83357/500000)⟩⟩,
   .regular ⟨.polynomial 18,[43, 87, 16, 22, 48, 94, 79],⟨areaIndex (2,3,8),true,(71829/250000)⟩⟩, .regular ⟨.polynomial 19,[95, 99, 23, 41, 103, 7, 78],⟨areaIndex (7,8,9),true,(59889/500000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 119, 5],⟨areaIndex (0,1,9),true,(165881/500000)⟩⟩, .regular ⟨.polynomial 47,[4, 121, 101],⟨areaIndex (0,2,8),true,(303831/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[4, 6, 91],⟨areaIndex (0,4,9),true,(199161/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 111, 103],⟨areaIndex (1,2,8),true,(329243/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 33, 11],⟨areaIndex (1,2,9),true,(2273/15625)⟩⟩, .regular ⟨.polynomial 49,[23, 42, 100],⟨areaIndex (1,3,5),true,(698563/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[114, 11, 6],⟨areaIndex (1,8,9),true,(332259/1000000)⟩⟩, .regular ⟨.polynomial 50,[110, 107, 15],⟨areaIndex (2,4,8),true,(290493/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(290493/1000000)⟩, ⟨areaIndex (1,8,9),true,(332259/1000000)⟩, ⟨areaIndex (1,3,5),true,(698563/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(2273/15625)⟩, ⟨areaIndex (1,2,8),true,(329243/1000000)⟩, ⟨areaIndex (0,4,9),true,(199161/500000)⟩,
   ⟨areaIndex (0,2,8),true,(303831/1000000)⟩, ⟨areaIndex (0,1,9),true,(165881/500000)⟩, ⟨areaIndex (7,8,9),true,(59889/500000)⟩,
   ⟨areaIndex (2,3,8),true,(71829/250000)⟩, ⟨areaIndex (0,4,8),true,(83357/500000)⟩, ⟨areaIndex (0,2,7),true,(117831/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[85, 15, 97],⟨areaIndex (2,4,8),false,(426747/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 86, 98],⟨areaIndex (2,8,9),false,(212089/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 99, 10],⟨areaIndex (4,7,9),true,(317271/1000000)⟩⟩, .support 27 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [7, 2] ⟨areaIndex (1,2,4),true,(95949/500000)⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 42] ⟨areaIndex (1,2,3),true,(94769/500000)⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(94769/500000)⟩⟩,
   .regular ⟨.polynomial 30,[39],⟨areaIndex (3,4,5),false,(280969/1000000)⟩⟩, .regular ⟨.polynomial 51,[41],⟨areaIndex (2,4,5),false,(280969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[103, 21, 135, 49, 139, 34, 108],⟨areaIndex (3,7,8),true,(61433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[49, 117, 137, 20, 26, 121, 109],⟨areaIndex (3,7,9),true,(23981/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[101, 28, 29, 36, 13, 122, 42],⟨areaIndex (2,8,9),true,(77877/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[100, 108, 12, 30, 100],⟨areaIndex (1,4,8),false,(234523/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(234523/500000)⟩, ⟨areaIndex (2,8,9),true,(77877/250000)⟩, ⟨areaIndex (3,7,9),true,(23981/250000)⟩,
   ⟨areaIndex (3,7,8),true,(61433/500000)⟩, ⟨areaIndex (2,4,5),false,(280969/1000000)⟩, ⟨areaIndex (3,4,5),false,(280969/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(94769/500000)⟩, ⟨areaIndex (1,2,3),true,(94769/500000)⟩, ⟨areaIndex (1,2,4),true,(95949/500000)⟩,
   ⟨areaIndex (4,7,9),true,(317271/1000000)⟩, ⟨areaIndex (2,8,9),false,(212089/500000)⟩, ⟨areaIndex (2,4,8),false,(426747/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[101, 109, 13, 31, 8, 97],⟨areaIndex (2,4,8),false,(403653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[100, 31, 13, 22, 34, 41, 142],⟨areaIndex (0,5,8),true,(91669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[101, 32, 14, 23, 8, 16, 132],⟨areaIndex (1,5,8),true,(9889/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,4,5, true⟩,[102, 33, 15, 24, 7, 8],⟨areaIndex (4,5,8),false,(3749/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[3, 32, 124, 127, 150, 22],⟨areaIndex (0,2,7),true,(30761/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[4, 33, 125, 128, 49, 6],⟨areaIndex (2,7,9),true,(11807/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,4,5, true⟩,[5, 34, 126, 129, 10, 2],⟨areaIndex (4,5,7),false,(194689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[6, 35, 127, 130, 17, 116],⟨areaIndex (7,8,9),false,(103647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[105, 17, 2, 131, 158, 157, 27],⟨areaIndex (0,1,7),true,(31051/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[106, 118, 10, 21, 159, 158, 28],⟨areaIndex (0,1,8),true,(183771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,2, true⟩,[107, 119, 11, 22, 116, 115],⟨areaIndex (0,2,8),false,(42219/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,4, true⟩,[108, 120, 12, 23, 157, 28],⟨areaIndex (0,4,8),true,(42443/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(42443/250000)⟩, ⟨areaIndex (0,2,8),false,(42219/62500)⟩, ⟨areaIndex (0,1,8),true,(183771/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(31051/250000)⟩, ⟨areaIndex (7,8,9),false,(103647/500000)⟩, ⟨areaIndex (4,5,7),false,(194689/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(11807/50000)⟩, ⟨areaIndex (0,2,7),true,(30761/250000)⟩, ⟨areaIndex (4,5,8),false,(3749/20000)⟩,
   ⟨areaIndex (1,5,8),true,(9889/31250)⟩, ⟨areaIndex (0,5,8),true,(91669/500000)⟩, ⟨areaIndex (2,4,8),false,(403653/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[109, 121, 13, 24, 19, 115, 47],⟨areaIndex (1,3,8),false,(413451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[110, 122, 14, 25, 28, 114],⟨areaIndex (1,8,9),false,(452927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[111, 123, 15, 26, 113, 138],⟨areaIndex (2,3,8),false,(52487/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[112, 124, 16, 27, 112],⟨areaIndex (2,4,8),false,(403163/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[136, 19],⟨areaIndex (2,3,4),true,(180679/250000)⟩⟩, .regular ⟨.polynomial 32,[137, 20],⟨areaIndex (2,3,5),true,(180679/250000)⟩⟩,
   .regular ⟨.polynomial 0,[138, 38],⟨areaIndex (2,4,9),true,(179907/250000)⟩⟩, .regular ⟨.polynomial 33,[10, 158, 44],⟨areaIndex (0,1,9),true,(67337/200000)⟩⟩,
   .regular ⟨.polynomial 35,[15, 159, 14],⟨areaIndex (0,2,9),true,(56523/125000)⟩⟩, .regular ⟨.polynomial 36,[164, 19, 136],⟨areaIndex (0,3,5),true,(184669/500000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 46, 131],⟨areaIndex (0,4,9),true,(20069/50000)⟩⟩, .regular ⟨.polynomial 52,[61, 20, 138],⟨areaIndex (1,3,5),true,(714629/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(714629/1000000)⟩, ⟨areaIndex (0,4,9),true,(20069/50000)⟩, ⟨areaIndex (0,3,5),true,(184669/500000)⟩,
   ⟨areaIndex (0,2,9),true,(56523/125000)⟩, ⟨areaIndex (0,1,9),true,(67337/200000)⟩, ⟨areaIndex (2,4,9),true,(179907/250000)⟩,
   ⟨areaIndex (2,3,5),true,(180679/250000)⟩, ⟨areaIndex (2,3,4),true,(180679/250000)⟩, ⟨areaIndex (2,4,8),false,(403163/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(52487/125000)⟩, ⟨areaIndex (1,8,9),false,(452927/1000000)⟩, ⟨areaIndex (1,3,8),false,(413451/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[157, 152, 27],⟨areaIndex (1,3,8),true,(154433/500000)⟩⟩, .regular ⟨.polynomial 53,[9, 145, 53],⟨areaIndex (2,4,7),false,(20567/100000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 146, 47, 149, 10],⟨areaIndex (2,3,7),true,(23299/100000)⟩⟩, .regular ⟨.polynomial 6,[150, 28, 8, 147, 11],⟨areaIndex (2,7,9),true,(118929/500000)⟩⟩,
   .regular ⟨.polynomial 39,[35, 140, 3, 152, 13],⟨areaIndex (1,3,9),true,(27597/250000)⟩⟩, .regular ⟨.polynomial 9,[12, 138, 41, 145, 126],⟨areaIndex (3,4,8),true,(58333/500000)⟩⟩,
   .regular ⟨.polynomial 40,[178, 12, 8, 36, 132],⟨areaIndex (0,2,5),true,(69289/500000)⟩⟩, .regular ⟨.polynomial 10,[159, 3, 56, 151, 23],⟨areaIndex (1,2,7),true,(32063/200000)⟩⟩,
   .regular ⟨.polynomial 41,[48, 2, 7, 44, 17],⟨areaIndex (1,4,8),true,(152579/500000)⟩⟩, .regular ⟨.polynomial 55,[8, 142, 0, 145, 19],⟨areaIndex (3,4,8),true,(63039/500000)⟩⟩,
   .regular ⟨.polynomial 56,[46, 37, 154, 0, 19],⟨areaIndex (4,7,8),true,(4517/40000)⟩⟩, .regular ⟨.polynomial 42,[56, 144, 47, 147, 45],⟨areaIndex (3,4,8),true,(126683/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(126683/1000000)⟩, ⟨areaIndex (4,7,8),true,(4517/40000)⟩, ⟨areaIndex (3,4,8),true,(63039/500000)⟩,
   ⟨areaIndex (1,4,8),true,(152579/500000)⟩, ⟨areaIndex (1,2,7),true,(32063/200000)⟩, ⟨areaIndex (0,2,5),true,(69289/500000)⟩,
   ⟨areaIndex (3,4,8),true,(58333/500000)⟩, ⟨areaIndex (1,3,9),true,(27597/250000)⟩, ⟨areaIndex (2,7,9),true,(118929/500000)⟩,
   ⟨areaIndex (2,3,7),true,(23299/100000)⟩, ⟨areaIndex (2,4,7),false,(20567/100000)⟩, ⟨areaIndex (1,3,8),true,(154433/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 43,[15, 148, 60, 160, 46],⟨areaIndex (0,3,9),true,(129529/1000000)⟩⟩, .regular ⟨.polynomial 57,[149, 5, 38, 170, 161, 165, 22],⟨areaIndex (1,7,9),true,(62549/500000)⟩⟩,
   .regular ⟨.polynomial 58,[50, 0, 147, 6, 19, 166, 48],⟨areaIndex (1,4,7),true,(278597/1000000)⟩⟩, .regular ⟨.polynomial 59,[41, 29, 178, 14, 2, 167, 25],⟨areaIndex (0,3,7),true,(16117/125000)⟩⟩,
   .regular ⟨.polynomial 45,[189, 12, 17, 8, 20, 163, 141],⟨areaIndex (0,2,7),true,(33769/250000)⟩⟩, .regular ⟨.polynomial 60,[159, 9, 171, 14, 17, 164, 144],⟨areaIndex (2,5,7),true,(59261/500000)⟩⟩,
   .regular ⟨.polynomial 61,[177, 162, 6, 10, 17, 165, 42],⟨areaIndex (2,3,7),true,(122433/500000)⟩⟩, .regular ⟨.polynomial 18,[50, 152, 18, 24, 59, 159, 144],⟨areaIndex (2,3,8),true,(151243/500000)⟩⟩,
   .regular ⟨.polynomial 62,[193, 64, 21, 172, 24, 9, 145],⟨areaIndex (0,7,8),true,(98409/1000000)⟩⟩, .regular ⟨.polynomial 19,[161, 165, 26, 48, 169, 10, 144],⟨areaIndex (7,8,9),true,(24923/200000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 185, 8],⟨areaIndex (0,1,9),true,(171151/500000)⟩⟩, .regular ⟨.polynomial 63,[6, 7, 4],⟨areaIndex (0,2,3),true,(254439/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(254439/500000)⟩, ⟨areaIndex (0,1,9),true,(171151/500000)⟩, ⟨areaIndex (7,8,9),true,(24923/200000)⟩,
   ⟨areaIndex (0,7,8),true,(98409/1000000)⟩, ⟨areaIndex (2,3,8),true,(151243/500000)⟩, ⟨areaIndex (2,3,7),true,(122433/500000)⟩,
   ⟨areaIndex (2,5,7),true,(59261/500000)⟩, ⟨areaIndex (0,2,7),true,(33769/250000)⟩, ⟨areaIndex (0,3,7),true,(16117/125000)⟩,
   ⟨areaIndex (1,4,7),true,(278597/1000000)⟩, ⟨areaIndex (1,7,9),true,(62549/500000)⟩, ⟨areaIndex (0,3,9),true,(129529/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[7, 3, 168],⟨areaIndex (0,2,8),true,(65297/200000)⟩⟩, .regular ⟨.polynomial 64,[65, 36, 5],⟨areaIndex (1,2,3),true,(109139/500000)⟩⟩,
   .regular ⟨.polynomial 65,[18, 11, 24],⟨areaIndex (1,2,4),true,(116621/500000)⟩⟩, .regular ⟨.polynomial 23,[19, 179, 171],⟨areaIndex (1,2,8),true,(69263/200000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 38, 53],⟨areaIndex (1,2,9),true,(6403/31250)⟩⟩, .regular ⟨.polynomial 66,[28, 20, 17],⟨areaIndex (1,3,4),true,(740707/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[182, 16, 8],⟨areaIndex (1,8,9),true,(342713/1000000)⟩⟩, .regular ⟨.polynomial 50,[178, 175, 20],⟨areaIndex (2,4,8),true,(11957/40000)⟩⟩,
   .regular ⟨.polynomial 67,[179, 153, 28],⟨areaIndex (4,7,9),false,(476813/1000000)⟩⟩, .regular ⟨.polynomial 25,[1, 154, 166],⟨areaIndex (2,8,9),false,(207873/500000)⟩⟩,
   .regular ⟨.polynomial 26,[23, 167, 12],⟨areaIndex (4,7,9),true,(16527/50000)⟩⟩, .support 68 ⟨areaIndex (4,5,9), areaIndex (4,7,9), areaIndex (4,5,7), (1023/1000)⟩ [52, 2] ⟨areaIndex (4,5,9),false,(7293/20000)⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(7293/20000)⟩, ⟨areaIndex (4,7,9),true,(16527/50000)⟩, ⟨areaIndex (2,8,9),false,(207873/500000)⟩,
   ⟨areaIndex (4,7,9),false,(476813/1000000)⟩, ⟨areaIndex (2,4,8),true,(11957/40000)⟩, ⟨areaIndex (1,8,9),true,(342713/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(740707/1000000)⟩, ⟨areaIndex (1,2,9),true,(6403/31250)⟩, ⟨areaIndex (1,2,8),true,(69263/200000)⟩,
   ⟨areaIndex (1,2,4),true,(116621/500000)⟩, ⟨areaIndex (1,2,3),true,(109139/500000)⟩, ⟨areaIndex (0,2,8),true,(65297/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.support 69 ⟨areaIndex (4,7,9), areaIndex (4,5,9), areaIndex (5,7,9), (1023/1000)⟩ [1, 0] ⟨areaIndex (5,7,9),true,(106359/500000)⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (1,2,5),true,(109139/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[169, 24, 201, 53, 205, 37, 174],⟨areaIndex (3,7,8),true,(24677/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[52, 183, 18, 22, 26, 187, 175],⟨areaIndex (3,7,9),true,(98029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[167, 28, 31, 39, 11, 188, 45],⟨areaIndex (2,8,9),true,(325269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[166, 174, 10, 32, 166],⟨areaIndex (1,4,8),false,(14331/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[167, 175, 11, 33, 15, 163],⟨areaIndex (2,4,8),false,(48739/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[166, 31, 11, 23, 36, 45, 208],⟨areaIndex (0,5,8),true,(195383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,5, true⟩,[167, 32, 12, 24, 131, 186],⟨areaIndex (3,5,8),false,(242489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[2, 34, 189, 192, 50, 4],⟨areaIndex (2,7,9),true,(249223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[3, 35, 190, 193, 133, 188, 1],⟨areaIndex (3,5,7),false,(509989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[4, 36, 191, 194, 13, 180],⟨areaIndex (7,8,9),false,(195241/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(195241/1000000)⟩, ⟨areaIndex (3,5,7),false,(509989/1000000)⟩, ⟨areaIndex (2,7,9),true,(249223/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(242489/1000000)⟩, ⟨areaIndex (0,5,8),true,(195383/1000000)⟩, ⟨areaIndex (2,4,8),false,(48739/125000)⟩,
   ⟨areaIndex (1,4,8),false,(14331/31250)⟩, ⟨areaIndex (2,8,9),true,(325269/1000000)⟩, ⟨areaIndex (3,7,9),true,(98029/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(24677/200000)⟩, ⟨areaIndex (1,2,5),true,(109139/500000)⟩, ⟨areaIndex (5,7,9),true,(106359/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,0,1, false⟩,[169, 181, 7, 16, 222, 221, 25],⟨areaIndex (0,1,8),true,(190381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[170, 182, 8, 17, 23, 176, 44],⟨areaIndex (1,3,8),false,(24647/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[171, 183, 9, 18, 21, 175],⟨areaIndex (1,8,9),false,(109187/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[172, 184, 10, 19, 174, 199],⟨areaIndex (2,3,8),false,(204957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[173, 185, 11, 20, 173],⟨areaIndex (2,4,8),false,(194701/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[173, 16, 7, 35, 227, 225, 30],⟨areaIndex (0,1,7),true,(2527/20000)⟩⟩,
   .regular ⟨.polynomial 32,[198, 15],⟨areaIndex (2,3,5),true,(144647/200000)⟩⟩, .regular ⟨.polynomial 0,[199, 33],⟨areaIndex (2,4,9),true,(144893/200000)⟩⟩,
   .regular ⟨.polynomial 33,[2, 219, 42],⟨areaIndex (0,1,9),true,(5382/15625)⟩⟩, .regular ⟨.polynomial 35,[40, 220, 11],⟨areaIndex (0,2,9),true,(477299/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[225, 14, 197],⟨areaIndex (0,3,5),true,(381383/1000000)⟩⟩, .regular ⟨.polynomial 38,[216, 211, 20],⟨areaIndex (1,3,8),true,(61877/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(61877/200000)⟩, ⟨areaIndex (0,3,5),true,(381383/1000000)⟩, ⟨areaIndex (0,2,9),true,(477299/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(5382/15625)⟩, ⟨areaIndex (2,4,9),true,(144893/200000)⟩, ⟨areaIndex (2,3,5),true,(144647/200000)⟩,
   ⟨areaIndex (0,1,7),true,(2527/20000)⟩, ⟨areaIndex (2,4,8),false,(194701/500000)⟩, ⟨areaIndex (2,3,8),false,(204957/500000)⟩,
   ⟨areaIndex (1,8,9),false,(109187/250000)⟩, ⟨areaIndex (1,3,8),false,(24647/62500)⟩, ⟨areaIndex (0,1,8),true,(190381/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[10, 212, 21],⟨areaIndex (1,3,7),false,(177967/1000000)⟩⟩, .regular ⟨.polynomial 53,[8, 205, 50],⟨areaIndex (2,4,7),false,(183477/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[50, 23, 51],⟨areaIndex (3,4,7),true,(362993/1000000)⟩⟩, .regular ⟨.polynomial 71,[14, 49, 6, 215, 12],⟨areaIndex (0,1,7),true,(31969/250000)⟩⟩,
   .regular ⟨.polynomial 72,[36, 59, 35, 4, 13],⟨areaIndex (1,2,3),true,(9307/40000)⟩⟩, .regular ⟨.polynomial 6,[212, 24, 9, 209, 12],⟨areaIndex (2,7,9),true,(50141/200000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 202, 6, 214, 14],⟨areaIndex (1,3,9),true,(6149/50000)⟩⟩, .regular ⟨.polynomial 40,[239, 12, 8, 29, 193],⟨areaIndex (0,2,5),true,(76001/500000)⟩⟩,
   .regular ⟨.polynomial 10,[220, 2, 54, 212, 20],⟨areaIndex (1,2,7),true,(179007/1000000)⟩⟩, .regular ⟨.polynomial 73,[44, 205, 236, 28, 17],⟨areaIndex (0,8,9),true,(147867/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[42, 58, 10, 38, 18],⟨areaIndex (1,4,8),true,(332643/1000000)⟩⟩, .regular ⟨.polynomial 55,[11, 204, 0, 207, 20],⟨areaIndex (3,4,8),true,(136711/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(136711/1000000)⟩, ⟨areaIndex (1,4,8),true,(332643/1000000)⟩, ⟨areaIndex (0,8,9),true,(147867/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(179007/1000000)⟩, ⟨areaIndex (0,2,5),true,(76001/500000)⟩, ⟨areaIndex (1,3,9),true,(6149/50000)⟩,
   ⟨areaIndex (2,7,9),true,(50141/200000)⟩, ⟨areaIndex (1,2,3),true,(9307/40000)⟩, ⟨areaIndex (0,1,7),true,(31969/250000)⟩,
   ⟨areaIndex (3,4,7),true,(362993/1000000)⟩, ⟨areaIndex (2,4,7),false,(183477/1000000)⟩, ⟨areaIndex (1,3,7),false,(177967/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 56,[40, 33, 216, 0, 20],⟨areaIndex (4,7,8),true,(120993/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 209, 3, 221, 39],⟨areaIndex (0,3,9),true,(69923/500000)⟩⟩,
   .regular ⟨.polynomial 57,[210, 5, 33, 231, 222, 226, 22],⟨areaIndex (1,7,9),true,(33877/250000)⟩⟩, .regular ⟨.polynomial 58,[43, 0, 208, 6, 19, 227, 41],⟨areaIndex (1,4,7),true,(74883/250000)⟩⟩,
   .regular ⟨.polynomial 59,[36, 27, 239, 16, 2, 228, 25],⟨areaIndex (0,3,7),true,(138389/1000000)⟩⟩, .regular ⟨.polynomial 16,[244, 21, 213, 247, 3, 45, 200],⟨areaIndex (0,8,9),true,(37821/250000)⟩⟩,
   .regular ⟨.polynomial 61,[48, 222, 6, 9, 18, 225, 36],⟨areaIndex (2,3,7),true,(66579/250000)⟩⟩, .regular ⟨.polynomial 74,[233, 2, 244, 236, 251, 16, 32],⟨areaIndex (0,1,4),true,(55917/500000)⟩⟩,
   .regular ⟨.polynomial 46,[56, 215, 21, 48, 12, 8, 167],⟨areaIndex (0,4,8),true,(200783/1000000)⟩⟩, .regular ⟨.polynomial 19,[221, 225, 25, 42, 229, 8, 204],⟨areaIndex (7,8,9),true,(7913/62500)⟩⟩,
   .regular ⟨.polynomial 20,[18, 245, 7],⟨areaIndex (0,1,9),true,(11137/31250)⟩⟩, .regular ⟨.polynomial 22,[2, 5, 216],⟨areaIndex (0,4,9),true,(445067/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(445067/1000000)⟩, ⟨areaIndex (0,1,9),true,(11137/31250)⟩, ⟨areaIndex (7,8,9),true,(7913/62500)⟩,
   ⟨areaIndex (0,4,8),true,(200783/1000000)⟩, ⟨areaIndex (0,1,4),true,(55917/500000)⟩, ⟨areaIndex (2,3,7),true,(66579/250000)⟩,
   ⟨areaIndex (0,8,9),true,(37821/250000)⟩, ⟨areaIndex (0,3,7),true,(138389/1000000)⟩, ⟨areaIndex (1,4,7),true,(74883/250000)⟩,
   ⟨areaIndex (1,7,9),true,(33877/250000)⟩, ⟨areaIndex (0,3,9),true,(69923/500000)⟩, ⟨areaIndex (4,7,8),true,(120993/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 75,[15, 23, 5],⟨areaIndex (1,2,3),true,(66839/250000)⟩⟩, .regular ⟨.polynomial 65,[16, 9, 23],⟨areaIndex (1,2,4),true,(147531/500000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 238, 230],⟨areaIndex (1,2,8),true,(365007/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 36, 46],⟨areaIndex (1,2,9),true,(31691/125000)⟩⟩,
   .regular ⟨.polynomial 66,[28, 17, 16],⟨areaIndex (1,3,4),true,(778739/1000000)⟩⟩, .regular ⟨.polynomial 24,[241, 14, 7],⟨areaIndex (1,8,9),true,(88779/250000)⟩⟩,
   .regular ⟨.polynomial 50,[237, 234, 17],⟨areaIndex (2,4,8),true,(306993/1000000)⟩⟩, .regular ⟨.polynomial 25,[0, 212, 224],⟨areaIndex (2,8,9),false,(203839/500000)⟩⟩,
   .regular ⟨.polynomial 25,[1, 51, 225],⟨areaIndex (2,4,9),true,(362631/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 226, 11],⟨areaIndex (4,7,9),true,(340601/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[225, 19, 257, 30, 261, 34, 230],⟨areaIndex (3,7,8),true,(61729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[222, 23, 24, 35, 7, 243, 2],⟨areaIndex (2,8,9),true,(33627/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(33627/100000)⟩, ⟨areaIndex (3,7,8),true,(61729/500000)⟩, ⟨areaIndex (4,7,9),true,(340601/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(362631/500000)⟩, ⟨areaIndex (2,8,9),false,(203839/500000)⟩, ⟨areaIndex (2,4,8),true,(306993/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(88779/250000)⟩, ⟨areaIndex (1,3,4),true,(778739/1000000)⟩, ⟨areaIndex (1,2,9),true,(31691/125000)⟩,
   ⟨areaIndex (1,2,8),true,(365007/1000000)⟩, ⟨areaIndex (1,2,4),true,(147531/500000)⟩, ⟨areaIndex (1,2,3),true,(66839/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,1, false⟩,[221, 2, 21, 20, 16, 13],⟨areaIndex (0,1,7),true,(13631/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[222, 230, 7, 26, 222],⟨areaIndex (1,4,8),false,(446189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[223, 231, 8, 27, 12, 219],⟨areaIndex (2,4,8),false,(186141/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,4, false⟩,[0, 26, 243, 246, 0],⟨areaIndex (2,4,7),false,(158289/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[1, 27, 244, 247, 8, 233],⟨areaIndex (7,8,9),false,(90381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,3, true⟩,[222, 234, 5, 10, 16, 228, 34],⟨areaIndex (1,3,8),false,(186939/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[223, 235, 6, 11, 14, 227],⟨areaIndex (1,8,9),false,(84443/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[224, 236, 7, 12, 226, 251],⟨areaIndex (2,3,8),false,(200181/500000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 267, 29],⟨areaIndex (0,1,9),true,(182409/500000)⟩⟩, .regular ⟨.polynomial 38,[262, 257, 10],⟨areaIndex (1,3,8),true,(154729/500000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 258, 11],⟨areaIndex (1,3,7),false,(7871/50000)⟩⟩, .regular ⟨.polynomial 76,[36, 17, 240],⟨areaIndex (1,4,9),true,(780759/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(780759/1000000)⟩, ⟨areaIndex (1,3,7),false,(7871/50000)⟩, ⟨areaIndex (1,3,8),true,(154729/500000)⟩,
   ⟨areaIndex (0,1,9),true,(182409/500000)⟩, ⟨areaIndex (2,3,8),false,(200181/500000)⟩, ⟨areaIndex (1,8,9),false,(84443/200000)⟩,
   ⟨areaIndex (1,3,8),false,(186939/500000)⟩, ⟨areaIndex (7,8,9),false,(90381/500000)⟩, ⟨areaIndex (2,4,7),false,(158289/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(186141/500000)⟩, ⟨areaIndex (1,4,8),false,(446189/1000000)⟩, ⟨areaIndex (0,1,7),true,(13631/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 2,[17, 12, 241],⟨areaIndex (2,4,9),true,(736263/1000000)⟩⟩, .regular ⟨.polynomial 77,[281, 1, 4, 263, 233],⟨areaIndex (0,1,4),true,(1143/10000)⟩⟩,
   .regular ⟨.polynomial 6,[257, 14, 1, 254, 11],⟨areaIndex (2,7,9),true,(26793/100000)⟩⟩, .regular ⟨.polynomial 10,[263, 0, 36, 255, 10],⟨areaIndex (1,2,7),true,(51891/250000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 40, 6, 21, 8],⟨areaIndex (1,4,8),true,(361927/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 246, 0, 249, 10],⟨areaIndex (3,4,8),true,(147883/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[23, 19, 258, 0, 10],⟨areaIndex (4,7,8),true,(129017/1000000)⟩⟩, .regular ⟨.polynomial 57,[251, 3, 19, 272, 263, 267, 11],⟨areaIndex (1,7,9),true,(14793/100000)⟩⟩,
   .regular ⟨.polynomial 58,[25, 0, 249, 4, 7, 268, 24],⟨areaIndex (1,4,7),true,(163351/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 6, 33, 5, 12, 264, 242],⟨areaIndex (0,2,7),true,(175479/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[29, 262, 4, 6, 12, 265, 20],⟨areaIndex (2,3,7),true,(295609/1000000)⟩⟩, .regular ⟨.polynomial 78,[252, 7, 29, 266, 11, 263, 21],⟨areaIndex (2,7,9),true,(56003/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(56003/200000)⟩, ⟨areaIndex (2,3,7),true,(295609/1000000)⟩, ⟨areaIndex (0,2,7),true,(175479/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(163351/500000)⟩, ⟨areaIndex (1,7,9),true,(14793/100000)⟩, ⟨areaIndex (4,7,8),true,(129017/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(147883/1000000)⟩, ⟨areaIndex (1,4,8),true,(361927/1000000)⟩, ⟨areaIndex (1,2,7),true,(51891/250000)⟩,
   ⟨areaIndex (2,7,9),true,(26793/100000)⟩, ⟨areaIndex (0,1,4),true,(1143/10000)⟩, ⟨areaIndex (2,4,9),true,(736263/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 79,[34, 256, 11, 14, 32, 6, 245],⟨areaIndex (2,3,8),true,(327377/1000000)⟩⟩, .regular ⟨.polynomial 19,[261, 265, 12, 26, 269, 6, 244],⟨areaIndex (7,8,9),true,(129221/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 15, 3],⟨areaIndex (1,2,3),true,(345753/1000000)⟩⟩, .regular ⟨.polynomial 65,[11, 6, 23],⟨areaIndex (1,2,4),true,(375977/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 276, 268],⟨areaIndex (1,2,8),true,(98391/250000)⟩⟩, .regular ⟨.polynomial 48,[0, 22, 29],⟨areaIndex (1,2,9),true,(307619/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[20, 13, 12],⟨areaIndex (1,3,4),true,(204817/250000)⟩⟩, .regular ⟨.polynomial 24,[279, 11, 5],⟨areaIndex (1,8,9),true,(370151/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[7, 37, 14],⟨areaIndex (2,3,4),true,(782253/1000000)⟩⟩, .regular ⟨.polynomial 50,[276, 273, 14],⟨areaIndex (2,4,8),true,(315017/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[0, 251, 263],⟨areaIndex (2,8,9),false,(199827/500000)⟩⟩, .regular ⟨.polynomial 25,[1, 35, 264],⟨areaIndex (2,4,9),true,(744287/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(744287/1000000)⟩, ⟨areaIndex (2,8,9),false,(199827/500000)⟩, ⟨areaIndex (2,4,8),true,(315017/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(782253/1000000)⟩, ⟨areaIndex (1,8,9),true,(370151/1000000)⟩, ⟨areaIndex (1,3,4),true,(204817/250000)⟩,
   ⟨areaIndex (1,2,9),true,(307619/1000000)⟩, ⟨areaIndex (1,2,8),true,(98391/250000)⟩, ⟨areaIndex (1,2,4),true,(375977/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(345753/1000000)⟩, ⟨areaIndex (7,8,9),true,(129221/1000000)⟩, ⟨areaIndex (2,3,8),true,(327377/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[261, 12, 295, 14, 299, 11, 268],⟨areaIndex (3,7,8),true,(124407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[260, 19, 20, 27, 10, 4],⟨areaIndex (2,3,8),true,(163929/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[261, 20, 21, 28, 8, 282, 2],⟨areaIndex (2,8,9),true,(70771/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,4, false⟩,[260, 268, 7, 22, 260],⟨areaIndex (1,4,8),false,(215577/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,2,4, false⟩,[261, 269, 8, 23, 12, 257],⟨areaIndex (2,4,8),false,(350289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,4, true⟩,[260, 23, 7, 3, 13, 10],⟨areaIndex (1,4,8),true,(363393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[261, 24, 8, 4, 261],⟨areaIndex (2,3,8),false,(100077/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[2, 24, 283, 286, 0, 25],⟨areaIndex (3,7,8),false,(148487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,8,9, false⟩,[3, 25, 284, 287, 9, 273],⟨areaIndex (7,8,9),false,(162751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,1,9, true⟩,[262, 274, 6, 11, 15, 266],⟨areaIndex (1,8,9),false,(203551/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[263, 275, 7, 12, 265, 290],⟨areaIndex (2,3,8),false,(195431/500000)⟩⟩, .regular ⟨.polynomial 38,[300, 295, 10],⟨areaIndex (1,3,8),true,(310407/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(310407/1000000)⟩, ⟨areaIndex (2,3,8),false,(195431/500000)⟩, ⟨areaIndex (1,8,9),false,(203551/500000)⟩,
   ⟨areaIndex (7,8,9),false,(162751/1000000)⟩, ⟨areaIndex (3,7,8),false,(148487/1000000)⟩, ⟨areaIndex (2,3,8),false,(100077/250000)⟩,
   ⟨areaIndex (1,4,8),true,(363393/1000000)⟩, ⟨areaIndex (2,4,8),false,(350289/1000000)⟩, ⟨areaIndex (1,4,8),false,(215577/500000)⟩,
   ⟨areaIndex (2,8,9),true,(70771/200000)⟩, ⟨areaIndex (2,3,8),true,(163929/500000)⟩, ⟨areaIndex (3,7,8),true,(124407/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 76,[6, 16, 277],⟨areaIndex (1,4,9),true,(51659/62500)⟩⟩, .regular ⟨.polynomial 81,[3, 297, 23],⟨areaIndex (1,7,9),false,(184881/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[16, 11, 279],⟨areaIndex (2,4,9),true,(47617/62500)⟩⟩, .regular ⟨.polynomial 82,[274, 1, 304, 2, 30],⟨areaIndex (1,3,9),false,(135401/500000)⟩⟩,
   .regular ⟨.polynomial 6,[295, 13, 1, 292, 11],⟨areaIndex (2,7,9),true,(14811/50000)⟩⟩, .regular ⟨.polynomial 10,[301, 0, 33, 293, 8],⟨areaIndex (1,2,7),true,(126899/500000)⟩⟩,
   .regular ⟨.polynomial 41,[25, 36, 6, 20, 14],⟨areaIndex (2,3,8),true,(45223/125000)⟩⟩, .regular ⟨.polynomial 41,[15, 8, 7, 21, 37],⟨areaIndex (1,2,8),false,(23917/50000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 9, 8, 22, 27],⟨areaIndex (3,4,8),false,(89869/500000)⟩⟩, .regular ⟨.polynomial 83,[9, 297, 305, 2, 13],⟨areaIndex (1,2,8),true,(105251/250000)⟩⟩,
   .regular ⟨.polynomial 84,[0, 290, 10, 19, 11],⟨areaIndex (1,8,9),true,(381189/1000000)⟩⟩, .regular ⟨.polynomial 84,[1, 291, 11, 20, 13],⟨areaIndex (2,3,8),true,(365983/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(365983/1000000)⟩, ⟨areaIndex (1,8,9),true,(381189/1000000)⟩, ⟨areaIndex (1,2,8),true,(105251/250000)⟩,
   ⟨areaIndex (3,4,8),false,(89869/500000)⟩, ⟨areaIndex (1,2,8),false,(23917/50000)⟩, ⟨areaIndex (2,3,8),true,(45223/125000)⟩,
   ⟨areaIndex (1,2,7),true,(126899/500000)⟩, ⟨areaIndex (2,7,9),true,(14811/50000)⟩, ⟨areaIndex (1,3,9),false,(135401/500000)⟩,
   ⟨areaIndex (2,4,9),true,(47617/62500)⟩, ⟨areaIndex (1,7,9),false,(184881/1000000)⟩, ⟨areaIndex (1,4,9),true,(51659/62500)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 84,[14, 13, 2, 292, 12],⟨areaIndex (2,8,9),false,(96621/250000)⟩⟩, .regular ⟨.polynomial 85,[3, 290, 2, 27, 0],⟨areaIndex (1,4,8),true,(412007/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[4, 291, 3, 28, 22],⟨areaIndex (2,8,9),true,(369321/1000000)⟩⟩, .regular ⟨.polynomial 85,[23, 2, 5, 292, 29],⟨areaIndex (1,8,9),false,(404679/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[312, 1, 5, 304, 19],⟨areaIndex (1,2,8),true,(21443/50000)⟩⟩, .regular ⟨.polynomial 86,[313, 2, 6, 305, 9],⟨areaIndex (7,8,9),true,(29183/200000)⟩⟩,
   .regular ⟨.polynomial 55,[18, 295, 4, 298, 2],⟨areaIndex (3,4,8),true,(166019/1000000)⟩⟩, .regular ⟨.polynomial 87,[19, 1, 315, 299, 3],⟨areaIndex (3,7,8),true,(26659/200000)⟩⟩,
   .regular ⟨.polynomial 56,[34, 0, 308, 1, 21],⟨areaIndex (4,7,8),true,(146931/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 12, 35, 301, 9],⟨areaIndex (4,8,9),false,(54879/500000)⟩⟩,
   .regular ⟨.polynomial 88,[18, 9, 40, 302, 11],⟨areaIndex (2,3,9),false,(199513/1000000)⟩⟩, .regular ⟨.polynomial 89,[20, 303, 0, 1, 10],⟨areaIndex (3,4,9),true,(12667/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(12667/100000)⟩, ⟨areaIndex (2,3,9),false,(199513/1000000)⟩, ⟨areaIndex (4,8,9),false,(54879/500000)⟩,
   ⟨areaIndex (4,7,8),true,(146931/1000000)⟩, ⟨areaIndex (3,7,8),true,(26659/200000)⟩, ⟨areaIndex (3,4,8),true,(166019/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(29183/200000)⟩, ⟨areaIndex (1,2,8),true,(21443/50000)⟩, ⟨areaIndex (1,8,9),false,(404679/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(369321/1000000)⟩, ⟨areaIndex (1,4,8),true,(412007/1000000)⟩, ⟨areaIndex (2,8,9),false,(96621/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[304, 18, 9, 325, 316, 320, 25],⟨areaIndex (1,7,9),true,(17039/100000)⟩⟩, .regular ⟨.polynomial 58,[39, 0, 302, 19, 22, 321, 12],⟨areaIndex (1,4,7),true,(383283/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[2, 9, 23, 26, 318, 12, 293],⟨areaIndex (1,8,9),true,(47661/125000)⟩⟩, .regular ⟨.polynomial 78,[304, 21, 0, 318, 26, 315, 35],⟨areaIndex (2,7,9),true,(315273/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[7, 320, 8, 25, 9, 0, 15],⟨areaIndex (3,4,7),true,(108387/250000)⟩⟩, .regular ⟨.polynomial 92,[330, 3, 0],⟨areaIndex (1,3,4),true,(909831/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(909831/1000000)⟩, ⟨areaIndex (3,4,7),true,(108387/250000)⟩, ⟨areaIndex (2,7,9),true,(315273/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(47661/125000)⟩, ⟨areaIndex (1,4,7),true,(383283/1000000)⟩, ⟨areaIndex (1,7,9),true,(17039/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 301)
    (index := areaIndex (1,3,4)) (low := (909831/1000000))
    (high := (178861/200000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmpppStage0
