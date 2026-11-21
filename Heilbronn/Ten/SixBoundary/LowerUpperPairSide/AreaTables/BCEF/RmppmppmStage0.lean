module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmppmppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmppmStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (2,4,8) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,4,9),false,(807670561091/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(239768233/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(863207567/1000000000)⟩, ⟨areaIndex (1,4,9),false,(178861/200000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(166795620891/250000000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩,
   ⟨areaIndex (0,1,9),false,(660703420211/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(292259/1000000)⟩, ⟨areaIndex (0,1,3),false,(354622212631/500000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(21139/200000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(707741/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(147817/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(122079797883/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(145377787369/500000000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(115112251629/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (166795620891/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (354622212631/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (147817/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (122079797883/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (145377787369/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms1 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause1 : Clause := [(terms1.index facts).getD []]

theorem clause1_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause1).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms1 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms1,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation2 : Relation := .fan (1,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,4) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 7 2 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 2 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 3 5 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 1 3 4 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 7 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 5 0 2 4 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 7 9 0 1 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 7 9 0 1 3 5

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 8 9 1 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,3,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,4,8,9)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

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

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation33 : Relation := .fan (0,2,3) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,3,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,4,8) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (2,4,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (3,4,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (3,5,9) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨7,1,2,3,8⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 5 2 3 4 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 1 3 4 5 8 9

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 7 2 3 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 4 0 3 7 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 4 1 3 5 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 3 5 1 2 4 8

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 4 8 0 2 3 5

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (0,2,7,8)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,2,7,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,4,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-1),[(1,2,8),(2,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation63 : Relation := .fan (0,1,3) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,3,4) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,8) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (2,5,9) 7

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 7 2 3 5 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 7 2 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,1,3,4)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .fan (2,3,5) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 1 4 0 3 7 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 2 7 0 1 3 4

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 3 7 0 1 4 5

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (0,2,3,7)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (1,2,4,7)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .fan (1,3,4) 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,3,5) 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .fan (1,8,9) 7

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .fan (2,3,4) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨1,0,3,7,8⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (1,2,3,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,3,5,7)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,3,4,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 1 7 3 4 8 9

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 2 7 1 4 5 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (1,3,4,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .affine (1,3,7,8)

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .affine (2,3,5,8)

def clause95 : Clause := [(relation95.index facts true).getD []]

def terms96 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-20164/15625),[(0,3,4)]), ((20164/15625),[(3,4,7)])]

def clause96 : Clause := [(terms96.index facts).getD []]

theorem clause96_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause96).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms96 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 0) (b := 7)
        (c := 9) (d := 3) (e := 4) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 0) (W 7) (W 9) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 7) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (38/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms96,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation97 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .six 2 7 1 3 5 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (2,3,5,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   clause1_holds S hs,
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   clause96_holds S hs,
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[6, 31],⟨areaIndex (4,7,8),false,(58891/200000)⟩⟩, .regular ⟨.polynomial 1,[4, 24],⟨areaIndex (3,7,8),false,(131679/500000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 35, 21],⟨areaIndex (1,4,8),false,(104461/200000)⟩⟩, .regular ⟨.polynomial 3,[6, 27, 22],⟨areaIndex (2,3,8),false,(61401/125000)⟩⟩,
   .regular ⟨.polynomial 4,[58, 47, 56, 54, 14],⟨areaIndex (0,2,5),true,(102853/1000000)⟩⟩, .regular ⟨.polynomial 5,[45, 32, 42, 33, 6],⟨areaIndex (1,2,3),true,(96931/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[0, 24, 42, 33, 9],⟨areaIndex (1,3,9),true,(107579/1000000)⟩⟩, .regular ⟨.polynomial 7,[47, 26, 43, 31, 10],⟨areaIndex (1,4,8),true,(61169/250000)⟩⟩,
   .regular ⟨.polynomial 8,[33, 24, 31, 28, 7],⟨areaIndex (2,3,7),true,(117491/1000000)⟩⟩, .regular ⟨.polynomial 9,[42, 22, 38, 28, 6],⟨areaIndex (3,8,9),true,(19871/200000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 51, 28, 59, 37, 52, 11],⟨areaIndex (0,3,7),true,(63047/500000)⟩⟩, .regular ⟨.polynomial 11,[39, 42, 30, 50, 35, 45, 7],⟨areaIndex (1,4,7),true,(6307/31250)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(6307/31250)⟩, ⟨areaIndex (0,3,7),true,(63047/500000)⟩, ⟨areaIndex (3,8,9),true,(19871/200000)⟩,
   ⟨areaIndex (2,3,7),true,(117491/1000000)⟩, ⟨areaIndex (1,4,8),true,(61169/250000)⟩, ⟨areaIndex (1,3,9),true,(107579/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(96931/1000000)⟩, ⟨areaIndex (0,2,5),true,(102853/1000000)⟩, ⟨areaIndex (2,3,8),false,(61401/125000)⟩,
   ⟨areaIndex (1,4,8),false,(104461/200000)⟩, ⟨areaIndex (3,7,8),false,(131679/500000)⟩, ⟨areaIndex (4,7,8),false,(58891/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[57, 36, 29, 62, 56, 38, 15],⟨areaIndex (0,5,8),true,(126367/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 52, 45, 4, 48, 38, 19],⟨areaIndex (2,5,7),true,(95727/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 37, 33, 53, 47, 39, 11],⟨areaIndex (2,3,7),true,(38451/200000)⟩⟩, .regular ⟨.polynomial 15,[65, 32, 39, 60, 63, 36, 17],⟨areaIndex (0,4,8),true,(130541/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 57, 62, 46, 69, 31, 27],⟨areaIndex (4,7,9),true,(144787/1000000)⟩⟩, .regular ⟨.polynomial 17,[52, 58, 62, 47, 69, 32, 28],⟨areaIndex (5,7,9),true,(139779/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[39, 47, 50, 8, 53, 31, 24],⟨areaIndex (5,8,9),true,(56463/500000)⟩⟩, .regular ⟨.polynomial 19,[70, 8, 53],⟨areaIndex (0,1,3),true,(156047/500000)⟩⟩,
   .regular ⟨.polynomial 20,[64, 4, 39],⟨areaIndex (0,3,4),true,(316541/1000000)⟩⟩, .regular ⟨.polynomial 21,[65, 8, 38],⟨areaIndex (0,3,5),true,(312367/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 14, 41],⟨areaIndex (1,3,8),false,(556629/1000000)⟩⟩, .regular ⟨.polynomial 23,[11, 53, 6],⟨areaIndex (1,4,9),true,(439611/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(439611/1000000)⟩, ⟨areaIndex (1,3,8),false,(556629/1000000)⟩, ⟨areaIndex (0,3,5),true,(312367/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(316541/1000000)⟩, ⟨areaIndex (0,1,3),true,(156047/500000)⟩, ⟨areaIndex (5,8,9),true,(56463/500000)⟩,
   ⟨areaIndex (5,7,9),true,(139779/1000000)⟩, ⟨areaIndex (4,7,9),true,(144787/1000000)⟩, ⟨areaIndex (0,4,8),true,(130541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(38451/200000)⟩, ⟨areaIndex (2,5,7),true,(95727/1000000)⟩, ⟨areaIndex (0,5,8),true,(126367/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[49, 46, 7],⟨areaIndex (2,4,9),true,(330787/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 48, 37],⟨areaIndex (2,5,8),true,(281727/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[45, 16, 39],⟨areaIndex (3,4,9),true,(57071/200000)⟩⟩, .regular ⟨.polynomial 27,[44, 17, 8],⟨areaIndex (3,5,9),true,(305281/1000000)⟩⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [66, 5] ⟨areaIndex (1,2,3),true,(15899/125000)⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(15899/125000)⟩⟩,
   .regular ⟨.polynomial 30,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[42, 65, 20, 82, 78, 68, 58],⟨areaIndex (2,7,9),true,(117389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[41, 62, 73, 83, 11, 68, 5],⟨areaIndex (3,4,7),true,(349199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[42, 63, 74, 84, 11, 68, 5],⟨areaIndex (3,5,7),true,(180497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[43, 64, 75, 85, 78, 67, 24],⟨areaIndex (3,7,8),true,(4803/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[43, 3, 76, 84, 19, 59, 48],⟨areaIndex (4,7,8),true,(4971/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4971/40000)⟩, ⟨areaIndex (3,7,8),true,(4803/40000)⟩, ⟨areaIndex (3,5,7),true,(180497/500000)⟩,
   ⟨areaIndex (3,4,7),true,(349199/1000000)⟩, ⟨areaIndex (2,7,9),true,(117389/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(15899/125000)⟩, ⟨areaIndex (1,2,3),true,(15899/125000)⟩, ⟨areaIndex (3,5,9),true,(305281/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(57071/200000)⟩, ⟨areaIndex (2,5,8),true,(281727/1000000)⟩, ⟨areaIndex (2,4,9),true,(330787/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,4,5, false⟩,[43, 59, 67, 75, 68, 62, 50],⟨areaIndex (4,5,7),true,(96539/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[43, 4, 25, 71, 74, 64, 12],⟨areaIndex (2,7,9),true,(117727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[44, 57, 30, 71, 9, 66],⟨areaIndex (2,3,8),true,(28717/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[45, 58, 31, 72, 79, 42],⟨areaIndex (2,4,8),false,(122193/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[46, 59, 32, 73, 33, 13],⟨areaIndex (3,8,9),true,(10021/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[18, 6, 72, 75, 94, 20, 25],⟨areaIndex (0,4,7),true,(145073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[45, 9, 67, 27, 96, 22, 95],⟨areaIndex (0,1,7),true,(14929/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[46, 62, 67, 4, 38, 21, 86],⟨areaIndex (0,5,8),true,(164963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[47, 63, 68, 5, 15, 50],⟨areaIndex (1,3,8),false,(495201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[14, 62, 19, 6, 73, 66],⟨areaIndex (3,4,8),true,(23679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[6, 10, 69, 71, 96, 94],⟨areaIndex (0,2,7),true,(96891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[7, 11, 70, 72, 74, 20, 6],⟨areaIndex (3,7,9),true,(130971/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130971/1000000)⟩, ⟨areaIndex (0,2,7),true,(96891/1000000)⟩, ⟨areaIndex (3,4,8),true,(23679/250000)⟩,
   ⟨areaIndex (1,3,8),false,(495201/1000000)⟩, ⟨areaIndex (0,5,8),true,(164963/1000000)⟩, ⟨areaIndex (0,1,7),true,(14929/125000)⟩,
   ⟨areaIndex (0,4,7),true,(145073/1000000)⟩, ⟨areaIndex (3,8,9),true,(10021/100000)⟩, ⟨areaIndex (2,4,8),false,(122193/250000)⟩,
   ⟨areaIndex (2,3,8),true,(28717/125000)⟩, ⟨areaIndex (2,7,9),true,(117727/1000000)⟩, ⟨areaIndex (4,5,7),true,(96539/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[48, 61, 7, 2, 37, 6, 89],⟨areaIndex (0,7,8),true,(104953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[49, 62, 8, 3, 15, 12, 31],⟨areaIndex (5,7,8),true,(68939/500000)⟩⟩,
   .regular ⟨.polynomial 0,[81, 14],⟨areaIndex (1,3,4),true,(5793/8000)⟩⟩, .regular ⟨.polynomial 31,[82, 1],⟨areaIndex (1,3,5),true,(11527/15625)⟩⟩,
   .regular ⟨.polynomial 1,[75, 17],⟨areaIndex (2,3,4),true,(28797/40000)⟩⟩, .regular ⟨.polynomial 32,[76, 18],⟨areaIndex (2,3,5),true,(28797/40000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 43, 39],⟨areaIndex (0,2,3),true,(10381/25000)⟩⟩, .regular ⟨.polynomial 34,[8, 6, 78],⟨areaIndex (0,2,8),true,(73711/250000)⟩⟩,
   .regular ⟨.polynomial 35,[100, 12, 73],⟨areaIndex (0,3,5),true,(350963/1000000)⟩⟩, .regular ⟨.polynomial 2,[63, 90, 11],⟨areaIndex (1,4,8),false,(520589/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[92, 89, 23],⟨areaIndex (1,3,8),true,(12243/40000)⟩⟩, .regular ⟨.polynomial 3,[62, 83, 13],⟨areaIndex (2,3,8),false,(122373/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(122373/250000)⟩, ⟨areaIndex (1,3,8),true,(12243/40000)⟩, ⟨areaIndex (1,4,8),false,(520589/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(350963/1000000)⟩, ⟨areaIndex (0,2,8),true,(73711/250000)⟩, ⟨areaIndex (0,2,3),true,(10381/25000)⟩,
   ⟨areaIndex (2,3,5),true,(28797/40000)⟩, ⟨areaIndex (2,3,4),true,(28797/40000)⟩, ⟨areaIndex (1,3,5),true,(11527/15625)⟩,
   ⟨areaIndex (1,3,4),true,(5793/8000)⟩, ⟨areaIndex (5,7,8),true,(68939/500000)⟩, ⟨areaIndex (0,7,8),true,(104953/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 37,[85, 83, 24],⟨areaIndex (2,4,8),true,(12411/40000)⟩⟩, .regular ⟨.polynomial 38,[86, 23, 44],⟨areaIndex (2,4,9),true,(177757/500000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 21, 75],⟨areaIndex (3,4,9),true,(143963/500000)⟩⟩, .regular ⟨.polynomial 40,[80, 22, 44],⟨areaIndex (3,5,9),true,(38267/125000)⟩⟩,
   .regular ⟨.polynomial 41,[114, 87, 8, 89, 24],⟨areaIndex (0,2,7),true,(49953/500000)⟩⟩, .regular ⟨.polynomial 42,[10, 86, 8, 12, 34],⟨areaIndex (0,3,4),true,(321151/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 2, 9, 93, 35],⟨areaIndex (0,3,9),true,(8807/50000)⟩⟩, .regular ⟨.polynomial 44,[38, 21, 8, 14, 73],⟨areaIndex (2,3,8),true,(32483/125000)⟩⟩,
   .regular ⟨.polynomial 6,[39, 5, 17, 95, 71],⟨areaIndex (1,3,9),true,(3011/25000)⟩⟩, .regular ⟨.polynomial 45,[18, 86, 10, 90, 74],⟨areaIndex (3,4,8),true,(96759/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[11, 7, 1, 0, 76],⟨areaIndex (3,8,9),true,(111573/1000000)⟩⟩, .regular ⟨.polynomial 47,[18, 88, 3, 92, 40],⟨areaIndex (3,4,8),true,(100463/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(100463/1000000)⟩, ⟨areaIndex (3,8,9),true,(111573/1000000)⟩, ⟨areaIndex (3,4,8),true,(96759/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(3011/25000)⟩, ⟨areaIndex (2,3,8),true,(32483/125000)⟩, ⟨areaIndex (0,3,9),true,(8807/50000)⟩,
   ⟨areaIndex (0,3,4),true,(321151/1000000)⟩, ⟨areaIndex (0,2,7),true,(49953/500000)⟩, ⟨areaIndex (3,5,9),true,(38267/125000)⟩,
   ⟨areaIndex (3,4,9),true,(143963/500000)⟩, ⟨areaIndex (2,4,9),true,(177757/500000)⟩, ⟨areaIndex (2,4,8),true,(12411/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[104, 85, 48, 86, 14],⟨areaIndex (4,5,9),true,(19483/200000)⟩⟩, .regular ⟨.polynomial 49,[125, 19, 16, 43, 78],⟨areaIndex (0,2,5),true,(1127/10000)⟩⟩,
   .regular ⟨.polynomial 50,[108, 97, 105, 59, 72],⟨areaIndex (1,2,7),true,(25183/250000)⟩⟩, .regular ⟨.polynomial 51,[3, 1, 14, 18, 7, 118, 78],⟨areaIndex (0,5,8),true,(33453/200000)⟩⟩,
   .regular ⟨.polynomial 52,[90, 7, 89, 24, 3, 17, 82],⟨areaIndex (5,8,9),true,(61291/500000)⟩⟩, .regular ⟨.polynomial 11,[24, 108, 5, 2, 16, 111, 17],⟨areaIndex (1,4,7),true,(54101/250000)⟩⟩,
   .regular ⟨.polynomial 53,[15, 3, 16, 112, 105, 0, 81],⟨areaIndex (1,7,9),true,(5951/62500)⟩⟩, .regular ⟨.polynomial 54,[31, 129, 120, 26, 12, 104, 80],⟨areaIndex (0,3,7),true,(140511/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[28, 19, 97, 120, 21, 106, 83],⟨areaIndex (1,5,8),true,(159287/500000)⟩⟩, .regular ⟨.polynomial 13,[102, 6, 113, 66, 29, 106, 87],⟨areaIndex (2,5,7),true,(54957/500000)⟩⟩,
   .regular ⟨.polynomial 14,[31, 105, 10, 7, 23, 107, 24],⟨areaIndex (2,3,7),true,(101739/500000)⟩⟩, .regular ⟨.polynomial 56,[123, 100, 22, 31, 121, 104, 52],⟨areaIndex (1,4,8),true,(74033/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(74033/250000)⟩, ⟨areaIndex (2,3,7),true,(101739/500000)⟩, ⟨areaIndex (2,5,7),true,(54957/500000)⟩,
   ⟨areaIndex (1,5,8),true,(159287/500000)⟩, ⟨areaIndex (0,3,7),true,(140511/1000000)⟩, ⟨areaIndex (1,7,9),true,(5951/62500)⟩,
   ⟨areaIndex (1,4,7),true,(54101/250000)⟩, ⟨areaIndex (5,8,9),true,(61291/500000)⟩, ⟨areaIndex (0,5,8),true,(33453/200000)⟩,
   ⟨areaIndex (1,2,7),true,(25183/250000)⟩, ⟨areaIndex (0,2,5),true,(1127/10000)⟩, ⟨areaIndex (4,5,9),true,(19483/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[29, 98, 27, 23, 10, 12, 53],⟨areaIndex (0,4,8),true,(2189/12500)⟩⟩, .regular ⟨.polynomial 16,[34, 126, 19, 6, 138, 37, 96],⟨areaIndex (4,7,9),true,(157583/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[34, 127, 29, 7, 138, 38, 97],⟨areaIndex (5,7,9),true,(6441/40000)⟩⟩, .regular ⟨.polynomial 19,[44, 7, 121],⟨areaIndex (0,1,3),true,(352943/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 39, 111],⟨areaIndex (0,2,8),true,(297859/1000000)⟩⟩, .regular ⟨.polynomial 59,[24, 130, 51],⟨areaIndex (0,2,9),true,(310633/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[134, 5, 18],⟨areaIndex (0,3,4),true,(368583/1000000)⟩⟩, .regular ⟨.polynomial 21,[135, 15, 108],⟨areaIndex (0,3,5),true,(70653/200000)⟩⟩,
   .regular ⟨.polynomial 60,[17, 123, 115],⟨areaIndex (1,2,8),true,(71683/250000)⟩⟩, .regular ⟨.polynomial 23,[15, 14, 7],⟨areaIndex (1,4,9),true,(469203/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[97, 33, 22],⟨areaIndex (2,3,8),false,(45247/100000)⟩⟩, .regular ⟨.polynomial 24,[120, 57, 9],⟨areaIndex (2,4,9),true,(36831/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(36831/100000)⟩, ⟨areaIndex (2,3,8),false,(45247/100000)⟩, ⟨areaIndex (1,4,9),true,(469203/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(71683/250000)⟩, ⟨areaIndex (0,3,5),true,(70653/200000)⟩, ⟨areaIndex (0,3,4),true,(368583/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(310633/1000000)⟩, ⟨areaIndex (0,2,8),true,(297859/1000000)⟩, ⟨areaIndex (0,1,3),true,(352943/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(6441/40000)⟩, ⟨areaIndex (4,7,9),true,(157583/1000000)⟩, ⟨areaIndex (0,4,8),true,(2189/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 25,[14, 119, 46],⟨areaIndex (2,5,8),true,(42599/125000)⟩⟩, .regular ⟨.polynomial 26,[25, 26, 110],⟨areaIndex (3,4,9),true,(76259/250000)⟩⟩,
   .regular ⟨.polynomial 27,[115, 27, 21],⟨areaIndex (3,5,9),true,(65431/200000)⟩⟩, .support 62 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 59] ⟨areaIndex (1,2,4),true,(18717/125000)⟩,
   .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 55] ⟨areaIndex (1,2,3),true,(73967/500000)⟩, .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(73967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[113, 136, 22, 59, 12, 139, 129],⟨areaIndex (2,7,9),true,(121537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[112, 24, 144, 60, 12, 52, 5],⟨areaIndex (3,4,7),true,(5831/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[113, 25, 145, 61, 12, 52, 5],⟨areaIndex (3,5,7),true,(388709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[114, 26, 146, 62, 149, 46, 34],⟨areaIndex (3,7,8),true,(126349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[114, 3, 147, 41, 21, 45, 119],⟨areaIndex (4,7,8),true,(136497/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[115, 4, 148, 42, 31, 10, 30],⟨areaIndex (5,7,8),true,(4989/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4989/31250)⟩, ⟨areaIndex (4,7,8),true,(136497/1000000)⟩, ⟨areaIndex (3,7,8),true,(126349/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(388709/1000000)⟩, ⟨areaIndex (3,4,7),true,(5831/15625)⟩, ⟨areaIndex (2,7,9),true,(121537/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(73967/500000)⟩, ⟨areaIndex (1,2,3),true,(73967/500000)⟩, ⟨areaIndex (1,2,4),true,(18717/125000)⟩,
   ⟨areaIndex (3,5,9),true,(65431/200000)⟩, ⟨areaIndex (3,4,9),true,(76259/250000)⟩, ⟨areaIndex (2,5,8),true,(42599/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[114, 4, 30, 142, 145, 135, 12],⟨areaIndex (2,7,9),true,(121629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[115, 37, 25, 50, 8, 56],⟨areaIndex (2,3,8),true,(263011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[116, 38, 26, 51, 10, 113],⟨areaIndex (2,4,8),false,(226993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[117, 39, 27, 52, 42, 13],⟨areaIndex (3,8,9),true,(14741/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[117, 129, 31, 53, 10, 81],⟨areaIndex (2,5,8),false,(8243/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[68, 7, 144, 147, 166, 22, 28],⟨areaIndex (0,4,7),true,(21013/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[117, 42, 53, 4, 40, 22, 157],⟨areaIndex (0,5,8),true,(188843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[118, 43, 54, 5, 14, 121],⟨areaIndex (1,3,8),false,(451553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[85, 11, 34, 33, 170, 28, 168],⟨areaIndex (0,1,7),true,(249/2000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[86, 134, 20, 7, 64, 138],⟨areaIndex (3,4,8),true,(50393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[7, 11, 141, 143, 168, 29],⟨areaIndex (0,2,7),true,(108179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[8, 12, 142, 144, 24, 1],⟨areaIndex (3,7,8),false,(49289/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(49289/200000)⟩, ⟨areaIndex (0,2,7),true,(108179/1000000)⟩, ⟨areaIndex (3,4,8),true,(50393/500000)⟩,
   ⟨areaIndex (0,1,7),true,(249/2000)⟩, ⟨areaIndex (1,3,8),false,(451553/1000000)⟩, ⟨areaIndex (0,5,8),true,(188843/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(21013/125000)⟩, ⟨areaIndex (2,5,8),false,(8243/15625)⟩, ⟨areaIndex (3,8,9),true,(14741/125000)⟩,
   ⟨areaIndex (2,4,8),false,(226993/500000)⟩, ⟨areaIndex (2,3,8),true,(263011/1000000)⟩, ⟨areaIndex (2,7,9),true,(121629/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 13, 143, 145, 147, 22, 8],⟨areaIndex (3,7,9),true,(70771/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,7, false⟩,[121, 134, 9, 3, 41, 7, 162],⟨areaIndex (0,7,8),true,(1752/15625)⟩⟩,
   .regular ⟨.polynomial 0,[153, 15],⟨areaIndex (1,3,4),true,(736347/1000000)⟩⟩, .regular ⟨.polynomial 31,[154, 15],⟨areaIndex (1,3,5),true,(379749/500000)⟩⟩,
   .regular ⟨.polynomial 1,[147, 18],⟨areaIndex (2,3,4),true,(726199/1000000)⟩⟩, .regular ⟨.polynomial 32,[148, 19],⟨areaIndex (2,3,5),true,(726199/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[9, 46, 160],⟨areaIndex (0,1,3),true,(358011/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 47, 44],⟨areaIndex (0,2,3),true,(56521/125000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 6, 151],⟨areaIndex (0,2,8),true,(313307/1000000)⟩⟩, .regular ⟨.polynomial 64,[173, 44, 11],⟨areaIndex (0,3,4),true,(184453/500000)⟩⟩,
   .regular ⟨.polynomial 35,[174, 15, 147],⟨areaIndex (0,3,5),true,(374843/1000000)⟩⟩, .regular ⟨.polynomial 2,[137, 72, 13],⟨areaIndex (1,4,8),false,(121861/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(121861/250000)⟩, ⟨areaIndex (0,3,5),true,(374843/1000000)⟩, ⟨areaIndex (0,3,4),true,(184453/500000)⟩,
   ⟨areaIndex (0,2,8),true,(313307/1000000)⟩, ⟨areaIndex (0,2,3),true,(56521/125000)⟩, ⟨areaIndex (0,1,3),true,(358011/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(726199/1000000)⟩, ⟨areaIndex (2,3,4),true,(726199/1000000)⟩, ⟨areaIndex (1,3,5),true,(379749/500000)⟩,
   ⟨areaIndex (1,3,4),true,(736347/1000000)⟩, ⟨areaIndex (0,7,8),true,(1752/15625)⟩, ⟨areaIndex (3,7,9),true,(70771/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[166, 163, 26],⟨areaIndex (1,3,8),true,(312349/1000000)⟩⟩, .regular ⟨.polynomial 3,[136, 72, 15],⟨areaIndex (2,3,8),false,(452147/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[159, 157, 27],⟨areaIndex (2,4,8),true,(322497/1000000)⟩⟩, .regular ⟨.polynomial 65,[53, 158, 27],⟨areaIndex (2,5,8),true,(181281/500000)⟩⟩,
   .regular ⟨.polynomial 66,[54, 27, 49],⟨areaIndex (2,5,9),true,(49071/125000)⟩⟩, .regular ⟨.polynomial 39,[19, 25, 150],⟨areaIndex (3,4,9),true,(155857/500000)⟩⟩,
   .regular ⟨.polynomial 40,[155, 26, 61],⟨areaIndex (3,5,9),true,(33351/100000)⟩⟩, .regular ⟨.polynomial 67,[12, 171, 191, 16, 144],⟨areaIndex (0,1,4),true,(859/8000)⟩⟩,
   .regular ⟨.polynomial 41,[190, 163, 11, 165, 29],⟨areaIndex (0,2,7),true,(111343/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 2, 10, 168, 110],⟨areaIndex (0,3,9),true,(2047/10000)⟩⟩,
   .regular ⟨.polynomial 44,[41, 24, 9, 17, 148],⟨areaIndex (2,3,8),true,(270307/1000000)⟩⟩, .regular ⟨.polynomial 6,[42, 5, 20, 170, 146],⟨areaIndex (1,3,9),true,(8297/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(8297/62500)⟩, ⟨areaIndex (2,3,8),true,(270307/1000000)⟩, ⟨areaIndex (0,3,9),true,(2047/10000)⟩,
   ⟨areaIndex (0,2,7),true,(111343/1000000)⟩, ⟨areaIndex (0,1,4),true,(859/8000)⟩, ⟨areaIndex (3,5,9),true,(33351/100000)⟩,
   ⟨areaIndex (3,4,9),true,(155857/500000)⟩, ⟨areaIndex (2,5,9),true,(49071/125000)⟩, ⟨areaIndex (2,5,8),true,(181281/500000)⟩,
   ⟨areaIndex (2,4,8),true,(322497/1000000)⟩, ⟨areaIndex (2,3,8),false,(452147/1000000)⟩, ⟨areaIndex (1,3,8),true,(312349/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[11, 6, 0, 26, 150],⟨areaIndex (3,8,9),true,(123831/1000000)⟩⟩, .regular ⟨.polynomial 48,[177, 158, 51, 159, 13],⟨areaIndex (4,5,9),true,(21937/200000)⟩⟩,
   .regular ⟨.polynomial 49,[198, 20, 15, 44, 151],⟨areaIndex (0,2,5),true,(124209/1000000)⟩⟩, .regular ⟨.polynomial 50,[181, 170, 178, 64, 27],⟨areaIndex (1,2,7),true,(2797/25000)⟩⟩,
   .regular ⟨.polynomial 68,[5, 162, 13, 165, 35],⟨areaIndex (3,4,8),true,(104503/1000000)⟩⟩, .regular ⟨.polynomial 52,[163, 5, 162, 25, 3, 16, 155],⟨areaIndex (5,8,9),true,(26219/200000)⟩⟩,
   .regular ⟨.polynomial 11,[25, 181, 1, 2, 15, 184, 16],⟨areaIndex (1,4,7),true,(241559/1000000)⟩⟩, .regular ⟨.polynomial 69,[25, 182, 168, 3, 15, 185, 17],⟨areaIndex (1,5,7),true,(123477/500000)⟩⟩,
   .regular ⟨.polynomial 70,[13, 4, 15, 186, 179, 0, 121],⟨areaIndex (1,7,9),true,(13339/125000)⟩⟩, .regular ⟨.polynomial 54,[32, 203, 194, 28, 11, 178, 154],⟨areaIndex (0,3,7),true,(29507/200000)⟩⟩,
   .regular ⟨.polynomial 55,[30, 19, 171, 54, 21, 180, 157],⟨areaIndex (1,5,8),true,(21133/62500)⟩⟩, .regular ⟨.polynomial 13,[176, 7, 187, 72, 31, 180, 161],⟨areaIndex (2,5,7),true,(14333/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14333/125000)⟩, ⟨areaIndex (1,5,8),true,(21133/62500)⟩, ⟨areaIndex (0,3,7),true,(29507/200000)⟩,
   ⟨areaIndex (1,7,9),true,(13339/125000)⟩, ⟨areaIndex (1,5,7),true,(123477/500000)⟩, ⟨areaIndex (1,4,7),true,(241559/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(26219/200000)⟩, ⟨areaIndex (3,4,8),true,(104503/1000000)⟩, ⟨areaIndex (1,2,7),true,(2797/25000)⟩,
   ⟨areaIndex (0,2,5),true,(124209/1000000)⟩, ⟨areaIndex (4,5,9),true,(21937/200000)⟩, ⟨areaIndex (3,8,9),true,(123831/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[33, 179, 7, 8, 23, 181, 24],⟨areaIndex (2,3,7),true,(224067/1000000)⟩⟩, .regular ⟨.polynomial 56,[57, 174, 22, 33, 64, 178, 126],⟨areaIndex (1,4,8),true,(78701/250000)⟩⟩,
   .regular ⟨.polynomial 57,[30, 172, 27, 23, 11, 9, 127],⟨areaIndex (0,4,8),true,(38791/200000)⟩⟩, .regular ⟨.polynomial 16,[36, 200, 29, 6, 19, 38, 170],⟨areaIndex (4,7,9),true,(173487/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[36, 201, 29, 7, 212, 39, 171],⟨areaIndex (5,7,9),true,(174547/1000000)⟩⟩, .regular ⟨.polynomial 71,[34, 171, 167],⟨areaIndex (0,3,4),false,(828553/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45, 8, 196],⟨areaIndex (0,1,3),true,(73007/200000)⟩⟩, .regular ⟨.polynomial 58,[22, 41, 186],⟨areaIndex (0,2,8),true,(316471/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 205, 55],⟨areaIndex (0,2,9),true,(81493/250000)⟩⟩, .regular ⟨.polynomial 20,[209, 6, 16],⟨areaIndex (0,3,4),true,(195729/500000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 197, 189],⟨areaIndex (1,2,8),true,(7447/25000)⟩⟩, .regular ⟨.polynomial 22,[173, 34, 18],⟨areaIndex (1,4,8),false,(477453/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(477453/1000000)⟩, ⟨areaIndex (1,2,8),true,(7447/25000)⟩, ⟨areaIndex (0,3,4),true,(195729/500000)⟩,
   ⟨areaIndex (0,2,9),true,(81493/250000)⟩, ⟨areaIndex (0,2,8),true,(316471/1000000)⟩, ⟨areaIndex (0,1,3),true,(73007/200000)⟩,
   ⟨areaIndex (0,3,4),false,(828553/1000000)⟩, ⟨areaIndex (5,7,9),true,(174547/1000000)⟩, ⟨areaIndex (4,7,9),true,(173487/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(38791/200000)⟩, ⟨areaIndex (1,4,8),true,(78701/250000)⟩, ⟨areaIndex (2,3,7),true,(224067/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[17, 15, 8],⟨areaIndex (1,4,9),true,(260879/500000)⟩⟩, .regular ⟨.polynomial 61,[172, 34, 20],⟨areaIndex (2,3,8),false,(27263/62500)⟩⟩,
   .regular ⟨.polynomial 24,[195, 61, 10],⟨areaIndex (2,4,9),true,(97029/250000)⟩⟩, .regular ⟨.polynomial 25,[15, 194, 63],⟨areaIndex (2,5,8),true,(22957/62500)⟩⟩,
   .regular ⟨.polynomial 26,[23, 27, 185],⟨areaIndex (3,4,9),true,(160667/500000)⟩⟩, .regular ⟨.polynomial 27,[190, 28, 23],⟨areaIndex (3,5,9),true,(173963/500000)⟩⟩,
   .support 62 ⟨areaIndex (1,2,8), areaIndex (2,4,8), areaIndex (1,2,4), (1023/1000)⟩ [7, 63] ⟨areaIndex (1,2,4),true,(165687/1000000)⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 59] ⟨areaIndex (1,2,3),true,(33279/200000)⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(33279/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[188, 211, 23, 60, 12, 214, 204],⟨areaIndex (2,7,9),true,(30887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[187, 25, 219, 61, 12, 55, 5],⟨areaIndex (3,4,7),true,(97769/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[188, 26, 220, 62, 48, 55, 5],⟨areaIndex (3,5,7),true,(82041/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(82041/200000)⟩, ⟨areaIndex (3,4,7),true,(97769/250000)⟩, ⟨areaIndex (2,7,9),true,(30887/250000)⟩,
   ⟨areaIndex (1,2,5),true,(33279/200000)⟩, ⟨areaIndex (1,2,3),true,(33279/200000)⟩, ⟨areaIndex (1,2,4),true,(165687/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(173963/500000)⟩, ⟨areaIndex (3,4,9),true,(160667/500000)⟩, ⟨areaIndex (2,5,8),true,(22957/62500)⟩,
   ⟨areaIndex (2,4,9),true,(97029/250000)⟩, ⟨areaIndex (2,3,8),false,(27263/62500)⟩, ⟨areaIndex (1,4,9),true,(260879/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[189, 27, 221, 63, 224, 47, 35],⟨areaIndex (3,7,8),true,(25937/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, true⟩,[189, 3, 222, 40, 22, 46, 194],⟨areaIndex (4,7,8),true,(70863/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[190, 4, 223, 41, 67, 10, 32],⟨areaIndex (5,7,8),true,(173029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[189, 4, 32, 217, 220, 210, 12],⟨areaIndex (2,7,9),true,(123689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[190, 35, 26, 51, 194, 22],⟨areaIndex (0,4,8),false,(476501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,3, false⟩,[191, 36, 27, 52, 9, 60],⟨areaIndex (2,3,8),true,(273079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[192, 37, 28, 53, 11, 189],⟨areaIndex (2,4,8),false,(44149/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[193, 38, 29, 54, 43, 14],⟨areaIndex (3,8,9),true,(127743/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[193, 205, 33, 55, 11, 157],⟨areaIndex (2,5,8),false,(520071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[192, 10, 214, 32, 158, 210],⟨areaIndex (3,5,7),false,(137427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[193, 41, 55, 4, 43, 59, 233],⟨areaIndex (0,5,8),true,(8083/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[194, 42, 56, 5, 15, 197],⟨areaIndex (1,3,8),false,(215889/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(215889/500000)⟩, ⟨areaIndex (0,5,8),true,(8083/40000)⟩, ⟨areaIndex (3,5,7),false,(137427/250000)⟩,
   ⟨areaIndex (2,5,8),false,(520071/1000000)⟩, ⟨areaIndex (3,8,9),true,(127743/1000000)⟩, ⟨areaIndex (2,4,8),false,(44149/100000)⟩,
   ⟨areaIndex (2,3,8),true,(273079/1000000)⟩, ⟨areaIndex (0,4,8),false,(476501/1000000)⟩, ⟨areaIndex (2,7,9),true,(123689/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(173029/1000000)⟩, ⟨areaIndex (4,7,8),true,(70863/500000)⟩, ⟨areaIndex (3,7,8),true,(25937/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[195, 43, 57, 6, 15, 68, 224],⟨areaIndex (1,5,8),true,(178653/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[162, 13, 37, 36, 247, 30, 245],⟨areaIndex (0,1,7),true,(12739/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[7, 12, 217, 219, 244, 30],⟨areaIndex (0,2,7),true,(115161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[8, 13, 218, 220, 25, 46],⟨areaIndex (3,7,8),false,(11521/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[9, 14, 219, 221, 223, 23, 8],⟨areaIndex (3,7,9),true,(148417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 14, 220, 41, 223, 10],⟨areaIndex (2,4,7),false,(196757/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[229, 16],⟨areaIndex (1,3,4),true,(92697/125000)⟩⟩, .regular ⟨.polynomial 31,[230, 16],⟨areaIndex (1,3,5),true,(772879/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[223, 19],⟨areaIndex (2,3,4),true,(145907/200000)⟩⟩, .regular ⟨.polynomial 63,[7, 47, 235],⟨areaIndex (0,1,3),true,(14717/40000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 48, 45],⟨areaIndex (0,2,3),true,(486763/1000000)⟩⟩, .regular ⟨.polynomial 35,[247, 12, 220],⟨areaIndex (0,3,5),true,(15523/40000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(15523/40000)⟩, ⟨areaIndex (0,2,3),true,(486763/1000000)⟩, ⟨areaIndex (0,1,3),true,(14717/40000)⟩,
   ⟨areaIndex (2,3,4),true,(145907/200000)⟩, ⟨areaIndex (1,3,5),true,(772879/1000000)⟩, ⟨areaIndex (1,3,4),true,(92697/125000)⟩,
   ⟨areaIndex (2,4,7),false,(196757/1000000)⟩, ⟨areaIndex (3,7,9),true,(148417/1000000)⟩, ⟨areaIndex (3,7,8),false,(11521/50000)⟩,
   ⟨areaIndex (0,2,7),true,(115161/1000000)⟩, ⟨areaIndex (0,1,7),true,(12739/100000)⟩, ⟨areaIndex (1,5,8),true,(178653/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 36,[238, 235, 23],⟨areaIndex (1,3,8),true,(63137/200000)⟩⟩, .regular ⟨.polynomial 72,[48, 49, 25],⟨areaIndex (2,3,5),true,(93617/125000)⟩⟩,
   .regular ⟨.polynomial 37,[231, 229, 24],⟨areaIndex (2,4,8),true,(163863/500000)⟩⟩, .regular ⟨.polynomial 65,[51, 230, 24],⟨areaIndex (2,5,8),true,(380693/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[52, 24, 47],⟨areaIndex (2,5,9),true,(4129/10000)⟩⟩, .regular ⟨.polynomial 39,[60, 21, 222],⟨areaIndex (3,4,9),true,(162623/500000)⟩⟩,
   .regular ⟨.polynomial 40,[227, 22, 60],⟨areaIndex (3,5,9),true,(175919/500000)⟩⟩, .regular ⟨.polynomial 67,[9, 243, 263, 12, 216],⟨areaIndex (0,1,4),true,(4357/40000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 1, 8, 239, 181],⟨areaIndex (0,3,9),true,(228613/1000000)⟩⟩, .regular ⟨.polynomial 73,[37, 2, 13, 240, 182],⟨areaIndex (1,3,9),true,(71897/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 4, 0, 65, 220],⟨areaIndex (3,8,9),true,(131613/1000000)⟩⟩, .regular ⟨.polynomial 74,[265, 229, 258, 8, 30],⟨areaIndex (2,4,5),true,(3403/31250)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(3403/31250)⟩, ⟨areaIndex (3,8,9),true,(131613/1000000)⟩, ⟨areaIndex (1,3,9),true,(71897/500000)⟩,
   ⟨areaIndex (0,3,9),true,(228613/1000000)⟩, ⟨areaIndex (0,1,4),true,(4357/40000)⟩, ⟨areaIndex (3,5,9),true,(175919/500000)⟩,
   ⟨areaIndex (3,4,9),true,(162623/500000)⟩, ⟨areaIndex (2,5,9),true,(4129/10000)⟩, ⟨areaIndex (2,5,8),true,(380693/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(163863/500000)⟩, ⟨areaIndex (2,3,5),true,(93617/125000)⟩, ⟨areaIndex (1,3,8),true,(63137/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 48,[248, 229, 47, 230, 48],⟨areaIndex (4,5,9),true,(122217/1000000)⟩⟩, .regular ⟨.polynomial 49,[269, 11, 13, 40, 222],⟨areaIndex (0,2,5),true,(135557/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[252, 241, 249, 61, 22],⟨areaIndex (1,2,7),true,(127971/1000000)⟩⟩, .regular ⟨.polynomial 75,[52, 70, 14, 12, 51],⟨areaIndex (2,3,8),true,(140943/500000)⟩⟩,
   .regular ⟨.polynomial 68,[0, 234, 13, 237, 31],⟨areaIndex (3,4,8),true,(109011/1000000)⟩⟩, .regular ⟨.polynomial 52,[235, 7, 234, 21, 4, 16, 227],⟨areaIndex (5,8,9),true,(34617/250000)⟩⟩,
   .regular ⟨.polynomial 76,[25, 10, 263, 23, 9, 71, 226],⟨areaIndex (0,3,7),true,(9809/62500)⟩⟩, .regular ⟨.polynomial 11,[22, 254, 2, 4, 16, 257, 53],⟨areaIndex (1,4,7),true,(257389/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[18, 255, 241, 5, 16, 258, 54],⟨areaIndex (1,5,7),true,(268121/1000000)⟩⟩, .regular ⟨.polynomial 70,[14, 6, 16, 259, 252, 0, 194],⟨areaIndex (1,7,9),true,(11947/100000)⟩⟩,
   .regular ⟨.polynomial 77,[24, 251, 60, 7, 14, 69, 232],⟨areaIndex (0,2,7),true,(121567/1000000)⟩⟩, .regular ⟨.polynomial 13,[248, 8, 259, 70, 27, 252, 233],⟨areaIndex (2,5,7),true,(60081/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(60081/500000)⟩, ⟨areaIndex (0,2,7),true,(121567/1000000)⟩, ⟨areaIndex (1,7,9),true,(11947/100000)⟩,
   ⟨areaIndex (1,5,7),true,(268121/1000000)⟩, ⟨areaIndex (1,4,7),true,(257389/1000000)⟩, ⟨areaIndex (0,3,7),true,(9809/62500)⟩,
   ⟨areaIndex (5,8,9),true,(34617/250000)⟩, ⟨areaIndex (3,4,8),true,(109011/1000000)⟩, ⟨areaIndex (2,3,8),true,(140943/500000)⟩,
   ⟨areaIndex (1,2,7),true,(127971/1000000)⟩, ⟨areaIndex (0,2,5),true,(135557/1000000)⟩, ⟨areaIndex (4,5,9),true,(122217/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[29, 251, 7, 9, 23, 253, 60],⟨areaIndex (2,3,7),true,(47031/200000)⟩⟩, .regular ⟨.polynomial 56,[54, 246, 22, 29, 62, 250, 198],⟨areaIndex (1,4,8),true,(81699/250000)⟩⟩,
   .regular ⟨.polynomial 78,[262, 7, 273, 264, 282, 51, 40],⟨areaIndex (0,1,4),true,(14009/125000)⟩⟩, .regular ⟨.polynomial 57,[28, 245, 27, 24, 13, 10, 200],⟨areaIndex (0,4,8),true,(103213/500000)⟩⟩,
   .regular ⟨.polynomial 16,[33, 273, 66, 6, 1, 35, 243],⟨areaIndex (4,7,9),true,(186631/1000000)⟩⟩, .regular ⟨.polynomial 17,[33, 274, 29, 7, 285, 36, 244],⟨areaIndex (5,7,9),true,(7447/40000)⟩⟩,
   .regular ⟨.polynomial 71,[32, 244, 240],⟨areaIndex (0,3,4),false,(818639/1000000)⟩⟩, .regular ⟨.polynomial 19,[41, 12, 269],⟨areaIndex (0,1,3),true,(188667/500000)⟩⟩,
   .regular ⟨.polynomial 79,[9, 13, 7],⟨areaIndex (0,2,3),true,(256833/500000)⟩⟩, .regular ⟨.polynomial 59,[10, 278, 53],⟨areaIndex (0,2,9),true,(21141/62500)⟩⟩,
   .regular ⟨.polynomial 20,[282, 6, 17],⟨areaIndex (0,3,4),true,(408437/1000000)⟩⟩, .regular ⟨.polynomial 80,[20, 15, 41],⟨areaIndex (1,2,4),true,(188603/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(188603/1000000)⟩, ⟨areaIndex (0,3,4),true,(408437/1000000)⟩, ⟨areaIndex (0,2,9),true,(21141/62500)⟩,
   ⟨areaIndex (0,2,3),true,(256833/500000)⟩, ⟨areaIndex (0,1,3),true,(188667/500000)⟩, ⟨areaIndex (0,3,4),false,(818639/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(7447/40000)⟩, ⟨areaIndex (4,7,9),true,(186631/1000000)⟩, ⟨areaIndex (0,4,8),true,(103213/500000)⟩,
   ⟨areaIndex (0,1,4),true,(14009/125000)⟩, ⟨areaIndex (1,4,8),true,(81699/250000)⟩, ⟨areaIndex (2,3,7),true,(47031/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 60,[21, 271, 263],⟨areaIndex (1,2,8),true,(313971/1000000)⟩⟩, .regular ⟨.polynomial 22,[36, 11, 20],⟨areaIndex (1,3,4),true,(187873/250000)⟩⟩,
   .regular ⟨.polynomial 22,[248, 37, 21],⟨areaIndex (1,4,8),false,(469609/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 17, 10],⟨areaIndex (1,4,9),true,(56349/100000)⟩⟩,
   .regular ⟨.polynomial 61,[247, 37, 23],⟨areaIndex (2,3,8),false,(426471/1000000)⟩⟩, .regular ⟨.polynomial 24,[270, 61, 12],⟨areaIndex (2,4,9),true,(10083/25000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 269, 63],⟨areaIndex (2,5,8),true,(386191/1000000)⟩⟩, .regular ⟨.polynomial 26,[26, 32, 260],⟨areaIndex (3,4,9),true,(41703/125000)⟩⟩,
   .regular ⟨.polynomial 27,[265, 33, 26],⟨areaIndex (3,5,9),true,(363081/1000000)⟩⟩, .support 28 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [8, 57] ⟨areaIndex (1,2,3),true,(181453/1000000)⟩,
   .regular ⟨.polynomial 29,[0],⟨areaIndex (1,2,5),true,(181453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[262, 285, 28, 57, 13, 288, 278],⟨areaIndex (2,7,9),true,(125159/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(125159/1000000)⟩, ⟨areaIndex (1,2,5),true,(181453/1000000)⟩, ⟨areaIndex (1,2,3),true,(181453/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(363081/1000000)⟩, ⟨areaIndex (3,4,9),true,(41703/125000)⟩, ⟨areaIndex (2,5,8),true,(386191/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(10083/25000)⟩, ⟨areaIndex (2,3,8),false,(426471/1000000)⟩, ⟨areaIndex (1,4,9),true,(56349/100000)⟩,
   ⟨areaIndex (1,4,8),false,(469609/1000000)⟩, ⟨areaIndex (1,3,4),true,(187873/250000)⟩, ⟨areaIndex (1,2,8),true,(313971/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[261, 26, 293, 58, 13, 10, 4],⟨areaIndex (3,4,7),true,(40597/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[262, 27, 294, 59, 49, 53, 4],⟨areaIndex (3,5,7),true,(425283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[263, 28, 295, 60, 298, 49, 39],⟨areaIndex (3,7,8),true,(131789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[264, 29, 296, 61, 23, 25, 268],⟨areaIndex (4,7,8),true,(73209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[264, 4, 297, 29, 65, 9, 34],⟨areaIndex (5,7,8),true,(36627/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[22, 36, 25, 301, 298, 60, 24],⟨areaIndex (7,8,9),true,(11761/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, false⟩,[264, 37, 28, 53, 268, 23],⟨areaIndex (0,4,8),false,(465501/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[265, 38, 29, 54, 19, 262],⟨areaIndex (2,4,8),false,(43029/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[266, 39, 30, 55, 297, 287, 14],⟨areaIndex (2,8,9),true,(202541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[267, 40, 31, 56, 47, 13],⟨areaIndex (3,8,9),true,(27059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[267, 279, 69, 57, 11, 231],⟨areaIndex (2,5,8),false,(515601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[266, 10, 288, 34, 232, 284],⟨areaIndex (3,5,7),false,(268431/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(268431/500000)⟩, ⟨areaIndex (2,5,8),false,(515601/1000000)⟩, ⟨areaIndex (3,8,9),true,(27059/200000)⟩,
   ⟨areaIndex (2,8,9),true,(202541/1000000)⟩, ⟨areaIndex (2,4,8),false,(43029/100000)⟩, ⟨areaIndex (0,4,8),false,(465501/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(11761/100000)⟩, ⟨areaIndex (5,7,8),true,(36627/200000)⟩, ⟨areaIndex (4,7,8),true,(73209/500000)⟩,
   ⟨areaIndex (3,7,8),true,(131789/1000000)⟩, ⟨areaIndex (3,5,7),true,(425283/1000000)⟩, ⟨areaIndex (3,4,7),true,(40597/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[267, 43, 57, 44, 46, 60, 307],⟨areaIndex (0,5,8),true,(105201/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[268, 44, 58, 45, 15, 271],⟨areaIndex (1,3,8),false,(10473/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[269, 45, 59, 46, 15, 66, 298],⟨areaIndex (1,5,8),true,(73713/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[236, 13, 39, 38, 321, 31, 319],⟨areaIndex (0,1,7),true,(130669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[237, 285, 21, 48, 322, 32, 320],⟨areaIndex (0,1,8),true,(107033/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[9, 13, 292, 294, 23, 8],⟨areaIndex (2,7,9),true,(65473/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[10, 14, 293, 295, 25, 49],⟨areaIndex (3,7,8),false,(218561/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 15, 294, 296, 298, 23, 9],⟨areaIndex (3,7,9),true,(38537/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 15, 295, 44, 56, 12],⟨areaIndex (2,4,7),false,(180203/1000000)⟩⟩, .regular ⟨.polynomial 63,[5, 50, 307],⟨areaIndex (0,1,3),true,(380613/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[318, 9, 291],⟨areaIndex (0,3,5),true,(198201/500000)⟩⟩, .regular ⟨.polynomial 81,[309, 51, 22],⟨areaIndex (1,3,4),true,(756359/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(756359/1000000)⟩, ⟨areaIndex (0,3,5),true,(198201/500000)⟩, ⟨areaIndex (0,1,3),true,(380613/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(180203/1000000)⟩, ⟨areaIndex (3,7,9),true,(38537/250000)⟩, ⟨areaIndex (3,7,8),false,(218561/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(65473/500000)⟩, ⟨areaIndex (0,1,8),true,(107033/500000)⟩, ⟨areaIndex (0,1,7),true,(130669/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(73713/200000)⟩, ⟨areaIndex (1,3,8),false,(10473/25000)⟩, ⟨areaIndex (0,5,8),true,(105201/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 82,[310, 51, 22],⟨areaIndex (1,3,5),true,(196601/250000)⟩⟩, .regular ⟨.polynomial 36,[311, 308, 22],⟨areaIndex (1,3,8),true,(317789/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[309, 52, 20],⟨areaIndex (1,8,9),true,(2063/6250)⟩⟩, .regular ⟨.polynomial 84,[50, 304, 26],⟨areaIndex (2,3,4),true,(5873/8000)⟩⟩,
   .regular ⟨.polynomial 72,[51, 52, 26],⟨areaIndex (2,3,5),true,(3903/5000)⟩⟩, .regular ⟨.polynomial 37,[306, 304, 25],⟨areaIndex (2,4,8),true,(166209/500000)⟩⟩,
   .regular ⟨.polynomial 38,[307, 12, 49],⟨areaIndex (2,4,9),true,(410577/1000000)⟩⟩, .regular ⟨.polynomial 65,[55, 306, 26],⟨areaIndex (2,5,8),true,(396297/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[56, 14, 50],⟨areaIndex (2,5,9),true,(437283/1000000)⟩⟩, .regular ⟨.polynomial 40,[302, 23, 63],⟨areaIndex (3,5,9),true,(366763/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 317, 17, 320, 20],⟨areaIndex (0,1,7),true,(66009/500000)⟩⟩, .regular ⟨.polynomial 86,[312, 26, 4, 310, 27],⟨areaIndex (2,7,9),true,(26503/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(26503/200000)⟩, ⟨areaIndex (0,1,7),true,(66009/500000)⟩, ⟨areaIndex (3,5,9),true,(366763/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(437283/1000000)⟩, ⟨areaIndex (2,5,8),true,(396297/1000000)⟩, ⟨areaIndex (2,4,9),true,(410577/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(166209/500000)⟩, ⟨areaIndex (2,3,5),true,(3903/5000)⟩, ⟨areaIndex (2,3,4),true,(5873/8000)⟩,
   ⟨areaIndex (1,8,9),true,(2063/6250)⟩, ⟨areaIndex (1,3,8),true,(317789/1000000)⟩, ⟨areaIndex (1,3,5),true,(196601/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 43,[51, 2, 13, 315, 257],⟨areaIndex (0,3,9),true,(62089/250000)⟩⟩, .regular ⟨.polynomial 73,[39, 3, 12, 316, 258],⟨areaIndex (1,3,9),true,(19251/125000)⟩⟩,
   .regular ⟨.polynomial 74,[340, 304, 333, 8, 31],⟨areaIndex (2,4,5),true,(112407/1000000)⟩⟩, .regular ⟨.polynomial 48,[323, 304, 47, 305, 48],⟨areaIndex (4,5,9),true,(132523/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[344, 11, 17, 41, 297],⟨areaIndex (0,2,5),true,(72979/500000)⟩⟩, .regular ⟨.polynomial 50,[327, 316, 324, 64, 22],⟨areaIndex (1,2,7),true,(139633/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[53, 73, 16, 12, 51],⟨areaIndex (2,3,8),true,(297833/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 308, 16, 74, 52],⟨areaIndex (3,8,9),true,(27911/200000)⟩⟩,
   .regular ⟨.polynomial 68,[1, 310, 14, 313, 33],⟨areaIndex (3,4,8),true,(113679/1000000)⟩⟩, .regular ⟨.polynomial 52,[311, 7, 310, 20, 5, 19, 303],⟨areaIndex (5,8,9),true,(72443/500000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 67, 339, 22, 9, 74, 302],⟨areaIndex (0,3,7),true,(169451/1000000)⟩⟩, .regular ⟨.polynomial 11,[19, 330, 2, 5, 17, 333, 54],⟨areaIndex (1,4,7),true,(269799/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(269799/1000000)⟩, ⟨areaIndex (0,3,7),true,(169451/1000000)⟩, ⟨areaIndex (5,8,9),true,(72443/500000)⟩,
   ⟨areaIndex (3,4,8),true,(113679/1000000)⟩, ⟨areaIndex (3,8,9),true,(27911/200000)⟩, ⟨areaIndex (2,3,8),true,(297833/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(139633/1000000)⟩, ⟨areaIndex (0,2,5),true,(72979/500000)⟩, ⟨areaIndex (4,5,9),true,(132523/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(112407/1000000)⟩, ⟨areaIndex (1,3,9),true,(19251/125000)⟩, ⟨areaIndex (0,3,9),true,(62089/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 69,[19, 331, 317, 6, 16, 334, 55],⟨areaIndex (1,5,7),true,(143547/500000)⟩⟩, .regular ⟨.polynomial 70,[15, 7, 16, 335, 328, 0, 270],⟨areaIndex (1,7,9),true,(130737/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[28, 327, 63, 8, 71, 73, 308],⟨areaIndex (0,2,7),true,(132821/1000000)⟩⟩, .regular ⟨.polynomial 13,[324, 9, 335, 74, 26, 328, 309],⟨areaIndex (2,5,7),true,(31023/250000)⟩⟩,
   .regular ⟨.polynomial 14,[28, 327, 7, 10, 26, 329, 61],⟨areaIndex (2,3,7),true,(123261/500000)⟩⟩, .regular ⟨.polynomial 56,[65, 322, 23, 28, 64, 326, 274],⟨areaIndex (1,4,8),true,(339751/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[338, 7, 349, 340, 358, 53, 42],⟨areaIndex (0,1,4),true,(29949/250000)⟩⟩, .regular ⟨.polynomial 57,[70, 321, 32, 25, 14, 10, 276],⟨areaIndex (0,4,8),true,(43249/200000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 349, 69, 6, 1, 36, 319],⟨areaIndex (4,7,9),true,(100251/500000)⟩⟩, .regular ⟨.polynomial 17,[32, 350, 34, 7, 361, 37, 320],⟨areaIndex (5,7,9),true,(491/2500)⟩⟩,
   .regular ⟨.polynomial 19,[23, 11, 344],⟨areaIndex (0,1,3),true,(394469/1000000)⟩⟩, .regular ⟨.polynomial 79,[8, 12, 6],⟨areaIndex (0,2,3),true,(274397/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(274397/500000)⟩, ⟨areaIndex (0,1,3),true,(394469/1000000)⟩, ⟨areaIndex (5,7,9),true,(491/2500)⟩,
   ⟨areaIndex (4,7,9),true,(100251/500000)⟩, ⟨areaIndex (0,4,8),true,(43249/200000)⟩, ⟨areaIndex (0,1,4),true,(29949/250000)⟩,
   ⟨areaIndex (1,4,8),true,(339751/1000000)⟩, ⟨areaIndex (2,3,7),true,(123261/500000)⟩, ⟨areaIndex (2,5,7),true,(31023/250000)⟩,
   ⟨areaIndex (0,2,7),true,(132821/1000000)⟩, ⟨areaIndex (1,7,9),true,(130737/1000000)⟩, ⟨areaIndex (1,5,7),true,(143547/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[356, 4, 15],⟨areaIndex (0,3,4),true,(105731/250000)⟩⟩, .regular ⟨.polynomial 87,[72, 47, 18],⟨areaIndex (1,2,3),true,(48221/250000)⟩⟩,
   .regular ⟨.polynomial 80,[20, 14, 41],⟨areaIndex (1,2,4),true,(229229/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 346, 338],⟨areaIndex (1,2,8),true,(325633/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[38, 10, 19],⟨areaIndex (1,3,4),true,(771219/1000000)⟩⟩, .regular ⟨.polynomial 22,[323, 39, 20],⟨areaIndex (1,4,8),false,(462837/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[352, 17, 64],⟨areaIndex (1,3,5),true,(805377/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 17, 10],⟨areaIndex (1,4,9),true,(300519/500000)⟩⟩,
   .regular ⟨.polynomial 24,[345, 32, 11],⟨areaIndex (2,4,9),true,(426017/1000000)⟩⟩, .regular ⟨.polynomial 25,[17, 344, 64],⟨areaIndex (2,5,8),true,(400227/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[25, 26, 335],⟨areaIndex (3,4,9),true,(173117/500000)⟩⟩, .regular ⟨.polynomial 27,[340, 27, 25],⟨areaIndex (3,5,9),true,(377441/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(377441/1000000)⟩, ⟨areaIndex (3,4,9),true,(173117/500000)⟩, ⟨areaIndex (2,5,8),true,(400227/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(426017/1000000)⟩, ⟨areaIndex (1,4,9),true,(300519/500000)⟩, ⟨areaIndex (1,3,5),true,(805377/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(462837/1000000)⟩, ⟨areaIndex (1,3,4),true,(771219/1000000)⟩, ⟨areaIndex (1,2,8),true,(325633/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(229229/1000000)⟩, ⟨areaIndex (1,2,3),true,(48221/250000)⟩, ⟨areaIndex (0,3,4),true,(105731/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[10],⟨areaIndex (1,2,5),true,(48221/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[334, 23, 366, 38, 12, 8, 2],⟨areaIndex (3,4,7),true,(421229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[335, 24, 367, 39, 51, 7, 2],⟨areaIndex (3,5,7),true,(110357/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[336, 25, 368, 40, 371, 49, 31],⟨areaIndex (3,7,8),true,(133943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[337, 26, 369, 41, 20, 22, 341],⟨areaIndex (4,7,8),true,(152119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[337, 41, 370, 26, 64, 7, 31],⟨areaIndex (5,7,8),true,(191613/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[336, 4, 30, 364, 336],⟨areaIndex (1,4,7),false,(95019/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[337, 34, 25, 53, 16, 334],⟨areaIndex (2,4,8),false,(83521/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[338, 35, 26, 54, 369, 359, 11],⟨areaIndex (2,8,9),true,(26417/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,9, true⟩,[339, 36, 27, 55, 43, 10],⟨areaIndex (3,8,9),true,(142609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,5, false⟩,[339, 351, 67, 56, 9, 303],⟨areaIndex (2,5,8),false,(2563/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,1, false⟩,[69, 7, 366, 369, 24, 66],⟨areaIndex (0,1,7),true,(67547/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(67547/500000)⟩, ⟨areaIndex (2,5,8),false,(2563/5000)⟩, ⟨areaIndex (3,8,9),true,(142609/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(26417/125000)⟩, ⟨areaIndex (2,4,8),false,(83521/200000)⟩, ⟨areaIndex (1,4,7),false,(95019/250000)⟩,
   ⟨areaIndex (5,7,8),true,(191613/1000000)⟩, ⟨areaIndex (4,7,8),true,(152119/1000000)⟩, ⟨areaIndex (3,7,8),true,(133943/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(110357/250000)⟩, ⟨areaIndex (3,4,7),true,(421229/1000000)⟩, ⟨areaIndex (1,2,5),true,(48221/250000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[339, 10, 361, 31, 305, 357],⟨areaIndex (3,5,7),false,(261847/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[340, 40, 55, 42, 44, 62, 380],⟨areaIndex (0,5,8),true,(216813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[341, 41, 56, 43, 24, 344],⟨areaIndex (1,3,8),false,(25421/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[308, 356, 17, 44, 393, 28, 391],⟨areaIndex (0,1,8),true,(226027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[309, 357, 18, 45, 309],⟨areaIndex (2,3,8),false,(413773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[9, 12, 364, 366, 20, 8],⟨areaIndex (2,7,9),true,(141937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[10, 13, 365, 367, 1, 45],⟨areaIndex (3,7,8),false,(51041/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[11, 14, 366, 368, 370, 20, 9],⟨areaIndex (3,7,9),true,(80221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 14, 367, 40, 53, 12],⟨areaIndex (2,4,7),false,(165343/1000000)⟩⟩, .regular ⟨.polynomial 63,[9, 46, 379],⟨areaIndex (0,1,3),true,(79509/200000)⟩⟩,
   .regular ⟨.polynomial 35,[390, 8, 363],⟨areaIndex (0,3,5),true,(402813/1000000)⟩⟩, .regular ⟨.polynomial 81,[381, 47, 21],⟨areaIndex (1,3,4),true,(196007/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(196007/250000)⟩, ⟨areaIndex (0,3,5),true,(402813/1000000)⟩, ⟨areaIndex (0,1,3),true,(79509/200000)⟩,
   ⟨areaIndex (2,4,7),false,(165343/1000000)⟩, ⟨areaIndex (3,7,9),true,(80221/500000)⟩, ⟨areaIndex (3,7,8),false,(51041/250000)⟩,
   ⟨areaIndex (2,7,9),true,(141937/1000000)⟩, ⟨areaIndex (2,3,8),false,(413773/1000000)⟩, ⟨areaIndex (0,1,8),true,(226027/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(25421/62500)⟩, ⟨areaIndex (0,5,8),true,(216813/1000000)⟩, ⟨areaIndex (3,5,7),false,(261847/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 82,[382, 47, 21],⟨areaIndex (1,3,5),true,(410761/500000)⟩⟩, .regular ⟨.polynomial 36,[383, 380, 21],⟨areaIndex (1,3,8),true,(319943/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[45, 375, 24],⟨areaIndex (2,3,4),true,(760751/1000000)⟩⟩, .regular ⟨.polynomial 72,[46, 47, 24],⟨areaIndex (2,3,5),true,(406021/500000)⟩⟩,
   .regular ⟨.polynomial 37,[377, 375, 23],⟨areaIndex (2,4,8),true,(338119/1000000)⟩⟩, .regular ⟨.polynomial 38,[378, 11, 44],⟨areaIndex (2,4,9),true,(435439/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[50, 377, 24],⟨areaIndex (2,5,8),true,(81741/200000)⟩⟩, .regular ⟨.polynomial 66,[51, 13, 45],⟨areaIndex (2,5,9),true,(462429/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[59, 22, 369],⟨areaIndex (3,4,9),true,(43661/125000)⟩⟩, .regular ⟨.polynomial 40,[374, 23, 59],⟨areaIndex (3,5,9),true,(76099/200000)⟩⟩,
   .regular ⟨.polynomial 85,[12, 389, 18, 392, 19],⟨areaIndex (0,1,7),true,(142579/1000000)⟩⟩, .regular ⟨.polynomial 86,[384, 26, 5, 382, 27],⟨areaIndex (2,7,9),true,(28807/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(28807/200000)⟩, ⟨areaIndex (0,1,7),true,(142579/1000000)⟩, ⟨areaIndex (3,5,9),true,(76099/200000)⟩,
   ⟨areaIndex (3,4,9),true,(43661/125000)⟩, ⟨areaIndex (2,5,9),true,(462429/1000000)⟩, ⟨areaIndex (2,5,8),true,(81741/200000)⟩,
   ⟨areaIndex (2,4,9),true,(435439/1000000)⟩, ⟨areaIndex (2,4,8),true,(338119/1000000)⟩, ⟨areaIndex (2,3,5),true,(406021/500000)⟩,
   ⟨areaIndex (2,3,4),true,(760751/1000000)⟩, ⟨areaIndex (1,3,8),true,(319943/1000000)⟩, ⟨areaIndex (1,3,5),true,(410761/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 43,[48, 2, 13, 387, 329],⟨areaIndex (0,3,9),true,(135763/500000)⟩⟩, .regular ⟨.polynomial 73,[47, 3, 12, 388, 330],⟨areaIndex (1,3,9),true,(5161/31250)⟩⟩,
   .regular ⟨.polynomial 89,[47, 376, 394, 9, 44],⟨areaIndex (2,4,5),true,(61637/500000)⟩⟩, .regular ⟨.polynomial 48,[395, 376, 43, 377, 45],⟨areaIndex (4,5,9),true,(142007/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[416, 12, 17, 39, 369],⟨areaIndex (0,2,5),true,(154737/1000000)⟩⟩, .regular ⟨.polynomial 50,[399, 388, 396, 60, 22],⟨areaIndex (1,2,7),true,(154657/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[400, 37, 397, 40, 35],⟨areaIndex (3,7,8),true,(140291/1000000)⟩⟩, .regular ⟨.polynomial 75,[51, 70, 17, 14, 49],⟨areaIndex (2,3,8),true,(313709/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[0, 382, 15, 385, 33],⟨areaIndex (3,4,8),true,(118259/1000000)⟩⟩, .regular ⟨.polynomial 52,[383, 7, 382, 20, 5, 19, 375],⟨areaIndex (5,8,9),true,(153409/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 63, 411, 22, 9, 70, 374],⟨areaIndex (0,3,7),true,(184939/1000000)⟩⟩, .regular ⟨.polynomial 11,[20, 402, 2, 5, 18, 405, 40],⟨areaIndex (2,3,8),true,(317001/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(317001/1000000)⟩, ⟨areaIndex (0,3,7),true,(184939/1000000)⟩, ⟨areaIndex (5,8,9),true,(153409/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(118259/1000000)⟩, ⟨areaIndex (2,3,8),true,(313709/1000000)⟩, ⟨areaIndex (3,7,8),true,(140291/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154657/1000000)⟩, ⟨areaIndex (0,2,5),true,(154737/1000000)⟩, ⟨areaIndex (4,5,9),true,(142007/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(61637/500000)⟩, ⟨areaIndex (1,3,9),true,(5161/31250)⟩, ⟨areaIndex (0,3,9),true,(135763/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 11,[21, 403, 3, 6, 19, 406, 31],⟨areaIndex (1,4,7),true,(58237/200000)⟩⟩, .regular ⟨.polynomial 69,[21, 404, 390, 7, 18, 407, 32],⟨areaIndex (1,5,7),true,(309137/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[16, 8, 18, 408, 401, 0, 343],⟨areaIndex (1,7,9),true,(143993/1000000)⟩⟩, .regular ⟨.polynomial 91,[6, 0, 388, 409, 18, 406, 44],⟨areaIndex (3,8,9),true,(6121/40000)⟩⟩,
   .regular ⟨.polynomial 55,[27, 23, 393, 61, 26, 13, 379],⟨areaIndex (1,5,8),true,(196089/500000)⟩⟩, .regular ⟨.polynomial 77,[31, 402, 64, 11, 70, 72, 383],⟨areaIndex (0,2,7),true,(73751/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 401, 9, 12, 28, 403, 60],⟨areaIndex (2,3,7),true,(130671/500000)⟩⟩, .regular ⟨.polynomial 92,[411, 402, 393, 13, 2, 404, 61],⟨areaIndex (2,5,7),true,(26223/200000)⟩⟩,
   .regular ⟨.polynomial 56,[65, 397, 27, 31, 64, 401, 349],⟨areaIndex (1,4,8),true,(363147/1000000)⟩⟩, .regular ⟨.polynomial 78,[413, 10, 424, 415, 433, 55, 44],⟨areaIndex (0,1,4),true,(32161/250000)⟩⟩,
   .regular ⟨.polynomial 57,[70, 396, 35, 29, 17, 13, 351],⟨areaIndex (0,4,8),true,(22661/100000)⟩⟩, .regular ⟨.polynomial 71,[37, 393, 389],⟨areaIndex (0,3,4),false,(789019/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(789019/1000000)⟩, ⟨areaIndex (0,4,8),true,(22661/100000)⟩, ⟨areaIndex (0,1,4),true,(32161/250000)⟩,
   ⟨areaIndex (1,4,8),true,(363147/1000000)⟩, ⟨areaIndex (2,5,7),true,(26223/200000)⟩, ⟨areaIndex (2,3,7),true,(130671/500000)⟩,
   ⟨areaIndex (0,2,7),true,(73751/500000)⟩, ⟨areaIndex (1,5,8),true,(196089/500000)⟩, ⟨areaIndex (3,8,9),true,(6121/40000)⟩,
   ⟨areaIndex (1,7,9),true,(143993/1000000)⟩, ⟨areaIndex (1,5,7),true,(309137/1000000)⟩, ⟨areaIndex (1,4,7),true,(58237/200000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[428, 1, 15],⟨areaIndex (0,3,4),true,(437869/1000000)⟩⟩, .regular ⟨.polynomial 80,[19, 12, 40],⟨areaIndex (1,2,4),true,(280499/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[20, 417, 409],⟨areaIndex (1,2,8),true,(340657/1000000)⟩⟩, .regular ⟨.polynomial 93,[421, 14, 61],⟨areaIndex (1,3,4),true,(402707/500000)⟩⟩,
   .regular ⟨.polynomial 88,[422, 14, 61],⟨areaIndex (1,3,5),true,(168713/200000)⟩⟩, .regular ⟨.polynomial 94,[423, 420, 22],⟨areaIndex (1,3,8),true,(326291/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[359, 18, 407],⟨areaIndex (2,5,8),false,(496999/1000000)⟩⟩, .regular ⟨.polynomial 25,[11, 414, 61],⟨areaIndex (2,5,8),true,(25983/62500)⟩⟩,
   .regular ⟨.polynomial 26,[23, 16, 405],⟨areaIndex (3,4,9),true,(91071/250000)⟩⟩, .regular ⟨.polynomial 27,[410, 17, 23],⟨areaIndex (3,5,9),true,(199717/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[403, 19, 435, 35, 9, 6, 1],⟨areaIndex (3,4,7),true,(221207/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,5, false⟩,[404, 20, 436, 36, 48, 6, 1],⟨areaIndex (3,5,7),true,(92537/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(92537/200000)⟩, ⟨areaIndex (3,4,7),true,(221207/500000)⟩, ⟨areaIndex (3,5,9),true,(199717/500000)⟩,
   ⟨areaIndex (3,4,9),true,(91071/250000)⟩, ⟨areaIndex (2,5,8),true,(25983/62500)⟩, ⟨areaIndex (2,5,8),false,(496999/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(326291/1000000)⟩, ⟨areaIndex (1,3,5),true,(168713/200000)⟩, ⟨areaIndex (1,3,4),true,(402707/500000)⟩,
   ⟨areaIndex (1,2,8),true,(340657/1000000)⟩, ⟨areaIndex (1,2,4),true,(280499/1000000)⟩, ⟨areaIndex (0,3,4),true,(437869/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[405, 21, 437, 37, 13, 15, 409],⟨areaIndex (4,7,8),true,(10009/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[405, 37, 438, 19, 440, 34, 33],⟨areaIndex (4,5,7),true,(6717/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[404, 3, 25, 432, 408, 14],⟨areaIndex (0,4,7),false,(23061/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,4, false⟩,[405, 4, 26, 433, 405],⟨areaIndex (1,4,7),false,(358891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[406, 31, 19, 10, 406],⟨areaIndex (1,4,8),false,(89951/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,4, false⟩,[407, 32, 20, 11, 15, 404],⟨areaIndex (2,4,8),false,(12407/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[408, 33, 21, 12, 408],⟨areaIndex (3,4,8),false,(204867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[372, 7, 23, 24, 372],⟨areaIndex (2,3,7),false,(783/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[373, 421, 12, 32, 373],⟨areaIndex (2,3,8),false,(6223/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[3, 8, 428, 430, 408, 2],⟨areaIndex (3,4,7),false,(126699/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,8, true⟩,[4, 9, 429, 431, 1, 37],⟨areaIndex (3,7,8),false,(183987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,5,8, false⟩,[5, 10, 430, 432, 16, 421],⟨areaIndex (5,7,8),false,(121189/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(121189/500000)⟩, ⟨areaIndex (3,7,8),false,(183987/1000000)⟩, ⟨areaIndex (3,4,7),false,(126699/250000)⟩,
   ⟨areaIndex (2,3,8),false,(6223/15625)⟩, ⟨areaIndex (2,3,7),false,(783/2500)⟩, ⟨areaIndex (3,4,8),false,(204867/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(12407/31250)⟩, ⟨areaIndex (1,4,8),false,(89951/200000)⟩, ⟨areaIndex (1,4,7),false,(358891/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(23061/50000)⟩, ⟨areaIndex (4,5,7),true,(6717/62500)⟩, ⟨areaIndex (4,7,8),true,(10009/62500)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.support 96 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (20164/15625)⟩ [2, 9] ⟨areaIndex (0,3,4),false,(394331/500000)⟩, .regular ⟨.polynomial 81,[443, 36, 14],⟨areaIndex (1,3,4),true,(826599/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[444, 36, 14],⟨areaIndex (1,3,5),true,(432411/500000)⟩⟩, .regular ⟨.polynomial 37,[436, 434, 14],⟨areaIndex (2,4,8),true,(10817/31250)⟩⟩,
   .regular ⟨.polynomial 97,[30, 433, 455, 2, 3],⟨areaIndex (1,4,5),true,(112643/1000000)⟩⟩, .regular ⟨.polynomial 50,[447, 436, 444, 34, 6],⟨areaIndex (1,2,7),true,(179109/1000000)⟩⟩,
   .regular ⟨.polynomial 90,[448, 17, 445, 19, 14],⟨areaIndex (3,7,8),true,(156141/1000000)⟩⟩, .regular ⟨.polynomial 98,[36, 17, 440, 19, 9],⟨areaIndex (2,5,7),true,(5613/40000)⟩⟩,
   .regular ⟨.polynomial 99,[0, 1, 439, 20, 8],⟨areaIndex (2,3,7),true,(267929/1000000)⟩⟩, .regular ⟨.polynomial 75,[30, 48, 27, 5, 16],⟨areaIndex (2,3,8),true,(68139/200000)⟩⟩,
   .regular ⟨.polynomial 68,[0, 432, 6, 435, 27],⟨areaIndex (3,4,8),true,(128523/1000000)⟩⟩, .regular ⟨.polynomial 13,[440, 5, 6, 2, 8, 444, 425],⟨areaIndex (2,5,7),true,(142307/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(142307/1000000)⟩, ⟨areaIndex (3,4,8),true,(128523/1000000)⟩, ⟨areaIndex (2,3,8),true,(68139/200000)⟩,
   ⟨areaIndex (2,3,7),true,(267929/1000000)⟩, ⟨areaIndex (2,5,7),true,(5613/40000)⟩, ⟨areaIndex (3,7,8),true,(156141/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(179109/1000000)⟩, ⟨areaIndex (1,4,5),true,(112643/1000000)⟩, ⟨areaIndex (2,4,8),true,(10817/31250)⟩,
   ⟨areaIndex (1,3,5),true,(432411/500000)⟩, ⟨areaIndex (1,3,4),true,(826599/1000000)⟩, ⟨areaIndex (0,3,4),false,(394331/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 14,[10, 443, 1, 6, 30, 445, 19],⟨areaIndex (2,3,7),true,(36197/125000)⟩⟩, .regular ⟨.polynomial 100,[10, 444, 438, 7, 31, 1, 17],⟨areaIndex (1,5,8),true,(229117/500000)⟩⟩,
   .regular ⟨.polynomial 92,[9, 445, 436, 8, 0, 447, 21],⟨areaIndex (2,5,7),true,(155081/1000000)⟩⟩, .regular ⟨.polynomial 101,[2, 0, 27],⟨areaIndex (2,3,5),true,(453671/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(453671/500000)⟩, ⟨areaIndex (2,5,7),true,(155081/1000000)⟩, ⟨areaIndex (1,5,8),true,(229117/500000)⟩,
   ⟨areaIndex (2,3,7),true,(36197/125000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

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
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  exact false_of_endpoints (l := 0) (u := 393)
    (index := areaIndex (2,3,5)) (low := (453671/500000))
    (high := (907/1000)) hb36
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmppmppmStage0
