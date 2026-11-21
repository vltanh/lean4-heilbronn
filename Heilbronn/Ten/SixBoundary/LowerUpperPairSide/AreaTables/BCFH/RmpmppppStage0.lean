module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(716239/1000000)), ((21139/200000),(570427/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((141819/1000000),(371153/500000)), ((119863/1000000),(41059/62500)), ((55537/500000),(149869/200000)), ((35959/100000),(896671/1000000)), ((71/100),(1)), ((119863/1000000),(8679/12500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(1356819391/1562500000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩,
   ⟨areaIndex (1,5,9),false,(2419227881/2500000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(884409510097/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(142784454259/200000000000)⟩, ⟨areaIndex (0,1,4),false,(15865695297/20000000000)⟩,
   ⟨areaIndex (0,1,3),false,(825054224947/1000000000000)⟩, ⟨areaIndex (0,1,2),false,(277858473899/500000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(2947199/20000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (1356819391/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (2419227881/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (884409510097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (142784454259/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (15865695297/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (825054224947/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (277858473899/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (2947199/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 4 1 2 5 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 7 0 2 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 7 0 2 5 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 7 2 4 5 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 2 5 0 1 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 7 0 1 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 7 0 1 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,1,2,4)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,1,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,2,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,2,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,4,8,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,3,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (4,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((-1),[(1,2,8),(2,5,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 1) (c := 0) (d := 5) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((1),[(1,2,8),(1,4,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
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

def terms37 : SignedPoly := [((-1),[(1,8,9),(1,4,8)]), ((1023/1000),[(1,8,9)]), ((-1023/1000),[(1,4,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation41 : Relation := .fan (0,1,9) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,2,3) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,9) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (0,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,3,8) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨4,0,1,2,3⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,1,4,5⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 0 7 1 3 5 9

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 7 2 3 4 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 0 8 2 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 9 1 4 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 1 7 0 2 3 4

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 7 0 2 4 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 1 7 0 3 4 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .six 2 7 1 3 5 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 8 0 1 3 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (0,1,2,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,3,7)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,4,7)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,3,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,4,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,4,7,8)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,7,8,9)

def clause71 : Clause := [(relation71.index facts false).getD []]

def terms72 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms73 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause73 : Clause := [(terms73.index facts).getD []]

theorem clause73_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause73).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms73 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms73,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms74 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (0,1,3) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (0,4,9) 8

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .fan (1,3,5) 8

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .fan (1,8,9) 7

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨8,0,3,4,5⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 2 7 0 1 3 5

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .six 2 7 0 1 5 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 2 8 0 5 7 9

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .affine (1,2,4,8)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (1,2,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (2,5,7,9)

def clause89 : Clause := [(relation89.index facts true).getD []]

def terms90 : SignedPoly := [((0),[]), ((1),[(1,2,3)]), ((-1),[(0,1,2)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := S.contact_orders.1
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation91 : Relation := .fan (0,2,4) 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .fan (2,5,8) 7

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨0,1,3,7,9⟩

def clause94 : Clause := [(relation94.index facts false).getD []]

def relation95 : Relation := .plucker ⟨7,0,2,4,5⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,2,5,8⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .plucker ⟨8,0,1,2,5⟩

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .plucker ⟨8,0,1,3,5⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .six 1 8 0 3 4 5

def clause99 : Clause := [(relation99.index facts false).getD []]

def relation100 : Relation := .affine (0,2,4,7)

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .affine (1,2,5,7)

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .affine (2,4,5,8)

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .affine (2,5,7,8)

def clause103 : Clause := [(relation103.index facts true).getD []]

def terms104 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause104 : Clause := [(terms104.index facts).getD []]

theorem clause104_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause104).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms104 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms104,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation105 : Relation := .fan (1,4,8) 7

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨3,0,4,7,9⟩

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause108 : Clause := [(relation108.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   clause72_holds S hs,
   clause73_holds S hs,
   clause74_holds S hs,
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   clause90_holds S hs,
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   clause104_holds S hs,
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 31],⟨areaIndex (0,7,8),false,(38687/200000)⟩⟩, .regular ⟨.polynomial 1,[12, 47, 33],⟨areaIndex (0,1,8),false,(84257/200000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 58, 48],⟨areaIndex (1,4,8),false,(121457/200000)⟩⟩, .regular ⟨.polynomial 2,[11, 55, 49],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[63, 50, 62, 56, 12],⟨areaIndex (0,1,8),true,(114723/500000)⟩⟩, .regular ⟨.polynomial 3,[3, 13, 64, 51, 63],⟨areaIndex (0,2,8),false,(52269/100000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 37, 1, 39, 3],⟨areaIndex (0,1,7),true,(141417/1000000)⟩⟩, .regular ⟨.polynomial 5,[66, 30, 61, 47, 1],⟨areaIndex (1,2,5),true,(49641/500000)⟩⟩,
   .regular ⟨.polynomial 6,[63, 34, 59, 36, 17],⟨areaIndex (2,4,9),true,(22067/200000)⟩⟩, .regular ⟨.polynomial 7,[36, 28, 35, 29, 11],⟨areaIndex (3,5,9),true,(128547/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[58, 42, 56, 44, 21],⟨areaIndex (4,5,8),true,(28517/250000)⟩⟩, .regular ⟨.polynomial 9,[68, 38, 61, 3, 16],⟨areaIndex (0,2,5),true,(93157/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(93157/1000000)⟩, ⟨areaIndex (4,5,8),true,(28517/250000)⟩, ⟨areaIndex (3,5,9),true,(128547/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(22067/200000)⟩, ⟨areaIndex (1,2,5),true,(49641/500000)⟩, ⟨areaIndex (0,1,7),true,(141417/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(52269/100000)⟩, ⟨areaIndex (0,1,8),true,(114723/500000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(121457/200000)⟩, ⟨areaIndex (0,1,8),false,(84257/200000)⟩, ⟨areaIndex (0,7,8),false,(38687/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[5, 34, 65, 43, 11],⟨areaIndex (1,2,7),true,(112703/1000000)⟩⟩, .regular ⟨.polynomial 11,[66, 28, 60, 35, 12],⟨areaIndex (2,4,7),true,(3577/20000)⟩⟩,
   .regular ⟨.polynomial 12,[63, 46, 60, 50, 12],⟨areaIndex (3,4,8),true,(6159/50000)⟩⟩, .regular ⟨.polynomial 13,[61, 44, 56, 47, 13],⟨areaIndex (4,8,9),true,(6159/50000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 62, 39, 74, 56, 64, 24],⟨areaIndex (1,5,8),true,(259541/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 59, 7, 70, 43, 62, 17],⟨areaIndex (0,3,7),true,(98053/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 49, 64, 5, 70, 51, 14],⟨areaIndex (0,1,7),true,(39629/200000)⟩⟩, .regular ⟨.polynomial 17,[7, 50, 42, 0, 63, 6, 13],⟨areaIndex (1,5,7),true,(142393/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 0, 40, 7, 47, 53, 21],⟨areaIndex (1,3,7),true,(104229/1000000)⟩⟩, .regular ⟨.polynomial 19,[46, 52, 10, 8, 44, 54, 17],⟨areaIndex (1,5,7),true,(40561/200000)⟩⟩,
   .regular ⟨.polynomial 20,[20, 23, 54, 10, 68, 14, 80],⟨areaIndex (2,5,8),false,(484397/1000000)⟩⟩, .regular ⟨.polynomial 20,[81, 46, 55, 11, 69, 15, 24],⟨areaIndex (0,1,8),true,(259591/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(259591/1000000)⟩, ⟨areaIndex (2,5,8),false,(484397/1000000)⟩, ⟨areaIndex (1,5,7),true,(40561/200000)⟩,
   ⟨areaIndex (1,3,7),true,(104229/1000000)⟩, ⟨areaIndex (1,5,7),true,(142393/1000000)⟩, ⟨areaIndex (0,1,7),true,(39629/200000)⟩,
   ⟨areaIndex (0,3,7),true,(98053/1000000)⟩, ⟨areaIndex (1,5,8),true,(259541/1000000)⟩, ⟨areaIndex (4,8,9),true,(6159/50000)⟩,
   ⟨areaIndex (3,4,8),true,(6159/50000)⟩, ⟨areaIndex (2,4,7),true,(3577/20000)⟩, ⟨areaIndex (1,2,7),true,(112703/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 21,[82, 48, 72, 11, 81, 10, 28],⟨areaIndex (0,2,7),true,(3249/31250)⟩⟩, .regular ⟨.polynomial 22,[83, 47, 57, 0, 71, 12, 23],⟨areaIndex (2,4,7),true,(30867/125000)⟩⟩,
   .regular ⟨.polynomial 23,[54, 40, 46, 48, 53, 41, 27],⟨areaIndex (3,7,8),true,(19103/200000)⟩⟩, .regular ⟨.polynomial 24,[40, 85, 35],⟨areaIndex (1,2,4),false,(371647/500000)⟩⟩,
   .regular ⟨.polynomial 25,[39, 4, 74],⟨areaIndex (1,4,8),false,(220347/500000)⟩⟩, .regular ⟨.polynomial 26,[4, 72, 51],⟨areaIndex (0,2,8),true,(18123/62500)⟩⟩,
   .regular ⟨.polynomial 27,[5, 72, 51],⟨areaIndex (0,2,9),true,(18123/62500)⟩⟩, .regular ⟨.polynomial 28,[80, 77, 16],⟨areaIndex (0,3,4),true,(15459/50000)⟩⟩,
   .regular ⟨.polynomial 29,[78, 73, 16],⟨areaIndex (0,4,9),true,(15459/50000)⟩⟩, .regular ⟨.polynomial 30,[20, 64, 55],⟨areaIndex (1,2,8),true,(298703/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[39, 17, 52],⟨areaIndex (1,3,8),false,(63763/100000)⟩⟩, .regular ⟨.polynomial 32,[14, 66, 8],⟨areaIndex (1,3,8),true,(36593/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(36593/125000)⟩, ⟨areaIndex (1,3,8),false,(63763/100000)⟩, ⟨areaIndex (1,2,8),true,(298703/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(15459/50000)⟩, ⟨areaIndex (0,3,4),true,(15459/50000)⟩, ⟨areaIndex (0,2,9),true,(18123/62500)⟩,
   ⟨areaIndex (0,2,8),true,(18123/62500)⟩, ⟨areaIndex (1,4,8),false,(220347/500000)⟩, ⟨areaIndex (1,2,4),false,(371647/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19103/200000)⟩, ⟨areaIndex (2,4,7),true,(30867/125000)⟩, ⟨areaIndex (0,2,7),true,(3249/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 33,[25, 51, 50],⟨areaIndex (4,5,7),true,(75017/250000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 14] ⟨areaIndex (1,2,5),true,(31453/200000)⟩,
   .support 35 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [4, 9] ⟨areaIndex (1,2,4),true,(6801/40000)⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [5, 4] ⟨areaIndex (1,2,3),true,(112523/1000000)⟩,
   .support 37 ⟨areaIndex (1,8,9), areaIndex (1,4,8), areaIndex (1,4,9), (1023/1000)⟩ [69, 11] ⟨areaIndex (1,4,9),true,(15881/100000)⟩, .regular ⟨.polynomial 38,[61],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[69],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 39,[68],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,9, false⟩,[55, 77, 91, 25, 13, 83, 35],⟨areaIndex (2,7,9),true,(120421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[56, 77, 91, 21, 104, 53],⟨areaIndex (0,2,8),false,(457271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[57, 78, 92, 22, 59, 18],⟨areaIndex (1,2,8),false,(73773/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[58, 79, 93, 23, 104, 51],⟨areaIndex (1,5,8),false,(217733/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(217733/500000)⟩, ⟨areaIndex (1,2,8),false,(73773/125000)⟩, ⟨areaIndex (0,2,8),false,(457271/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120421/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,4,9),true,(15881/100000)⟩, ⟨areaIndex (1,2,3),true,(112523/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(6801/40000)⟩, ⟨areaIndex (1,2,5),true,(31453/200000)⟩, ⟨areaIndex (4,5,7),true,(75017/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[59, 80, 94, 24, 103, 9],⟨areaIndex (2,4,8),true,(132007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[60, 81, 95, 25, 37, 11, 50],⟨areaIndex (2,5,8),false,(208487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[61, 82, 96, 26, 18, 88],⟨areaIndex (3,4,8),true,(63007/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[62, 83, 97, 27, 18, 10],⟨areaIndex (4,8,9),true,(127357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[62, 82, 94, 33, 101, 16, 68],⟨areaIndex (3,7,8),true,(119019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[61, 4, 99, 23, 64, 14],⟨areaIndex (1,4,8),false,(26921/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 76, 97, 29, 21, 45, 2],⟨areaIndex (4,7,9),true,(77323/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[62, 4, 101, 104, 97, 72, 0],⟨areaIndex (7,8,9),true,(100617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[9, 78, 87, 43, 114, 111, 102],⟨areaIndex (0,4,7),true,(35301/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[22, 4, 88, 36, 114, 107, 101],⟨areaIndex (0,5,7),true,(1877/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,1,3, false⟩,[62, 21, 36, 91, 96, 95],⟨areaIndex (1,3,7),true,(107111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[63, 48, 42, 91, 19, 87, 86],⟨areaIndex (2,3,8),true,(74571/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(74571/250000)⟩, ⟨areaIndex (1,3,7),true,(107111/1000000)⟩, ⟨areaIndex (0,5,7),true,(1877/15625)⟩,
   ⟨areaIndex (0,4,7),true,(35301/125000)⟩, ⟨areaIndex (7,8,9),true,(100617/1000000)⟩, ⟨areaIndex (4,7,9),true,(77323/500000)⟩,
   ⟨areaIndex (1,4,8),false,(26921/62500)⟩, ⟨areaIndex (3,7,8),true,(119019/1000000)⟩, ⟨areaIndex (4,8,9),true,(127357/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(63007/500000)⟩, ⟨areaIndex (2,5,8),false,(208487/500000)⟩, ⟨areaIndex (2,4,8),true,(132007/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,0,1, false⟩,[6, 75, 91, 93, 118, 36],⟨areaIndex (0,1,7),true,(205889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,3, false⟩,[7, 76, 92, 94, 73, 29, 110],⟨areaIndex (0,3,7),false,(190973/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,1,9, false⟩,[8, 77, 93, 95, 21, 91],⟨areaIndex (1,7,9),true,(94527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[21, 81, 86, 3, 51, 113],⟨areaIndex (0,5,8),true,(47687/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[22, 82, 87, 4, 24, 69],⟨areaIndex (1,3,8),false,(572521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[23, 83, 88, 5, 23],⟨areaIndex (2,3,8),false,(107/200)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[24, 84, 89, 6, 94, 67],⟨areaIndex (2,4,8),false,(483577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[68, 30, 91, 41, 23, 24],⟨areaIndex (3,4,7),false,(6843/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[69, 57, 91, 19, 127, 126, 125],⟨areaIndex (0,1,8),true,(283203/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[70, 58, 92, 20, 25, 26],⟨areaIndex (3,4,8),false,(104579/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 84, 92, 94, 97, 10],⟨areaIndex (2,3,7),true,(110657/500000)⟩⟩, .regular ⟨.polynomial 40,[93, 18],⟨areaIndex (2,3,5),true,(718869/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(718869/1000000)⟩, ⟨areaIndex (2,3,7),true,(110657/500000)⟩, ⟨areaIndex (3,4,8),false,(104579/500000)⟩,
   ⟨areaIndex (0,1,8),true,(283203/1000000)⟩, ⟨areaIndex (3,4,7),false,(6843/25000)⟩, ⟨areaIndex (2,4,8),false,(483577/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(107/200)⟩, ⟨areaIndex (1,3,8),false,(572521/1000000)⟩, ⟨areaIndex (0,5,8),true,(47687/500000)⟩,
   ⟨areaIndex (1,7,9),true,(94527/1000000)⟩, ⟨areaIndex (0,3,7),false,(190973/500000)⟩, ⟨areaIndex (0,1,7),true,(205889/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 1,[83, 3, 118],⟨areaIndex (1,4,8),false,(208541/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 115, 10],⟨areaIndex (0,1,9),true,(49177/125000)⟩⟩,
   .regular ⟨.polynomial 42,[49, 56, 3],⟨areaIndex (0,2,3),true,(84667/200000)⟩⟩, .regular ⟨.polynomial 43,[50, 117, 30],⟨areaIndex (0,2,9),true,(317389/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[125, 122, 25],⟨areaIndex (0,3,4),true,(156007/500000)⟩⟩, .regular ⟨.polynomial 45,[126, 13, 95],⟨areaIndex (0,3,5),true,(140687/500000)⟩⟩,
   .regular ⟨.polynomial 46,[19, 109, 25],⟨areaIndex (1,3,8),true,(31913/100000)⟩⟩, .regular ⟨.polynomial 4,[137, 110, 10, 112, 6],⟨areaIndex (0,1,7),true,(108947/500000)⟩⟩,
   .regular ⟨.polynomial 6,[135, 106, 4, 108, 89],⟨areaIndex (2,4,9),true,(28869/250000)⟩⟩, .regular ⟨.polynomial 47,[6, 100, 4, 107, 37],⟨areaIndex (0,3,9),true,(3492/15625)⟩⟩,
   .regular ⟨.polynomial 7,[10, 101, 108, 102, 38],⟨areaIndex (3,5,9),true,(30843/125000)⟩⟩, .regular ⟨.polynomial 48,[141, 111, 6, 44, 91],⟨areaIndex (1,3,4),true,(76701/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(76701/500000)⟩, ⟨areaIndex (3,5,9),true,(30843/125000)⟩, ⟨areaIndex (0,3,9),true,(3492/15625)⟩,
   ⟨areaIndex (2,4,9),true,(28869/250000)⟩, ⟨areaIndex (0,1,7),true,(108947/500000)⟩, ⟨areaIndex (1,3,8),true,(31913/100000)⟩,
   ⟨areaIndex (0,3,5),true,(140687/500000)⟩, ⟨areaIndex (0,3,4),true,(156007/500000)⟩, ⟨areaIndex (0,2,9),true,(317389/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(84667/200000)⟩, ⟨areaIndex (0,1,9),true,(49177/125000)⟩, ⟨areaIndex (1,4,8),false,(208541/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 49,[95, 14, 130, 0, 116],⟨areaIndex (0,3,4),false,(33973/62500)⟩⟩, .regular ⟨.polynomial 50,[140, 104, 8, 4, 41],⟨areaIndex (0,4,9),true,(328667/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[143, 14, 8, 48, 91],⟨areaIndex (0,2,5),true,(7013/62500)⟩⟩, .regular ⟨.polynomial 51,[0, 105, 9, 110, 45],⟨areaIndex (0,5,8),true,(49029/500000)⟩⟩,
   .regular ⟨.polynomial 10,[8, 110, 63, 119, 87],⟨areaIndex (1,2,7),true,(30949/200000)⟩⟩, .regular ⟨.polynomial 12,[138, 121, 135, 10, 87],⟨areaIndex (3,4,8),true,(132039/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[136, 73, 2, 122, 88],⟨areaIndex (4,5,8),true,(61117/500000)⟩⟩, .regular ⟨.polynomial 53,[61, 109, 140, 114, 25],⟨areaIndex (0,5,8),true,(12363/125000)⟩⟩,
   .regular ⟨.polynomial 54,[141, 107, 138, 39, 22],⟨areaIndex (0,7,8),true,(1473/15625)⟩⟩, .regular ⟨.polynomial 14,[55, 139, 116, 151, 59, 141, 101],⟨areaIndex (1,5,8),true,(267737/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[131, 136, 11, 14, 129, 36, 97],⟨areaIndex (0,3,7),true,(669/5000)⟩⟩, .regular ⟨.polynomial 56,[123, 137, 114, 70, 121, 38, 33],⟨areaIndex (2,4,9),true,(122913/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(122913/1000000)⟩, ⟨areaIndex (0,3,7),true,(669/5000)⟩, ⟨areaIndex (1,5,8),true,(267737/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1473/15625)⟩, ⟨areaIndex (0,5,8),true,(12363/125000)⟩, ⟨areaIndex (4,5,8),true,(61117/500000)⟩,
   ⟨areaIndex (3,4,8),true,(132039/1000000)⟩, ⟨areaIndex (1,2,7),true,(30949/200000)⟩, ⟨areaIndex (0,5,8),true,(49029/500000)⟩,
   ⟨areaIndex (0,2,5),true,(7013/62500)⟩, ⟨areaIndex (0,4,9),true,(328667/1000000)⟩, ⟨areaIndex (0,3,4),false,(33973/62500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 57,[115, 66, 0, 145, 122, 142, 52],⟨areaIndex (0,8,9),true,(38437/250000)⟩⟩, .regular ⟨.polynomial 58,[130, 0, 128, 11, 129, 139, 107],⟨areaIndex (4,7,8),true,(49593/500000)⟩⟩,
   .regular ⟨.polynomial 59,[23, 131, 126, 18, 21, 9, 106],⟨areaIndex (1,3,7),true,(128697/1000000)⟩⟩, .regular ⟨.polynomial 16,[154, 130, 145, 10, 69, 132, 32],⟨areaIndex (0,1,7),true,(218993/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[4, 0, 14, 11, 24, 133, 108],⟨areaIndex (1,7,9),true,(60853/500000)⟩⟩, .regular ⟨.polynomial 61,[24, 132, 147, 2, 150, 134, 31],⟨areaIndex (0,1,7),true,(237309/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[160, 126, 150, 13, 159, 76, 106],⟨areaIndex (0,2,7),true,(57793/500000)⟩⟩, .regular ⟨.polynomial 62,[140, 125, 121, 14, 24, 127, 55],⟨areaIndex (2,3,7),true,(31177/125000)⟩⟩,
   .regular ⟨.polynomial 63,[139, 150, 22, 136, 30, 14, 116],⟨areaIndex (4,8,9),true,(74509/500000)⟩⟩, .regular ⟨.polynomial 64,[36, 59, 71],⟨areaIndex (0,1,2),true,(24927/200000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 11, 7],⟨areaIndex (0,1,3),true,(249903/500000)⟩⟩, .regular ⟨.polynomial 66,[118, 5, 140],⟨areaIndex (0,4,7),false,(7234/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(7234/15625)⟩, ⟨areaIndex (0,1,3),true,(249903/500000)⟩, ⟨areaIndex (0,1,2),true,(24927/200000)⟩,
   ⟨areaIndex (4,8,9),true,(74509/500000)⟩, ⟨areaIndex (2,3,7),true,(31177/125000)⟩, ⟨areaIndex (0,2,7),true,(57793/500000)⟩,
   ⟨areaIndex (0,1,7),true,(237309/1000000)⟩, ⟨areaIndex (1,7,9),true,(60853/500000)⟩, ⟨areaIndex (0,1,7),true,(218993/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(128697/1000000)⟩, ⟨areaIndex (4,7,8),true,(49593/500000)⟩, ⟨areaIndex (0,8,9),true,(38437/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 67,[6, 150, 7],⟨areaIndex (0,1,9),true,(90403/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 16, 131],⟨areaIndex (0,2,8),true,(151429/500000)⟩⟩,
   .regular ⟨.polynomial 27,[7, 152, 65],⟨areaIndex (0,2,9),true,(329007/1000000)⟩⟩, .regular ⟨.polynomial 28,[160, 157, 21],⟨areaIndex (0,3,4),true,(318039/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[161, 20, 130],⟨areaIndex (0,3,5),true,(35613/125000)⟩⟩, .regular ⟨.polynomial 69,[159, 20, 15],⟨areaIndex (0,4,7),true,(143229/500000)⟩⟩,
   .regular ⟨.polynomial 29,[160, 17, 9],⟨areaIndex (0,4,9),true,(197883/500000)⟩⟩, .regular ⟨.polynomial 30,[26, 146, 137],⟨areaIndex (1,2,8),true,(68149/200000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 147, 63],⟨areaIndex (1,3,8),true,(85179/250000)⟩⟩, .regular ⟨.polynomial 70,[150, 148, 19],⟨areaIndex (1,4,8),true,(142593/500000)⟩⟩,
   .regular ⟨.polynomial 71,[149, 17, 62],⟨areaIndex (1,8,9),true,(315323/1000000)⟩⟩, .support 34 ⟨areaIndex (1,2,8), areaIndex (2,5,8), areaIndex (1,2,5), (1023/1000)⟩ [3, 69] ⟨areaIndex (1,2,5),true,(201857/1000000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(201857/1000000)⟩, ⟨areaIndex (1,8,9),true,(315323/1000000)⟩, ⟨areaIndex (1,4,8),true,(142593/500000)⟩,
   ⟨areaIndex (1,3,8),true,(85179/250000)⟩, ⟨areaIndex (1,2,8),true,(68149/200000)⟩, ⟨areaIndex (0,4,9),true,(197883/500000)⟩,
   ⟨areaIndex (0,4,7),true,(143229/500000)⟩, ⟨areaIndex (0,3,5),true,(35613/125000)⟩, ⟨areaIndex (0,3,4),true,(318039/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(329007/1000000)⟩, ⟨areaIndex (0,2,8),true,(151429/500000)⟩, ⟨areaIndex (0,1,9),true,(90403/200000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.support 72 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [6, 35] ⟨areaIndex (0,3,7),true,(134249/1000000)⟩, .support 73 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [53, 13] ⟨areaIndex (0,3,4),false,(500007/1000000)⟩,
   .support 35 ⟨areaIndex (1,2,8), areaIndex (1,4,8), areaIndex (1,2,4), (1023/1000)⟩ [6, 49] ⟨areaIndex (1,2,4),true,(201821/1000000)⟩, .support 36 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [7, 58] ⟨areaIndex (1,2,3),true,(150047/1000000)⟩,
   .support 37 ⟨areaIndex (1,8,9), areaIndex (1,4,8), areaIndex (1,4,9), (1023/1000)⟩ [5, 51] ⟨areaIndex (1,4,9),true,(46691/250000)⟩, .regular ⟨.polynomial 38,[53],⟨areaIndex (3,4,5),false,(281131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[138, 27, 5, 24, 15, 165, 152],⟨areaIndex (2,7,9),true,(129813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[138, 9, 173, 58, 138],⟨areaIndex (0,1,8),false,(415099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[139, 10, 174, 59, 22, 136],⟨areaIndex (0,2,8),false,(13959/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[140, 11, 175, 60, 20, 135],⟨areaIndex (0,8,9),false,(81511/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[141, 12, 176, 61, 187, 134],⟨areaIndex (1,5,8),false,(213933/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[142, 13, 177, 62, 186, 8],⟨areaIndex (2,4,8),true,(273153/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(273153/1000000)⟩, ⟨areaIndex (1,5,8),false,(213933/500000)⟩, ⟨areaIndex (0,8,9),false,(81511/200000)⟩,
   ⟨areaIndex (0,2,8),false,(13959/31250)⟩, ⟨areaIndex (0,1,8),false,(415099/1000000)⟩, ⟨areaIndex (2,7,9),true,(129813/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(281131/1000000)⟩, ⟨areaIndex (1,4,9),true,(46691/250000)⟩, ⟨areaIndex (1,2,3),true,(150047/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(201821/1000000)⟩, ⟨areaIndex (0,3,4),false,(500007/1000000)⟩, ⟨areaIndex (0,3,7),true,(134249/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[143, 14, 178, 63, 45, 12, 133],⟨areaIndex (2,5,8),false,(24831/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[144, 15, 179, 64, 22, 172, 37],⟨areaIndex (2,8,9),true,(188523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[145, 16, 180, 65, 22, 50],⟨areaIndex (3,4,8),true,(132319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[146, 17, 181, 66, 53, 170, 154],⟨areaIndex (3,8,9),true,(13991/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[147, 18, 182, 67, 21, 11],⟨areaIndex (4,8,9),true,(164173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[147, 36, 179, 35, 30, 55],⟨areaIndex (0,3,7),true,(27879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[148, 37, 180, 36, 187, 21, 2],⟨areaIndex (3,7,8),true,(70431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[147, 7, 185, 29, 150, 16],⟨areaIndex (1,4,8),false,(415783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[11, 162, 47, 37, 58, 166, 4],⟨areaIndex (3,7,9),true,(66153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[12, 163, 48, 38, 26, 45, 4],⟨areaIndex (4,7,9),true,(190397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 7, 188, 191, 184, 1, 0],⟨areaIndex (7,8,9),true,(59213/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[78, 4, 174, 44, 200, 30, 51],⟨areaIndex (0,5,7),true,(125499/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(125499/1000000)⟩, ⟨areaIndex (7,8,9),true,(59213/500000)⟩, ⟨areaIndex (4,7,9),true,(190397/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(66153/500000)⟩, ⟨areaIndex (1,4,8),false,(415783/1000000)⟩, ⟨areaIndex (3,7,8),true,(70431/500000)⟩,
   ⟨areaIndex (0,3,7),true,(27879/200000)⟩, ⟨areaIndex (4,8,9),true,(164173/1000000)⟩, ⟨areaIndex (3,8,9),true,(13991/100000)⟩,
   ⟨areaIndex (3,4,8),true,(132319/1000000)⟩, ⟨areaIndex (2,8,9),true,(188523/1000000)⟩, ⟨areaIndex (2,5,8),false,(24831/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[148, 53, 50, 26, 20, 172, 72],⟨areaIndex (2,3,8),true,(317049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,3, false⟩,[5, 47, 176, 178, 157, 33, 194],⟨areaIndex (0,3,7),false,(364029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[104, 164, 169, 1, 59, 33],⟨areaIndex (0,5,8),true,(99143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[105, 165, 170, 2, 23, 152],⟨areaIndex (1,3,8),false,(284337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[149, 57, 171, 16, 104, 22],⟨areaIndex (3,4,8),false,(201453/1000000)⟩⟩, .regular ⟨.polynomial 0,[56, 180],⟨areaIndex (0,1,4),true,(347061/500000)⟩⟩,
   .regular ⟨.polynomial 74,[172, 52],⟨areaIndex (0,2,4),true,(174759/250000)⟩⟩, .regular ⟨.polynomial 40,[173, 12],⟨areaIndex (2,3,5),true,(92589/125000)⟩⟩,
   .regular ⟨.polynomial 75,[174, 54],⟨areaIndex (2,4,5),true,(174759/250000)⟩⟩, .regular ⟨.polynomial 76,[51, 15, 54],⟨areaIndex (0,1,3),true,(505401/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[51, 16, 50],⟨areaIndex (0,2,3),true,(504397/1000000)⟩⟩, .regular ⟨.polynomial 43,[52, 197, 28],⟨areaIndex (0,2,9),true,(338399/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(338399/1000000)⟩, ⟨areaIndex (0,2,3),true,(504397/1000000)⟩, ⟨areaIndex (0,1,3),true,(505401/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(174759/250000)⟩, ⟨areaIndex (2,3,5),true,(92589/125000)⟩, ⟨areaIndex (0,2,4),true,(174759/250000)⟩,
   ⟨areaIndex (0,1,4),true,(347061/500000)⟩, ⟨areaIndex (3,4,8),false,(201453/1000000)⟩, ⟨areaIndex (1,3,8),false,(284337/500000)⟩,
   ⟨areaIndex (0,5,8),true,(99143/1000000)⟩, ⟨areaIndex (0,3,7),false,(364029/1000000)⟩, ⟨areaIndex (2,3,8),true,(317049/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 44,[205, 202, 21],⟨areaIndex (0,3,4),true,(318319/1000000)⟩⟩, .regular ⟨.polynomial 45,[206, 10, 175],⟨areaIndex (0,3,5),true,(285143/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[204, 61, 21],⟨areaIndex (0,4,9),true,(410921/1000000)⟩⟩, .regular ⟨.polynomial 78,[42, 65, 177],⟨areaIndex (1,3,5),true,(701453/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[61, 191, 21],⟨areaIndex (1,3,8),true,(362559/1000000)⟩⟩, .regular ⟨.polynomial 79,[192, 60, 18],⟨areaIndex (1,8,9),true,(83283/250000)⟩⟩,
   .regular ⟨.polynomial 80,[219, 80, 53, 4, 174],⟨areaIndex (0,5,9),true,(18141/100000)⟩⟩, .regular ⟨.polynomial 47,[8, 182, 6, 189, 119],⟨areaIndex (0,3,9),true,(250041/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[40, 81, 4, 190, 122],⟨areaIndex (1,3,9),true,(112743/1000000)⟩⟩, .regular ⟨.polynomial 7,[13, 184, 191, 185, 121],⟨areaIndex (3,5,9),true,(253383/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[223, 14, 8, 46, 171],⟨areaIndex (0,2,5),true,(127699/1000000)⟩⟩, .regular ⟨.polynomial 51,[0, 185, 9, 190, 125],⟨areaIndex (0,5,8),true,(20161/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(20161/200000)⟩, ⟨areaIndex (0,2,5),true,(127699/1000000)⟩, ⟨areaIndex (3,5,9),true,(253383/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(112743/1000000)⟩, ⟨areaIndex (0,3,9),true,(250041/1000000)⟩, ⟨areaIndex (0,5,9),true,(18141/100000)⟩,
   ⟨areaIndex (1,8,9),true,(83283/250000)⟩, ⟨areaIndex (1,3,8),true,(362559/1000000)⟩, ⟨areaIndex (1,3,5),true,(701453/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(410921/1000000)⟩, ⟨areaIndex (0,3,5),true,(285143/1000000)⟩, ⟨areaIndex (0,3,4),true,(318319/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 10,[66, 190, 65, 199, 167],⟨areaIndex (1,2,7),true,(33933/200000)⟩⟩, .regular ⟨.polynomial 12,[218, 51, 215, 8, 20],⟨areaIndex (0,1,8),true,(74757/250000)⟩⟩,
   .regular ⟨.polynomial 12,[219, 52, 216, 9, 42],⟨areaIndex (3,4,8),true,(72561/500000)⟩⟩, .regular ⟨.polynomial 52,[217, 77, 3, 53, 43],⟨areaIndex (4,5,8),true,(3231/25000)⟩⟩,
   .regular ⟨.polynomial 13,[218, 10, 75, 54, 44],⟨areaIndex (4,8,9),true,(36053/200000)⟩⟩, .regular ⟨.polynomial 82,[222, 1, 219, 191, 24],⟨areaIndex (0,5,8),true,(25649/250000)⟩⟩,
   .regular ⟨.polynomial 54,[223, 76, 220, 35, 25],⟨areaIndex (0,7,8),true,(110817/1000000)⟩⟩, .regular ⟨.polynomial 83,[59, 3, 57, 198, 44],⟨areaIndex (2,4,8),true,(144443/500000)⟩⟩,
   .regular ⟨.polynomial 14,[56, 222, 199, 26, 60, 224, 184],⟨areaIndex (1,5,8),true,(55383/200000)⟩⟩, .regular ⟨.polynomial 55,[17, 219, 11, 75, 12, 33, 180],⟨areaIndex (0,3,7),true,(36043/250000)⟩⟩,
   .regular ⟨.polynomial 56,[206, 220, 197, 75, 204, 64, 32],⟨areaIndex (2,4,9),true,(26593/200000)⟩⟩, .regular ⟨.polynomial 57,[198, 69, 0, 228, 205, 225, 49],⟨areaIndex (2,3,4),true,(3771/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(3771/31250)⟩, ⟨areaIndex (2,4,9),true,(26593/200000)⟩, ⟨areaIndex (0,3,7),true,(36043/250000)⟩,
   ⟨areaIndex (1,5,8),true,(55383/200000)⟩, ⟨areaIndex (2,4,8),true,(144443/500000)⟩, ⟨areaIndex (0,7,8),true,(110817/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(25649/250000)⟩, ⟨areaIndex (4,8,9),true,(36053/200000)⟩, ⟨areaIndex (4,5,8),true,(3231/25000)⟩,
   ⟨areaIndex (3,4,8),true,(72561/500000)⟩, ⟨areaIndex (0,1,8),true,(74757/250000)⟩, ⟨areaIndex (1,2,7),true,(33933/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 57,[199, 70, 1, 229, 206, 226, 136],⟨areaIndex (0,8,9),true,(2009/12500)⟩⟩, .regular ⟨.polynomial 58,[214, 0, 212, 22, 63, 223, 191],⟨areaIndex (4,7,8),true,(22323/200000)⟩⟩,
   .regular ⟨.polynomial 59,[27, 215, 2, 80, 25, 13, 190],⟨areaIndex (1,3,7),true,(36739/250000)⟩⟩, .regular ⟨.polynomial 60,[4, 81, 24, 14, 27, 216, 191],⟨areaIndex (1,7,9),true,(6023/40000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 215, 230, 1, 233, 217, 35],⟨areaIndex (0,1,7),true,(10309/40000)⟩⟩, .regular ⟨.polynomial 84,[31, 209, 27, 16, 242, 81, 190],⟨areaIndex (0,2,7),true,(119753/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 208, 68, 0, 232, 17, 58],⟨areaIndex (2,4,7),true,(275799/1000000)⟩⟩, .regular ⟨.polynomial 85,[244, 209, 13, 18, 17, 211, 56],⟨areaIndex (0,2,7),true,(125893/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[44, 54, 230, 211, 25, 210, 59],⟨areaIndex (5,7,9),true,(148823/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 60, 73],⟨areaIndex (0,1,2),true,(38617/200000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 12, 7],⟨areaIndex (0,1,3),true,(548853/1000000)⟩⟩, .regular ⟨.polynomial 25,[202, 21, 237],⟨areaIndex (1,4,8),false,(401257/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(401257/1000000)⟩, ⟨areaIndex (0,1,3),true,(548853/1000000)⟩, ⟨areaIndex (0,1,2),true,(38617/200000)⟩,
   ⟨areaIndex (5,7,9),true,(148823/1000000)⟩, ⟨areaIndex (0,2,7),true,(125893/1000000)⟩, ⟨areaIndex (2,4,7),true,(275799/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(119753/1000000)⟩, ⟨areaIndex (0,1,7),true,(10309/40000)⟩, ⟨areaIndex (1,7,9),true,(6023/40000)⟩,
   ⟨areaIndex (1,3,7),true,(36739/250000)⟩, ⟨areaIndex (4,7,8),true,(22323/200000)⟩, ⟨areaIndex (0,8,9),true,(2009/12500)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 67,[7, 234, 8],⟨areaIndex (0,1,9),true,(5013/10000)⟩⟩, .regular ⟨.polynomial 26,[5, 18, 215],⟨areaIndex (0,2,8),true,(32971/100000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 236, 67],⟨areaIndex (0,2,9),true,(174353/500000)⟩⟩, .regular ⟨.polynomial 28,[244, 241, 24],⟨areaIndex (0,3,4),true,(165561/500000)⟩⟩,
   .regular ⟨.polynomial 68,[245, 22, 214],⟨areaIndex (0,3,5),true,(72149/250000)⟩⟩, .regular ⟨.polynomial 69,[243, 22, 15],⟨areaIndex (0,4,7),true,(39429/125000)⟩⟩,
   .regular ⟨.polynomial 29,[244, 17, 25],⟨areaIndex (0,4,9),true,(86797/200000)⟩⟩, .regular ⟨.polynomial 87,[83, 7, 23],⟨areaIndex (1,2,4),true,(114187/500000)⟩⟩,
   .regular ⟨.polynomial 88,[84, 23, 67],⟨areaIndex (1,2,5),true,(55091/250000)⟩⟩, .regular ⟨.polynomial 30,[32, 232, 223],⟨areaIndex (1,2,8),true,(71133/200000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 233, 63],⟨areaIndex (1,3,8),true,(190409/500000)⟩⟩, .regular ⟨.polynomial 70,[236, 234, 21],⟨areaIndex (1,4,8),true,(59523/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(59523/200000)⟩, ⟨areaIndex (1,3,8),true,(190409/500000)⟩, ⟨areaIndex (1,2,8),true,(71133/200000)⟩,
   ⟨areaIndex (1,2,5),true,(55091/250000)⟩, ⟨areaIndex (1,2,4),true,(114187/500000)⟩, ⟨areaIndex (0,4,9),true,(86797/200000)⟩,
   ⟨areaIndex (0,4,7),true,(39429/125000)⟩, ⟨areaIndex (0,3,5),true,(72149/250000)⟩, ⟨areaIndex (0,3,4),true,(165561/500000)⟩,
   ⟨areaIndex (0,2,9),true,(174353/500000)⟩, ⟨areaIndex (0,2,8),true,(32971/100000)⟩, ⟨areaIndex (0,1,9),true,(5013/10000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 71,[235, 20, 61],⟨areaIndex (1,8,9),true,(362001/1000000)⟩⟩, .regular ⟨.polynomial 89,[229, 78, 16],⟨areaIndex (2,5,9),true,(92909/250000)⟩⟩,
   .regular ⟨.polynomial 33,[34, 24, 220],⟨areaIndex (4,5,7),true,(66771/200000)⟩⟩, .support 37 ⟨areaIndex (1,8,9), areaIndex (1,4,8), areaIndex (1,4,9), (1023/1000)⟩ [2, 15] ⟨areaIndex (1,4,9),true,(220011/1000000)⟩,
   .regular ⟨.polynomial 90,[18],⟨areaIndex (1,2,3),true,(38617/200000)⟩⟩, .regular ⟨.polynomial 38,[57],⟨areaIndex (3,4,5),false,(32411/125000)⟩⟩,
   .regular ⟨.polynomial 39,[30],⟨areaIndex (2,4,5),false,(27479/31250)⟩⟩, .regular ⟨.polynomial 39,[58],⟨areaIndex (2,3,4),false,(75241/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[223, 8, 258, 42, 223],⟨areaIndex (0,1,8),false,(40267/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[224, 9, 259, 43, 23, 221],⟨areaIndex (0,2,8),false,(424851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[225, 10, 260, 44, 21, 220],⟨areaIndex (0,8,9),false,(387987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[226, 11, 261, 45, 272, 219],⟨areaIndex (1,5,8),false,(412597/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(412597/1000000)⟩, ⟨areaIndex (0,8,9),false,(387987/1000000)⟩, ⟨areaIndex (0,2,8),false,(424851/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(40267/100000)⟩, ⟨areaIndex (2,3,4),false,(75241/250000)⟩, ⟨areaIndex (2,4,5),false,(27479/31250)⟩,
   ⟨areaIndex (3,4,5),false,(32411/125000)⟩, ⟨areaIndex (1,2,3),true,(38617/200000)⟩, ⟨areaIndex (1,4,9),true,(220011/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(66771/200000)⟩, ⟨areaIndex (2,5,9),true,(92909/250000)⟩, ⟨areaIndex (1,8,9),true,(362001/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[227, 12, 262, 46, 65, 16],⟨areaIndex (2,4,8),true,(289029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[228, 13, 263, 47, 50, 16, 6],⟨areaIndex (2,5,8),false,(372603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,9, false⟩,[229, 14, 264, 48, 23, 257, 39],⟨areaIndex (2,8,9),true,(203997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[230, 15, 265, 49, 55, 54, 238],⟨areaIndex (3,8,9),true,(154231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[231, 16, 266, 50, 21, 12],⟨areaIndex (4,8,9),true,(18861/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[231, 37, 263, 36, 30, 57],⟨areaIndex (0,3,7),true,(161761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[232, 38, 264, 37, 271, 19, 2],⟨areaIndex (3,7,8),true,(152597/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[231, 6, 269, 29, 234, 23],⟨areaIndex (1,4,8),false,(388819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,4, true⟩,[232, 7, 270, 30, 232],⟨areaIndex (2,4,8),false,(458867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,0,2, true⟩,[11, 247, 50, 37, 11],⟨areaIndex (0,2,7),false,(110517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,5, false⟩,[12, 248, 51, 38, 59, 8],⟨areaIndex (2,5,7),false,(82949/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,5,8, true⟩,[13, 249, 52, 39, 53, 250],⟨areaIndex (5,7,8),true,(95231/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(95231/1000000)⟩, ⟨areaIndex (2,5,7),false,(82949/500000)⟩, ⟨areaIndex (0,2,7),false,(110517/500000)⟩,
   ⟨areaIndex (2,4,8),false,(458867/1000000)⟩, ⟨areaIndex (1,4,8),false,(388819/1000000)⟩, ⟨areaIndex (3,7,8),true,(152597/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(161761/1000000)⟩, ⟨areaIndex (4,8,9),true,(18861/100000)⟩, ⟨areaIndex (3,8,9),true,(154231/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(203997/1000000)⟩, ⟨areaIndex (2,5,8),false,(372603/1000000)⟩, ⟨areaIndex (2,4,8),true,(289029/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[80, 5, 259, 45, 285, 31, 54],⟨areaIndex (0,5,7),true,(127467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[233, 57, 52, 25, 20, 49, 77],⟨areaIndex (2,3,8),true,(340609/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,3, false⟩,[6, 48, 261, 263, 242, 34, 279],⟨areaIndex (0,3,7),false,(10279/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[20, 24, 255, 44, 20],⟨areaIndex (4,5,7),false,(510529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[21, 60, 255, 15, 20, 22],⟨areaIndex (3,4,8),false,(95887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,8, false⟩,[15, 5, 255, 257, 19, 59],⟨areaIndex (0,7,8),false,(93581/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[16, 6, 256, 258, 82, 4],⟨areaIndex (2,3,7),true,(67473/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[17, 7, 257, 259, 29, 16],⟨areaIndex (2,7,9),true,(5747/40000)⟩⟩,
   .regular ⟨.polynomial 0,[61, 267],⟨areaIndex (0,1,4),true,(710667/1000000)⟩⟩, .regular ⟨.polynomial 40,[259, 14],⟨areaIndex (2,3,5),true,(752447/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[260, 56],⟨areaIndex (2,4,5),true,(142293/200000)⟩⟩, .regular ⟨.polynomial 76,[54, 17, 56],⟨areaIndex (0,1,3),true,(283221/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(283221/500000)⟩, ⟨areaIndex (2,4,5),true,(142293/200000)⟩, ⟨areaIndex (2,3,5),true,(752447/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(710667/1000000)⟩, ⟨areaIndex (2,7,9),true,(5747/40000)⟩, ⟨areaIndex (2,3,7),true,(67473/250000)⟩,
   ⟨areaIndex (0,7,8),false,(93581/500000)⟩, ⟨areaIndex (3,4,8),false,(95887/500000)⟩, ⟨areaIndex (4,5,7),false,(510529/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(10279/31250)⟩, ⟨areaIndex (2,3,8),true,(340609/1000000)⟩, ⟨areaIndex (0,5,7),true,(127467/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 42,[52, 18, 5],⟨areaIndex (0,2,3),true,(278773/500000)⟩⟩, .regular ⟨.polynomial 91,[53, 43, 54],⟨areaIndex (0,2,4),true,(179281/250000)⟩⟩,
   .regular ⟨.polynomial 43,[54, 284, 6],⟨areaIndex (0,2,9),true,(45321/125000)⟩⟩, .regular ⟨.polynomial 77,[289, 62, 22],⟨areaIndex (0,4,9),true,(44233/100000)⟩⟩,
   .regular ⟨.polynomial 78,[41, 67, 262],⟨areaIndex (1,3,5),true,(750733/1000000)⟩⟩, .regular ⟨.polynomial 46,[62, 276, 22],⟨areaIndex (1,3,8),true,(392553/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[270, 268, 18],⟨areaIndex (2,5,8),true,(281231/1000000)⟩⟩, .regular ⟨.polynomial 93,[57, 50, 304, 6, 259],⟨areaIndex (0,2,5),true,(26077/200000)⟩⟩,
   .regular ⟨.polynomial 94,[8, 290, 63, 84, 258],⟨areaIndex (0,3,7),true,(41013/250000)⟩⟩, .regular ⟨.polynomial 5,[59, 2, 1, 47, 35],⟨areaIndex (1,2,5),true,(47393/200000)⟩⟩,
   .regular ⟨.polynomial 47,[9, 269, 54, 276, 38],⟨areaIndex (0,3,9),true,(68651/250000)⟩⟩, .regular ⟨.polynomial 81,[42, 85, 6, 277, 209],⟨areaIndex (1,3,9),true,(130917/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(130917/1000000)⟩, ⟨areaIndex (0,3,9),true,(68651/250000)⟩, ⟨areaIndex (1,2,5),true,(47393/200000)⟩,
   ⟨areaIndex (0,3,7),true,(41013/250000)⟩, ⟨areaIndex (0,2,5),true,(26077/200000)⟩, ⟨areaIndex (2,5,8),true,(281231/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(392553/1000000)⟩, ⟨areaIndex (1,3,5),true,(750733/1000000)⟩, ⟨areaIndex (0,4,9),true,(44233/100000)⟩,
   ⟨areaIndex (0,2,9),true,(45321/125000)⟩, ⟨areaIndex (0,2,4),true,(179281/250000)⟩, ⟨areaIndex (0,2,3),true,(278773/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 50,[10, 271, 56, 73, 258],⟨areaIndex (2,3,4),true,(62899/500000)⟩⟩, .regular ⟨.polynomial 9,[310, 15, 56, 3, 258],⟨areaIndex (0,2,5),true,(69869/500000)⟩⟩,
   .regular ⟨.polynomial 51,[0, 272, 57, 7, 212],⟨areaIndex (0,5,8),true,(25953/250000)⟩⟩, .regular ⟨.polynomial 10,[70, 277, 67, 286, 21],⟨areaIndex (1,2,7),true,(95309/500000)⟩⟩,
   .regular ⟨.polynomial 95,[58, 280, 27, 69, 24],⟨areaIndex (0,2,7),true,(1579/12500)⟩⟩, .regular ⟨.polynomial 96,[28, 279, 82, 281, 31],⟨areaIndex (5,7,8),true,(100257/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[88, 11, 3, 56, 44],⟨areaIndex (1,5,8),true,(17803/62500)⟩⟩, .regular ⟨.polynomial 12,[308, 55, 305, 13, 26],⟨areaIndex (0,1,8),true,(167347/500000)⟩⟩,
   .regular ⟨.polynomial 12,[309, 56, 306, 14, 47],⟨areaIndex (3,4,8),true,(797/5000)⟩⟩, .regular ⟨.polynomial 12,[48, 28, 310, 57, 307],⟨areaIndex (1,3,8),false,(266363/500000)⟩⟩,
   .regular ⟨.polynomial 98,[2, 280, 311, 3, 0],⟨areaIndex (0,5,8),true,(21631/200000)⟩⟩, .regular ⟨.polynomial 52,[309, 4, 0, 59, 50],⟨areaIndex (4,5,8),true,(5829/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(5829/40000)⟩, ⟨areaIndex (0,5,8),true,(21631/200000)⟩, ⟨areaIndex (1,3,8),false,(266363/500000)⟩,
   ⟨areaIndex (3,4,8),true,(797/5000)⟩, ⟨areaIndex (0,1,8),true,(167347/500000)⟩, ⟨areaIndex (1,5,8),true,(17803/62500)⟩,
   ⟨areaIndex (5,7,8),true,(100257/1000000)⟩, ⟨areaIndex (0,2,7),true,(1579/12500)⟩, ⟨areaIndex (1,2,7),true,(95309/500000)⟩,
   ⟨areaIndex (0,5,8),true,(25953/250000)⟩, ⟨areaIndex (0,2,5),true,(69869/500000)⟩, ⟨areaIndex (2,3,4),true,(62899/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 82,[313, 0, 310, 282, 31],⟨areaIndex (0,5,8),true,(14471/125000)⟩⟩, .regular ⟨.polynomial 54,[314, 83, 311, 42, 32],⟨areaIndex (0,7,8),true,(2002/15625)⟩⟩,
   .regular ⟨.polynomial 83,[64, 2, 62, 19, 41],⟨areaIndex (1,5,8),true,(295353/1000000)⟩⟩, .regular ⟨.polynomial 83,[65, 3, 63, 20, 51],⟨areaIndex (2,4,8),true,(13139/40000)⟩⟩,
   .regular ⟨.polynomial 56,[15, 310, 287, 11, 294, 70, 37],⟨areaIndex (2,4,9),true,(160467/1000000)⟩⟩, .regular ⟨.polynomial 57,[288, 75, 0, 318, 295, 315, 54],⟨areaIndex (2,3,4),true,(69893/500000)⟩⟩,
   .regular ⟨.polynomial 57,[289, 76, 1, 319, 296, 316, 58],⟨areaIndex (0,8,9),true,(36041/200000)⟩⟩, .regular ⟨.polynomial 58,[304, 0, 302, 27, 67, 313, 281],⟨areaIndex (4,7,8),true,(14983/125000)⟩⟩,
   .regular ⟨.polynomial 59,[31, 305, 2, 87, 76, 16, 280],⟨areaIndex (1,3,7),true,(171279/1000000)⟩⟩, .regular ⟨.polynomial 60,[4, 88, 29, 17, 30, 306, 281],⟨areaIndex (1,7,9),true,(90401/500000)⟩⟩,
   .regular ⟨.polynomial 61,[78, 305, 320, 1, 323, 307, 41],⟨areaIndex (0,1,7),true,(288737/1000000)⟩⟩, .regular ⟨.polynomial 19,[36, 306, 11, 19, 28, 308, 50],⟨areaIndex (1,5,7),true,(8179/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(8179/31250)⟩, ⟨areaIndex (0,1,7),true,(288737/1000000)⟩, ⟨areaIndex (1,7,9),true,(90401/500000)⟩,
   ⟨areaIndex (1,3,7),true,(171279/1000000)⟩, ⟨areaIndex (4,7,8),true,(14983/125000)⟩, ⟨areaIndex (0,8,9),true,(36041/200000)⟩,
   ⟨areaIndex (2,3,4),true,(69893/500000)⟩, ⟨areaIndex (2,4,9),true,(160467/1000000)⟩, ⟨areaIndex (2,4,8),true,(13139/40000)⟩,
   ⟨areaIndex (1,5,8),true,(295353/1000000)⟩, ⟨areaIndex (0,7,8),true,(2002/15625)⟩, ⟨areaIndex (0,5,8),true,(14471/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 99,[80, 9, 79, 72, 66, 63, 14],⟨areaIndex (0,4,5),true,(148821/1000000)⟩⟩, .regular ⟨.polynomial 21,[40, 301, 0, 21, 334, 90, 281],⟨areaIndex (0,2,7),true,(136243/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[41, 300, 74, 0, 324, 22, 65],⟨areaIndex (2,4,7),true,(308857/1000000)⟩⟩, .regular ⟨.polynomial 85,[336, 301, 14, 23, 19, 303, 63],⟨areaIndex (0,2,7),true,(149887/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[20, 66, 78],⟨areaIndex (0,1,2),true,(66377/250000)⟩⟩, .regular ⟨.polynomial 65,[6, 32, 8],⟨areaIndex (0,1,3),true,(156017/250000)⟩⟩,
   .regular ⟨.polynomial 66,[293, 7, 315],⟨areaIndex (0,4,7),false,(102887/250000)⟩⟩, .regular ⟨.polynomial 25,[294, 23, 329],⟨areaIndex (1,4,8),false,(365591/1000000)⟩⟩,
   .regular ⟨.polynomial 100,[4, 86, 5],⟨areaIndex (0,2,4),true,(24193/31250)⟩⟩, .regular ⟨.polynomial 26,[5, 19, 307],⟨areaIndex (0,2,8),true,(74203/200000)⟩⟩,
   .regular ⟨.polynomial 28,[335, 332, 25],⟨areaIndex (0,3,4),true,(1727/5000)⟩⟩, .regular ⟨.polynomial 87,[85, 3, 19],⟨areaIndex (1,2,4),true,(318549/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(318549/1000000)⟩, ⟨areaIndex (0,3,4),true,(1727/5000)⟩, ⟨areaIndex (0,2,8),true,(74203/200000)⟩,
   ⟨areaIndex (0,2,4),true,(24193/31250)⟩, ⟨areaIndex (1,4,8),false,(365591/1000000)⟩, ⟨areaIndex (0,4,7),false,(102887/250000)⟩,
   ⟨areaIndex (0,1,3),true,(156017/250000)⟩, ⟨areaIndex (0,1,2),true,(66377/250000)⟩, ⟨areaIndex (0,2,7),true,(149887/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(308857/1000000)⟩, ⟨areaIndex (0,2,7),true,(136243/1000000)⟩, ⟨areaIndex (0,4,5),true,(148821/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 101,[32, 12, 61],⟨areaIndex (1,2,5),true,(17903/62500)⟩⟩, .regular ⟨.polynomial 32,[16, 320, 66],⟨areaIndex (1,3,8),true,(104219/250000)⟩⟩,
   .regular ⟨.polynomial 70,[323, 321, 18],⟨areaIndex (1,4,8),true,(38233/125000)⟩⟩, .regular ⟨.polynomial 102,[23, 44, 27],⟨areaIndex (2,4,5),true,(755431/1000000)⟩⟩,
   .regular ⟨.polynomial 103,[316, 314, 34],⟨areaIndex (2,5,8),true,(286257/1000000)⟩⟩, .regular ⟨.polynomial 33,[29, 21, 35],⟨areaIndex (4,5,7),true,(182923/500000)⟩⟩,
   .support 73 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [7, 11] ⟨areaIndex (3,4,7),true,(206447/1000000)⟩, .regular ⟨.polynomial 90,[14],⟨areaIndex (1,2,3),true,(66377/250000)⟩⟩,
   .regular ⟨.polynomial 104,[19],⟨areaIndex (0,2,5),true,(148821/1000000)⟩⟩, .regular ⟨.polynomial 38,[59],⟨areaIndex (3,4,5),false,(247553/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28],⟨areaIndex (2,4,5),false,(430107/500000)⟩⟩, .regular ⟨.polynomial 39,[7],⟨areaIndex (2,3,4),false,(244569/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(244569/1000000)⟩, ⟨areaIndex (2,4,5),false,(430107/500000)⟩, ⟨areaIndex (3,4,5),false,(247553/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(148821/1000000)⟩, ⟨areaIndex (1,2,3),true,(66377/250000)⟩, ⟨areaIndex (3,4,7),true,(206447/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(182923/500000)⟩, ⟨areaIndex (2,5,8),true,(286257/1000000)⟩, ⟨areaIndex (2,4,5),true,(755431/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(38233/125000)⟩, ⟨areaIndex (1,3,8),true,(104219/250000)⟩, ⟨areaIndex (1,2,5),true,(17903/62500)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[311, 9, 346, 40, 15, 12],⟨areaIndex (2,4,8),true,(335841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[312, 10, 347, 41, 4, 12, 2],⟨areaIndex (2,5,8),false,(336737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[313, 11, 348, 42, 51, 50, 321],⟨areaIndex (3,8,9),true,(33493/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,3, true⟩,[313, 29, 345, 28, 21, 52],⟨areaIndex (0,3,7),true,(38471/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[314, 30, 346, 29, 353, 14, 1],⟨areaIndex (3,7,8),true,(82653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,1,4, true⟩,[313, 4, 351, 19, 316, 17],⟨areaIndex (1,4,8),false,(171069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, false⟩,[44, 1, 337, 33, 15, 45],⟨areaIndex (4,7,8),true,(122737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[311, 43, 40, 16, 11, 37, 69],⟨areaIndex (2,3,8),true,(373131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,0,3, false⟩,[2, 1, 339, 341, 320, 21, 357],⟨areaIndex (0,3,7),false,(64339/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 15, 333, 30, 9, 11],⟨areaIndex (3,4,7),false,(219521/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[11, 46, 17, 9, 10, 12],⟨areaIndex (3,4,8),false,(164669/1000000)⟩⟩, .regular ⟨.polynomial 40,[333, 6],⟨areaIndex (2,3,5),true,(191289/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(191289/250000)⟩, ⟨areaIndex (3,4,8),false,(164669/1000000)⟩, ⟨areaIndex (3,4,7),false,(219521/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(64339/250000)⟩, ⟨areaIndex (2,3,8),true,(373131/1000000)⟩, ⟨areaIndex (4,7,8),true,(122737/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(171069/500000)⟩, ⟨areaIndex (3,7,8),true,(82653/500000)⟩, ⟨areaIndex (0,3,7),true,(38471/200000)⟩,
   ⟨areaIndex (3,8,9),true,(33493/200000)⟩, ⟨areaIndex (2,5,8),false,(336737/1000000)⟩, ⟨areaIndex (2,4,8),true,(335841/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 76,[37, 8, 39],⟨areaIndex (0,1,3),true,(652371/1000000)⟩⟩, .regular ⟨.polynomial 1,[53, 359, 22],⟨areaIndex (0,1,4),true,(366779/500000)⟩⟩,
   .regular ⟨.polynomial 105,[347, 345, 7],⟨areaIndex (1,4,8),true,(308737/1000000)⟩⟩, .regular ⟨.polynomial 94,[2, 357, 40, 64, 325],⟨areaIndex (0,3,7),true,(98021/500000)⟩⟩,
   .regular ⟨.polynomial 94,[326, 7, 3, 358, 41],⟨areaIndex (0,3,9),false,(426207/1000000)⟩⟩, .regular ⟨.polynomial 106,[5, 339, 9, 341, 15],⟨areaIndex (2,3,7),true,(78593/250000)⟩⟩,
   .regular ⟨.polynomial 107,[1, 8, 2, 337, 31],⟨areaIndex (3,7,9),false,(109047/500000)⟩⟩, .regular ⟨.polynomial 108,[1, 338, 345, 24, 0],⟨areaIndex (2,3,4),true,(27761/125000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 0, 33, 32, 328],⟨areaIndex (1,3,4),true,(61921/200000)⟩⟩, .regular ⟨.polynomial 49,[34, 6, 367, 0, 10],⟨areaIndex (0,1,4),true,(822443/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(822443/1000000)⟩, ⟨areaIndex (1,3,4),true,(61921/200000)⟩, ⟨areaIndex (2,3,4),true,(27761/125000)⟩,
   ⟨areaIndex (3,7,9),false,(109047/500000)⟩, ⟨areaIndex (2,3,7),true,(78593/250000)⟩, ⟨areaIndex (0,3,9),false,(426207/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(98021/500000)⟩, ⟨areaIndex (1,4,8),true,(308737/1000000)⟩, ⟨areaIndex (0,1,4),true,(366779/500000)⟩,
   ⟨areaIndex (0,1,3),true,(652371/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 333)
    (index := areaIndex (0,1,4)) (low := (822443/1000000))
    (high := (15865695297/20000000000)) hb27
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmppppStage0
