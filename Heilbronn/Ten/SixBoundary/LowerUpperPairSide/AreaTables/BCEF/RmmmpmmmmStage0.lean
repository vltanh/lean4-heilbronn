module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((461863/1000000),(881577/1000000)), ((60673/100000),(907/1000)), ((21139/200000),(83737/100000)), ((60673/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(783279/1000000)), ((119863/1000000),(56143/100000)), ((269773/1000000),(907/1000)), ((35959/100000),(801157/1000000)), ((127103/200000),(1)), ((119863/1000000),(367091/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(80095781979/100000000000)⟩, ⟨areaIndex (3,5,9),false,(164206821/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(876278216359/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(2982878349/5000000000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(47415006019/250000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60673/100000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(115459203/1000000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (80095781979/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (164206821/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (387941/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (876278216359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (2982878349/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (47415006019/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60673/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (115459203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,2,3) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (0,3,9) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (3,5,9) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 2 4 8 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 3 2 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 7 3 4 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 0 9 2 3 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 4 5 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 8 0 3 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 7 0 2 3 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 0 1 3 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 9 0 2 3 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 9 0 3 4 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 5 9 2 3 4 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 8 0 2 3 9

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,1,3,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,3,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,2,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,4,8,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (3,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,5,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (4,5,7,9)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (5,7,8,9)

def clause42 : Clause := [(relation42.index facts false).getD []]

def terms43 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms44 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,1,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,3) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,4,5) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,4,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (4,5,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (5,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨9,2,4,7,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 1 3 2 5 7 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .six 1 3 5 7 8 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 4 0 3 7 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 4 7 2 3 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (0,2,7,8)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .affine (0,3,7,8)

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,4,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def terms76 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause76 : Clause := [(terms76.index facts).getD []]

theorem clause76_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause76).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms76 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms76,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms77 : SignedPoly := [((-1),[(1,4,5),(1,5,7)]), ((-20164/15625),[(1,4,5)]), ((20164/15625),[(4,5,7)])]

def clause77 : Clause := [(terms77.index facts).getD []]

theorem clause77_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause77).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms77 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 1) (b := 7)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (1,3,7) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 1) (W 7) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 7) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms77,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation78 : Relation := .fan (0,3,7) 8

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .fan (2,3,5) 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (3,5,7) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨3,0,4,7,8⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .plucker ⟨7,2,3,4,9⟩

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   clause76_holds S hs,
   clause77_holds S hs,
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 19],⟨areaIndex (7,8,9),false,(187287/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 52, 34],⟨areaIndex (0,2,8),false,(352323/500000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 47, 20],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 3,[10, 54, 20],⟨areaIndex (0,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 22, 17],⟨areaIndex (3,5,7),false,(127007/200000)⟩⟩, .regular ⟨.polynomial 5,[62, 50, 60, 57, 12],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[67, 38, 63, 48, 12],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[64, 37, 1, 42, 15],⟨areaIndex (2,3,7),true,(6891/62500)⟩⟩,
   .regular ⟨.polynomial 8,[59, 46, 58, 47, 18],⟨areaIndex (3,8,9),true,(109753/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 28, 60, 1, 6],⟨areaIndex (2,3,8),true,(124423/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[62, 42, 60, 2, 19],⟨areaIndex (3,7,9),true,(23009/200000)⟩⟩, .regular ⟨.polynomial 11,[64, 2, 62, 31, 18],⟨areaIndex (3,5,8),true,(94963/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(94963/1000000)⟩, ⟨areaIndex (3,7,9),true,(23009/200000)⟩, ⟨areaIndex (2,3,8),true,(124423/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(109753/1000000)⟩, ⟨areaIndex (2,3,7),true,(6891/62500)⟩, ⟨areaIndex (0,2,9),true,(52731/500000)⟩,
   ⟨areaIndex (0,2,7),true,(114959/1000000)⟩, ⟨areaIndex (3,5,7),false,(127007/200000)⟩, ⟨areaIndex (0,8,9),false,(601137/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (0,2,8),false,(352323/500000)⟩, ⟨areaIndex (7,8,9),false,(187287/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 1, 62, 31, 9],⟨areaIndex (3,8,9),true,(31291/250000)⟩⟩, .regular ⟨.polynomial 13,[54, 36, 53, 37, 8],⟨areaIndex (1,3,4),true,(35023/125000)⟩⟩,
   .regular ⟨.polynomial 14,[55, 26, 51, 2, 15],⟨areaIndex (1,5,8),true,(14257/62500)⟩⟩, .regular ⟨.polynomial 15,[57, 35, 52, 47, 18],⟨areaIndex (2,5,9),true,(116743/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 73, 41, 70, 45, 67, 23],⟨areaIndex (2,4,8),true,(853/8000)⟩⟩, .regular ⟨.polynomial 17,[30, 74, 43, 70, 1, 69, 24],⟨areaIndex (2,5,7),true,(134363/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[42, 63, 34, 70, 39, 66, 19],⟨areaIndex (0,4,7),true,(27389/200000)⟩⟩, .regular ⟨.polynomial 19,[38, 12, 46, 69, 9, 64, 15],⟨areaIndex (2,3,7),true,(142931/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[51, 60, 2, 6, 50, 61, 26],⟨areaIndex (4,5,7),true,(86469/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 60, 48, 62, 49, 61, 27],⟨areaIndex (5,7,8),true,(68349/500000)⟩⟩,
   .regular ⟨.polynomial 22,[74, 47, 67, 12, 72, 49, 20],⟨areaIndex (3,7,9),true,(144839/1000000)⟩⟩, .regular ⟨.polynomial 23,[55, 4, 73, 53, 16, 46, 32],⟨areaIndex (4,7,9),true,(59901/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(59901/500000)⟩, ⟨areaIndex (3,7,9),true,(144839/1000000)⟩, ⟨areaIndex (5,7,8),true,(68349/500000)⟩,
   ⟨areaIndex (4,5,7),true,(86469/500000)⟩, ⟨areaIndex (2,3,7),true,(142931/1000000)⟩, ⟨areaIndex (0,4,7),true,(27389/200000)⟩,
   ⟨areaIndex (2,5,7),true,(134363/1000000)⟩, ⟨areaIndex (2,4,8),true,(853/8000)⟩, ⟨areaIndex (2,5,9),true,(116743/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(14257/62500)⟩, ⟨areaIndex (1,3,4),true,(35023/125000)⟩, ⟨areaIndex (3,8,9),true,(31291/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[84, 36, 63, 71, 75, 61, 25],⟨areaIndex (0,1,8),true,(5073/40000)⟩⟩, .regular ⟨.polynomial 25,[82, 38, 5, 72, 77, 9, 26],⟨areaIndex (0,2,7),true,(134471/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[80, 39, 49, 73, 78, 42, 27],⟨areaIndex (0,4,7),true,(139489/1000000)⟩⟩, .regular ⟨.polynomial 27,[62, 40, 50, 11, 57, 47, 27],⟨areaIndex (2,3,7),true,(153641/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 74, 78, 55, 21, 47, 37],⟨areaIndex (7,8,9),true,(93189/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 80, 68],⟨areaIndex (0,1,3),true,(12513/40000)⟩⟩,
   .regular ⟨.polynomial 30,[39, 81, 20],⟨areaIndex (0,2,8),false,(673223/1000000)⟩⟩, .regular ⟨.polynomial 31,[5, 4, 61],⟨areaIndex (0,2,4),true,(4587/12500)⟩⟩,
   .regular ⟨.polynomial 32,[39, 77, 9],⟨areaIndex (0,3,7),false,(274649/500000)⟩⟩, .regular ⟨.polynomial 33,[79, 78, 4],⟨areaIndex (0,8,9),true,(279189/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[78, 74, 6],⟨areaIndex (1,2,3),true,(339641/1000000)⟩⟩, .regular ⟨.polynomial 35,[25, 18, 57],⟨areaIndex (2,3,4),true,(20253/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20253/62500)⟩, ⟨areaIndex (1,2,3),true,(339641/1000000)⟩, ⟨areaIndex (0,8,9),true,(279189/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(274649/500000)⟩, ⟨areaIndex (0,2,4),true,(4587/12500)⟩, ⟨areaIndex (0,2,8),false,(673223/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(12513/40000)⟩, ⟨areaIndex (7,8,9),true,(93189/1000000)⟩, ⟨areaIndex (2,3,7),true,(153641/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(139489/1000000)⟩, ⟨areaIndex (0,2,7),true,(134471/1000000)⟩, ⟨areaIndex (0,1,8),true,(5073/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[66, 18, 15],⟨areaIndex (2,4,5),true,(400301/1000000)⟩⟩, .regular ⟨.polynomial 37,[19, 64, 15],⟨areaIndex (2,5,8),true,(364061/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[60, 25, 52],⟨areaIndex (3,4,9),true,(77791/250000)⟩⟩, .regular ⟨.polynomial 39,[27, 58, 17],⟨areaIndex (3,5,7),true,(324661/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[41, 17, 53],⟨areaIndex (3,5,7),false,(145799/250000)⟩⟩, .regular ⟨.polynomial 41,[20, 17, 54],⟨areaIndex (4,5,9),true,(19287/50000)⟩⟩,
   .regular ⟨.polynomial 42,[20, 55, 13],⟨areaIndex (5,8,9),true,(322887/1000000)⟩⟩, .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [66, 10] ⟨areaIndex (0,3,4),true,(129191/1000000)⟩,
   .regular ⟨.polynomial 44,[9],⟨areaIndex (1,2,5),true,(339641/1000000)⟩⟩, .regular ⟨.polynomial 45,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 45,[80],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[11],⟨areaIndex (2,4,5),false,(42247/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(42247/62500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(339641/1000000)⟩, ⟨areaIndex (0,3,4),true,(129191/1000000)⟩, ⟨areaIndex (5,8,9),true,(322887/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(19287/50000)⟩, ⟨areaIndex (3,5,7),false,(145799/250000)⟩, ⟨areaIndex (3,5,7),true,(324661/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(77791/250000)⟩, ⟨areaIndex (2,5,8),true,(364061/1000000)⟩, ⟨areaIndex (2,4,5),true,(400301/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[11],⟨areaIndex (2,3,4),false,(599699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,1,5, false⟩,[59, 88, 100, 24, 107, 53],⟨areaIndex (1,5,8),false,(7563/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[60, 89, 101, 25, 43, 92, 82],⟨areaIndex (2,8,9),true,(18881/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[59, 81, 24, 25, 101, 83, 12],⟨areaIndex (3,7,9),true,(190263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[60, 82, 25, 26, 18, 1, 66],⟨areaIndex (7,8,9),true,(14123/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,5, false⟩,[22, 80, 99, 27, 111, 58, 3],⟨areaIndex (1,5,7),false,(651943/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[21, 73, 100, 105, 112, 58, 0],⟨areaIndex (1,5,8),false,(374759/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 74, 101, 106, 112, 27],⟨areaIndex (2,3,8),true,(143511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[23, 75, 102, 107, 106, 4],⟨areaIndex (3,8,9),true,(149711/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[64, 5, 102, 109, 106, 81, 15],⟨areaIndex (4,5,7),true,(196761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[65, 1, 24, 109, 65],⟨areaIndex (0,8,9),false,(272213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[66, 2, 25, 110, 112, 79],⟨areaIndex (3,5,8),true,(24921/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(24921/250000)⟩, ⟨areaIndex (0,8,9),false,(272213/500000)⟩, ⟨areaIndex (4,5,7),true,(196761/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(149711/1000000)⟩, ⟨areaIndex (2,3,8),true,(143511/1000000)⟩, ⟨areaIndex (1,5,8),false,(374759/500000)⟩,
   ⟨areaIndex (1,5,7),false,(651943/1000000)⟩, ⟨areaIndex (7,8,9),true,(14123/125000)⟩, ⟨areaIndex (3,7,9),true,(190263/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(18881/200000)⟩, ⟨areaIndex (1,5,8),false,(7563/10000)⟩, ⟨areaIndex (2,3,4),false,(599699/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[1, 7, 105, 106, 121, 103, 102],⟨areaIndex (1,2,7),true,(31193/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[67, 33, 101, 0, 120, 29, 17],⟨areaIndex (0,4,7),true,(14493/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[66, 2, 47, 101, 104, 94, 46],⟨areaIndex (2,8,9),true,(9523/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[17, 3, 25, 7, 124, 33, 121],⟨areaIndex (0,1,8),true,(36247/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[16, 6, 46, 94, 28, 98],⟨areaIndex (2,3,7),true,(19987/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[17, 7, 47, 95, 16, 18],⟨areaIndex (3,4,7),false,(220043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[18, 8, 48, 96, 98, 27, 86],⟨areaIndex (3,7,9),true,(219053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[19, 9, 49, 97, 4, 81, 24],⟨areaIndex (7,8,9),true,(125277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[70, 82, 11, 90, 3, 98, 94],⟨areaIndex (2,7,8),true,(25491/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[28, 47, 88, 9, 101, 53, 95],⟨areaIndex (2,8,9),true,(48393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[71, 83, 3, 30, 127, 126, 63],⟨areaIndex (0,2,7),true,(41501/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[72, 84, 4, 31, 124, 78],⟨areaIndex (0,3,7),false,(92631/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(92631/200000)⟩, ⟨areaIndex (0,2,7),true,(41501/250000)⟩, ⟨areaIndex (2,8,9),true,(48393/500000)⟩,
   ⟨areaIndex (2,7,8),true,(25491/250000)⟩, ⟨areaIndex (7,8,9),true,(125277/1000000)⟩, ⟨areaIndex (3,7,9),true,(219053/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(220043/500000)⟩, ⟨areaIndex (2,3,7),true,(19987/125000)⟩, ⟨areaIndex (0,1,8),true,(36247/200000)⟩,
   ⟨areaIndex (2,8,9),true,(9523/100000)⟩, ⟨areaIndex (0,4,7),true,(14493/100000)⟩, ⟨areaIndex (1,2,7),true,(31193/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[73, 85, 5, 32, 37, 27, 114],⟨areaIndex (1,2,7),true,(186741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[74, 86, 6, 33, 74],⟨areaIndex (3,5,7),false,(254491/500000)⟩⟩,
   .regular ⟨.polynomial 47,[5, 93],⟨areaIndex (0,2,3),true,(350907/500000)⟩⟩, .regular ⟨.polynomial 0,[94, 7],⟨areaIndex (0,3,9),true,(725127/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[7, 95],⟨areaIndex (2,3,5),true,(350907/500000)⟩⟩, .regular ⟨.polynomial 49,[96, 9],⟨areaIndex (3,5,9),true,(725127/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 129, 117],⟨areaIndex (0,1,3),true,(73447/200000)⟩⟩, .regular ⟨.polynomial 51,[8, 17, 109],⟨areaIndex (0,2,4),true,(201967/500000)⟩⟩,
   .regular ⟨.polynomial 52,[7, 120, 15],⟨areaIndex (1,2,3),true,(439637/1000000)⟩⟩, .regular ⟨.polynomial 53,[25, 64, 103],⟨areaIndex (2,3,4),true,(10723/31250)⟩⟩,
   .regular ⟨.polynomial 54,[112, 64, 24],⟨areaIndex (2,4,5),true,(106031/250000)⟩⟩, .regular ⟨.polynomial 55,[105, 26, 97],⟨areaIndex (3,4,9),true,(335711/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(335711/1000000)⟩, ⟨areaIndex (2,4,5),true,(106031/250000)⟩, ⟨areaIndex (2,3,4),true,(10723/31250)⟩,
   ⟨areaIndex (1,2,3),true,(439637/1000000)⟩, ⟨areaIndex (0,2,4),true,(201967/500000)⟩, ⟨areaIndex (0,1,3),true,(73447/200000)⟩,
   ⟨areaIndex (3,5,9),true,(725127/1000000)⟩, ⟨areaIndex (2,3,5),true,(350907/500000)⟩, ⟨areaIndex (0,3,9),true,(725127/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(350907/500000)⟩, ⟨areaIndex (3,5,7),false,(254491/500000)⟩, ⟨areaIndex (1,2,7),true,(186741/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[26, 60, 97],⟨areaIndex (4,5,9),true,(409563/1000000)⟩⟩, .regular ⟨.polynomial 57,[63, 98, 17],⟨areaIndex (5,8,9),true,(14199/40000)⟩⟩,
   .regular ⟨.polynomial 58,[147, 10, 7, 79, 95],⟨areaIndex (0,1,9),true,(119201/1000000)⟩⟩, .regular ⟨.polynomial 59,[145, 11, 0, 140, 97],⟨areaIndex (0,5,9),true,(95239/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[43, 120, 130, 11, 94],⟨areaIndex (2,5,9),true,(3489/25000)⟩⟩, .regular ⟨.polynomial 61,[7, 71, 12, 119, 41],⟨areaIndex (2,3,7),true,(32953/200000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 109, 141, 0, 18],⟨areaIndex (2,3,8),true,(87003/500000)⟩⟩, .regular ⟨.polynomial 62,[142, 123, 15, 0, 100],⟨areaIndex (3,8,9),true,(151379/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[145, 0, 143, 14, 99],⟨areaIndex (3,5,8),true,(51779/500000)⟩⟩, .regular ⟨.polynomial 12,[144, 26, 17, 112, 21],⟨areaIndex (3,8,9),true,(47397/250000)⟩⟩,
   .regular ⟨.polynomial 13,[135, 117, 134, 118, 20],⟨areaIndex (1,3,4),true,(349573/1000000)⟩⟩, .regular ⟨.polynomial 63,[153, 18, 148, 50, 99],⟨areaIndex (0,2,5),true,(12227/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(12227/125000)⟩, ⟨areaIndex (1,3,4),true,(349573/1000000)⟩, ⟨areaIndex (3,8,9),true,(47397/250000)⟩,
   ⟨areaIndex (3,5,8),true,(51779/500000)⟩, ⟨areaIndex (3,8,9),true,(151379/1000000)⟩, ⟨areaIndex (2,3,8),true,(87003/500000)⟩,
   ⟨areaIndex (2,3,7),true,(32953/200000)⟩, ⟨areaIndex (2,5,9),true,(3489/25000)⟩, ⟨areaIndex (0,5,9),true,(95239/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(119201/1000000)⟩, ⟨areaIndex (5,8,9),true,(14199/40000)⟩, ⟨areaIndex (4,5,9),true,(409563/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 64,[0, 120, 145, 19, 48],⟨areaIndex (0,3,5),true,(1719/15625)⟩⟩, .regular ⟨.polynomial 65,[52, 19, 138, 8, 51],⟨areaIndex (1,5,9),true,(364893/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[139, 12, 0, 5, 99],⟨areaIndex (1,5,8),true,(38543/125000)⟩⟩, .regular ⟨.polynomial 66,[12, 131, 23, 141, 102],⟨areaIndex (0,2,9),true,(111547/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[24, 113, 12, 33, 101],⟨areaIndex (0,7,9),true,(53773/500000)⟩⟩, .regular ⟨.polynomial 15,[143, 23, 3, 133, 104],⟨areaIndex (2,5,9),true,(72003/500000)⟩⟩,
   .regular ⟨.polynomial 68,[128, 116, 32, 78, 101],⟨areaIndex (2,4,9),true,(108091/1000000)⟩⟩, .regular ⟨.polynomial 16,[117, 28, 33, 59, 0, 154, 110],⟨areaIndex (2,4,8),true,(4463/40000)⟩⟩,
   .regular ⟨.polynomial 17,[117, 29, 130, 7, 2, 156, 111],⟨areaIndex (2,5,7),true,(1837/12500)⟩⟩, .regular ⟨.polynomial 18,[129, 4, 20, 157, 21, 153, 106],⟨areaIndex (0,4,7),true,(23673/125000)⟩⟩,
   .regular ⟨.polynomial 19,[125, 6, 37, 30, 15, 5, 47],⟨areaIndex (2,3,7),true,(94617/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 147, 2, 12, 137, 148, 113],⟨areaIndex (4,5,7),true,(42433/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(42433/200000)⟩, ⟨areaIndex (2,3,7),true,(94617/500000)⟩, ⟨areaIndex (0,4,7),true,(23673/125000)⟩,
   ⟨areaIndex (2,5,7),true,(1837/12500)⟩, ⟨areaIndex (2,4,8),true,(4463/40000)⟩, ⟨areaIndex (2,4,9),true,(108091/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(72003/500000)⟩, ⟨areaIndex (0,7,9),true,(53773/500000)⟩, ⟨areaIndex (0,2,9),true,(111547/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(38543/125000)⟩, ⟨areaIndex (1,5,9),true,(364893/1000000)⟩, ⟨areaIndex (0,3,5),true,(1719/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 69,[121, 27, 134, 149, 6, 148, 111],⟨areaIndex (2,5,7),true,(9829/62500)⟩⟩, .regular ⟨.polynomial 70,[41, 150, 23, 149, 122, 148, 112],⟨areaIndex (5,7,8),true,(4179/25000)⟩⟩,
   .regular ⟨.polynomial 71,[162, 6, 129, 30, 161, 140, 61],⟨areaIndex (0,7,8),true,(128971/1000000)⟩⟩, .regular ⟨.polynomial 72,[33, 141, 9, 134, 143, 3, 65],⟨areaIndex (4,7,9),true,(140403/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[121, 163, 21],⟨areaIndex (0,2,8),false,(15591/25000)⟩⟩, .regular ⟨.polynomial 73,[42, 2, 44],⟨areaIndex (0,2,8),true,(396939/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[165, 3, 133],⟨areaIndex (0,3,7),true,(314971/1000000)⟩⟩, .regular ⟨.polynomial 32,[122, 14, 48],⟨areaIndex (0,3,7),false,(230269/500000)⟩⟩,
   .regular ⟨.polynomial 75,[10, 15, 4],⟨areaIndex (0,4,9),true,(437333/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 16, 49],⟨areaIndex (0,8,9),true,(180897/500000)⟩⟩,
   .regular ⟨.polynomial 34,[45, 158, 11],⟨areaIndex (1,2,3),true,(18759/40000)⟩⟩, .regular ⟨.polynomial 35,[28, 15, 141],⟨areaIndex (2,3,4),true,(378581/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(378581/1000000)⟩, ⟨areaIndex (1,2,3),true,(18759/40000)⟩, ⟨areaIndex (0,8,9),true,(180897/500000)⟩,
   ⟨areaIndex (0,4,9),true,(437333/1000000)⟩, ⟨areaIndex (0,3,7),false,(230269/500000)⟩, ⟨areaIndex (0,3,7),true,(314971/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(396939/1000000)⟩, ⟨areaIndex (0,2,8),false,(15591/25000)⟩, ⟨areaIndex (4,7,9),true,(140403/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(128971/1000000)⟩, ⟨areaIndex (5,7,8),true,(4179/25000)⟩, ⟨areaIndex (2,5,7),true,(9829/62500)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[150, 11, 12],⟨areaIndex (2,4,5),true,(462429/1000000)⟩⟩, .regular ⟨.polynomial 38,[143, 27, 135],⟨areaIndex (3,4,9),true,(93897/250000)⟩⟩,
   .regular ⟨.polynomial 39,[29, 141, 12],⟨areaIndex (3,5,7),true,(181859/500000)⟩⟩, .regular ⟨.polynomial 40,[0, 124, 136],⟨areaIndex (3,7,9),false,(364317/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[16, 12, 137],⟨areaIndex (4,5,9),true,(6962/15625)⟩⟩, .regular ⟨.polynomial 42,[15, 138, 57],⟨areaIndex (5,8,9),true,(385437/1000000)⟩⟩,
   .support 43 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [149, 10] ⟨areaIndex (0,3,4),true,(76699/500000)⟩, .support 76 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [3, 61] ⟨areaIndex (3,4,9),false,(79921/125000)⟩,
   .regular ⟨.polynomial 44,[9],⟨areaIndex (1,2,5),true,(18759/40000)⟩⟩, .regular ⟨.polynomial 45,[52],⟨areaIndex (3,4,5),false,(149093/500000)⟩⟩,
   .regular ⟨.polynomial 46,[10],⟨areaIndex (2,4,5),false,(621419/1000000)⟩⟩, .regular ⟨.polynomial 46,[10],⟨areaIndex (2,3,4),false,(537571/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(537571/1000000)⟩, ⟨areaIndex (2,4,5),false,(621419/1000000)⟩, ⟨areaIndex (3,4,5),false,(149093/500000)⟩,
   ⟨areaIndex (1,2,5),true,(18759/40000)⟩, ⟨areaIndex (3,4,9),false,(79921/125000)⟩, ⟨areaIndex (0,3,4),true,(76699/500000)⟩,
   ⟨areaIndex (5,8,9),true,(385437/1000000)⟩, ⟨areaIndex (4,5,9),true,(6962/15625)⟩, ⟨areaIndex (3,7,9),false,(364317/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(181859/500000)⟩, ⟨areaIndex (3,4,9),true,(93897/250000)⟩, ⟨areaIndex (2,4,5),true,(462429/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[141, 41, 183, 18, 143, 138],⟨areaIndex (1,2,8),false,(241/400)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,1,5, false⟩,[20, 64, 22, 62, 191, 138, 78],⟨areaIndex (1,5,7),false,(156701/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[21, 65, 23, 63, 58, 166, 40],⟨areaIndex (3,7,9),true,(222061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,5, false⟩,[19, 154, 24, 186, 193, 139, 1],⟨areaIndex (1,5,8),false,(698061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[20, 155, 25, 187, 60, 1],⟨areaIndex (3,8,9),true,(23909/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,4, true⟩,[144, 2, 36, 22, 10, 20],⟨areaIndex (0,4,7),true,(48989/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[145, 3, 37, 23, 187, 162, 13],⟨areaIndex (4,5,7),true,(234079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,5, false⟩,[146, 2, 21, 190, 42, 61],⟨areaIndex (3,5,8),true,(112407/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,1,5, false⟩,[7, 71, 176, 67, 145, 4],⟨areaIndex (1,5,7),false,(77557/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[145, 1, 42, 180, 183, 173, 39],⟨areaIndex (2,8,9),true,(9779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 3, 33, 172, 22, 65],⟨areaIndex (2,3,7),true,(5021/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 4, 34, 173, 11, 13],⟨areaIndex (3,4,7),false,(365701/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(365701/1000000)⟩, ⟨areaIndex (2,3,7),true,(5021/25000)⟩, ⟨areaIndex (2,8,9),true,(9779/100000)⟩,
   ⟨areaIndex (1,5,7),false,(77557/125000)⟩, ⟨areaIndex (3,5,8),true,(112407/1000000)⟩, ⟨areaIndex (4,5,7),true,(234079/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(48989/250000)⟩, ⟨areaIndex (3,8,9),true,(23909/125000)⟩, ⟨areaIndex (1,5,8),false,(698061/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(222061/1000000)⟩, ⟨areaIndex (1,5,7),false,(156701/250000)⟩, ⟨areaIndex (1,2,8),false,(241/400)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[13, 5, 35, 174, 176, 22, 66],⟨areaIndex (3,7,9),true,(259117/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[14, 6, 36, 175, 14],⟨areaIndex (4,5,7),false,(74231/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,8,9, true⟩,[15, 7, 37, 176, 4, 160, 20],⟨areaIndex (7,8,9),true,(138569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, false⟩,[3, 162, 166, 169, 32, 9],⟨areaIndex (0,7,8),true,(129931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[20, 162, 11, 170, 5, 178, 174],⟨areaIndex (2,7,8),true,(21737/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[75, 39, 168, 9, 181, 47, 175],⟨areaIndex (2,8,9),true,(102319/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[151, 163, 5, 27, 75, 54, 50],⟨areaIndex (0,2,7),true,(86157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,3, false⟩,[152, 164, 6, 28, 54, 158],⟨areaIndex (0,3,7),false,(414837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[153, 165, 7, 29, 33, 23, 194],⟨areaIndex (1,2,7),true,(63561/250000)⟩⟩, .support 77 ⟨areaIndex (1,4,5), areaIndex (1,5,7), areaIndex (4,5,7), (20164/15625)⟩ [7, 12] ⟨areaIndex (1,4,5),false,(178711/250000)⟩,
   .regular ⟨.polynomial 47,[5, 173],⟨areaIndex (0,2,3),true,(141707/200000)⟩⟩, .regular ⟨.polynomial 0,[174, 8],⟨areaIndex (0,3,9),true,(738419/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(738419/1000000)⟩, ⟨areaIndex (0,2,3),true,(141707/200000)⟩, ⟨areaIndex (1,4,5),false,(178711/250000)⟩,
   ⟨areaIndex (1,2,7),true,(63561/250000)⟩, ⟨areaIndex (0,3,7),false,(414837/1000000)⟩, ⟨areaIndex (0,2,7),true,(86157/500000)⟩,
   ⟨areaIndex (2,8,9),true,(102319/1000000)⟩, ⟨areaIndex (2,7,8),true,(21737/200000)⟩, ⟨areaIndex (0,7,8),true,(129931/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(138569/1000000)⟩, ⟨areaIndex (4,5,7),false,(74231/200000)⟩, ⟨areaIndex (3,7,9),true,(259117/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 49,[175, 9],⟨areaIndex (3,5,9),true,(738419/1000000)⟩⟩, .regular ⟨.polynomial 51,[6, 19, 187],⟨areaIndex (0,2,4),true,(46127/100000)⟩⟩,
   .regular ⟨.polynomial 78,[209, 10, 177],⟨areaIndex (0,3,7),true,(315931/1000000)⟩⟩, .regular ⟨.polynomial 52,[165, 6, 199],⟨areaIndex (2,3,7),false,(86689/250000)⟩⟩,
   .regular ⟨.polynomial 79,[17, 51, 37],⟨areaIndex (2,3,5),true,(360911/500000)⟩⟩, .regular ⟨.polynomial 54,[191, 52, 22],⟨areaIndex (2,4,5),true,(484343/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[184, 25, 176],⟨areaIndex (3,4,9),true,(47159/125000)⟩⟩, .regular ⟨.polynomial 80,[23, 182, 53],⟨areaIndex (3,5,7),true,(372567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[165, 0, 177],⟨areaIndex (3,7,9),false,(88867/250000)⟩⟩, .regular ⟨.polynomial 60,[36, 197, 207, 4, 171],⟨areaIndex (2,5,9),true,(159573/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 185, 217, 189, 14],⟨areaIndex (3,4,8),true,(12117/125000)⟩⟩, .regular ⟨.polynomial 12,[218, 22, 11, 186, 15],⟨areaIndex (3,8,9),true,(13977/62500)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(13977/62500)⟩, ⟨areaIndex (3,4,8),true,(12117/125000)⟩, ⟨areaIndex (2,5,9),true,(159573/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(88867/250000)⟩, ⟨areaIndex (3,5,7),true,(372567/1000000)⟩, ⟨areaIndex (3,4,9),true,(47159/125000)⟩,
   ⟨areaIndex (2,4,5),true,(484343/1000000)⟩, ⟨areaIndex (2,3,5),true,(360911/500000)⟩, ⟨areaIndex (2,3,7),false,(86689/250000)⟩,
   ⟨areaIndex (0,3,7),true,(315931/1000000)⟩, ⟨areaIndex (0,2,4),true,(46127/100000)⟩, ⟨areaIndex (3,5,9),true,(738419/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 82,[226, 6, 217, 39, 14],⟨areaIndex (0,2,5),true,(4961/40000)⟩⟩, .regular ⟨.polynomial 64,[0, 193, 218, 8, 38],⟨areaIndex (0,3,5),true,(126587/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[1, 13, 0, 4, 124],⟨areaIndex (0,5,9),true,(123243/1000000)⟩⟩, .regular ⟨.polynomial 84,[201, 26, 197, 194, 11],⟨areaIndex (4,7,9),true,(144323/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[16, 185, 1, 27, 173],⟨areaIndex (0,7,9),true,(122537/1000000)⟩⟩, .regular ⟨.polynomial 85,[205, 1, 199, 10, 8],⟨areaIndex (2,4,9),true,(136463/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[188, 19, 24, 47, 0, 225, 181],⟨areaIndex (2,4,8),true,(3743/31250)⟩⟩, .regular ⟨.polynomial 71,[16, 0, 194, 17, 226, 205, 43],⟨areaIndex (0,7,8),true,(166281/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[183, 3, 31],⟨areaIndex (0,3,7),false,(405483/1000000)⟩⟩, .regular ⟨.polynomial 33,[1, 4, 30],⟨areaIndex (0,8,9),true,(427387/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 10, 192],⟨areaIndex (3,4,9),true,(6462/15625)⟩⟩, .support 76 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 35] ⟨areaIndex (3,7,9),true,(132863/500000)⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(132863/500000)⟩, ⟨areaIndex (3,4,9),true,(6462/15625)⟩, ⟨areaIndex (0,8,9),true,(427387/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(405483/1000000)⟩, ⟨areaIndex (0,7,8),true,(166281/1000000)⟩, ⟨areaIndex (2,4,8),true,(3743/31250)⟩,
   ⟨areaIndex (2,4,9),true,(136463/1000000)⟩, ⟨areaIndex (0,7,9),true,(122537/1000000)⟩, ⟨areaIndex (4,7,9),true,(144323/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(123243/1000000)⟩, ⟨areaIndex (0,3,5),true,(126587/1000000)⟩, ⟨areaIndex (0,2,5),true,(4961/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[3, 199, 4, 231, 24, 0],⟨areaIndex (3,8,9),true,(115153/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[188, 0, 3, 232, 188],⟨areaIndex (0,8,9),false,(463831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[189, 1, 4, 233, 189],⟨areaIndex (3,8,9),false,(1067/4000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,8, true⟩,[1, 36, 10, 7, 234, 0],⟨areaIndex (3,7,8),false,(22201/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(22201/250000)⟩, ⟨areaIndex (3,8,9),false,(1067/4000)⟩, ⟨areaIndex (0,8,9),false,(463831/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(115153/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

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
  exact false_of_endpoints (l := 203) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (22201/250000)) hb16
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmmStage0
