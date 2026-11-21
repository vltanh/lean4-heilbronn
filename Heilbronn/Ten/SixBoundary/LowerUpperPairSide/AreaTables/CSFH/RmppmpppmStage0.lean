module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(341761/500000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((20401/62500),(788577/1000000)), ((119863/1000000),(117717/200000)), ((21133/200000),(282323/500000)), ((10339/31250),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(689673/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(32898787259/40000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (2,3,4),false,(17117/40000)⟩, ⟨areaIndex (1,5,9),false,(193439997547/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,9),false,(688944580127/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(440267532403/500000000000)⟩,
   ⟨areaIndex (0,1,9),false,(342998648861/500000000000)⟩, ⟨areaIndex (0,1,4),false,(72993498391/100000000000)⟩, ⟨areaIndex (0,1,3),false,(193363615929/250000000000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(59732467597/500000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩,
   ⟨areaIndex (0,2,3),true,(7960094417/20000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (32898787259/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (37871881/40000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (193439997547/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (688944580127/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (440267532403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (342998648861/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (72993498391/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (193363615929/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (59732467597/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (7960094417/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 0 7 2 3 5 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 0 2 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 5 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 2 5 1 3 4 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 4 8 0 1 3 5

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,3,5,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def terms16 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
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

def relation21 : Relation := .fan (0,1,9) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,3,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,3,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,4,8) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,8,9) 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 7 9 0 2 3 5

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,5,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .six 0 4 2 3 5 9

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 2 5 0 3 7 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,2,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,2,7,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,5,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   clause16_holds S hbox hs,
   clause17_holds S hs,
   clause18_holds S hs,
   clause19_holds S hs,
   clause20_holds S hs,
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 28],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 28, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 51, 59, 55, 15],⟨areaIndex (0,2,5),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 3,[60, 41, 58, 43, 7],⟨areaIndex (0,1,3),true,(50413/250000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 39, 1, 48, 15],⟨areaIndex (1,2,5),true,(13457/125000)⟩⟩, .regular ⟨.polynomial 5,[36, 31, 35, 32, 3],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 27, 57, 38, 9],⟨areaIndex (0,3,9),true,(5623/50000)⟩⟩, .regular ⟨.polynomial 7,[42, 28, 39, 31, 10],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 23, 2, 24, 7],⟨areaIndex (2,5,8),true,(106857/1000000)⟩⟩, .regular ⟨.polynomial 9,[44, 54, 1, 61, 41, 56, 9],⟨areaIndex (0,3,7),true,(108329/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 49, 40, 6, 62, 51, 16],⟨areaIndex (0,4,7),true,(31381/250000)⟩⟩, .regular ⟨.polynomial 11,[62, 2, 33, 8, 59, 46, 12],⟨areaIndex (0,3,8),true,(99131/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(99131/1000000)⟩, ⟨areaIndex (0,4,7),true,(31381/250000)⟩, ⟨areaIndex (0,3,7),true,(108329/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106857/1000000)⟩, ⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (0,3,9),true,(5623/50000)⟩,
   ⟨areaIndex (2,5,7),true,(105223/1000000)⟩, ⟨areaIndex (1,2,5),true,(13457/125000)⟩, ⟨areaIndex (0,1,3),true,(50413/250000)⟩,
   ⟨areaIndex (0,2,5),true,(54217/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (4,5,7),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[53, 6, 35, 7, 51, 43, 14],⟨areaIndex (1,4,7),true,(12107/125000)⟩⟩, .regular ⟨.polynomial 13,[9, 29, 53, 61, 70, 35, 21],⟨areaIndex (1,4,8),true,(47587/500000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 59, 64, 51, 71, 32, 28],⟨areaIndex (5,7,9),true,(117601/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 61, 34],⟨areaIndex (0,3,5),true,(285131/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 17,[61],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 18,[67],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 19,[43],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 20,[51],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[33, 58, 66, 77, 72, 62, 42],⟨areaIndex (3,4,7),true,(4243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[32, 52, 11, 74, 15, 54, 43],⟨areaIndex (3,7,9),true,(23763/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[31, 42, 69, 11, 68, 0, 8],⟨areaIndex (7,8,9),true,(95987/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(95987/1000000)⟩, ⟨areaIndex (3,7,9),true,(23763/250000)⟩, ⟨areaIndex (3,4,7),true,(4243/40000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (0,3,5),true,(285131/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(117601/1000000)⟩, ⟨areaIndex (1,4,8),true,(47587/500000)⟩, ⟨areaIndex (1,4,7),true,(12107/125000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[31, 40, 70, 72, 14, 2, 44],⟨areaIndex (3,7,8),true,(127071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[31, 59, 64, 68, 11, 54, 47],⟨areaIndex (4,7,8),true,(14777/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[31, 56, 13, 69, 64, 58, 47],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 46, 18, 60, 85, 23, 84],⟨areaIndex (0,1,8),true,(529/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 47, 19, 61, 8],⟨areaIndex (2,3,8),false,(707143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 48, 20, 62, 65, 30],⟨areaIndex (2,4,8),false,(673371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 56, 64, 65, 21],⟨areaIndex (2,5,7),true,(26331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[32, 48, 0, 61, 11, 55],⟨areaIndex (3,5,7),false,(345923/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[33, 49, 1, 62, 33],⟨areaIndex (4,5,7),false,(683253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[34, 49, 24, 62, 86, 14],⟨areaIndex (0,2,8),true,(157639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[35, 50, 25, 63, 17, 34],⟨areaIndex (2,8,9),false,(42069/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[5, 9, 61, 65, 88, 1],⟨areaIndex (0,2,7),true,(100781/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(100781/1000000)⟩, ⟨areaIndex (2,8,9),false,(42069/62500)⟩, ⟨areaIndex (0,2,8),true,(157639/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(683253/1000000)⟩, ⟨areaIndex (3,5,7),false,(345923/500000)⟩, ⟨areaIndex (2,5,7),true,(26331/250000)⟩,
   ⟨areaIndex (2,4,8),false,(673371/1000000)⟩, ⟨areaIndex (2,3,8),false,(707143/1000000)⟩, ⟨areaIndex (0,1,8),true,(529/5000)⟩,
   ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(14777/125000)⟩, ⟨areaIndex (3,7,8),true,(127071/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[6, 10, 62, 66, 67, 27],⟨areaIndex (2,5,7),true,(110607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[2, 13, 62, 63, 95, 9, 92],⟨areaIndex (0,1,7),true,(120467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 53, 13, 57, 34, 95, 0],⟨areaIndex (0,1,8),true,(111297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[6, 54, 13, 55, 92, 20, 3],⟨areaIndex (0,2,8),true,(39153/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[7, 55, 14, 56, 71, 3],⟨areaIndex (2,5,8),true,(109517/1000000)⟩⟩, .regular ⟨.polynomial 21,[3, 86, 78],⟨areaIndex (0,1,9),true,(306467/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[81, 79, 15],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩, .regular ⟨.polynomial 23,[77, 69, 18],⟨areaIndex (2,3,8),true,(313071/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[45, 74, 7],⟨areaIndex (4,5,7),false,(67797/100000)⟩⟩, .regular ⟨.polynomial 24,[75, 71, 19],⟨areaIndex (2,4,8),true,(38027/125000)⟩⟩,
   .regular ⟨.polynomial 25,[9, 71, 31],⟨areaIndex (2,5,9),true,(40151/125000)⟩⟩, .regular ⟨.polynomial 26,[73, 72, 23],⟨areaIndex (2,8,9),true,(281987/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(281987/1000000)⟩, ⟨areaIndex (2,5,9),true,(40151/125000)⟩, ⟨areaIndex (2,4,8),true,(38027/125000)⟩,
   ⟨areaIndex (4,5,7),false,(67797/100000)⟩, ⟨areaIndex (2,3,8),true,(313071/1000000)⟩, ⟨areaIndex (1,3,9),true,(150647/500000)⟩,
   ⟨areaIndex (0,1,9),true,(306467/1000000)⟩, ⟨areaIndex (2,5,8),true,(109517/1000000)⟩, ⟨areaIndex (0,2,8),true,(39153/200000)⟩,
   ⟨areaIndex (0,1,8),true,(111297/1000000)⟩, ⟨areaIndex (0,1,7),true,(120467/1000000)⟩, ⟨areaIndex (2,5,7),true,(110607/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[105, 5, 6, 88, 52],⟨areaIndex (0,1,3),true,(221007/1000000)⟩⟩, .regular ⟨.polynomial 27,[102, 75, 9, 79, 19],⟨areaIndex (0,2,7),true,(106047/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 3, 82, 81, 30],⟨areaIndex (2,4,9),true,(56549/500000)⟩⟩, .regular ⟨.polynomial 5,[82, 77, 81, 10, 21],⟨areaIndex (2,5,7),true,(55487/500000)⟩⟩,
   .regular ⟨.polynomial 6,[106, 73, 103, 84, 31],⟨areaIndex (0,3,9),true,(15727/100000)⟩⟩, .regular ⟨.polynomial 7,[88, 74, 85, 77, 32],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 29,[85, 75, 3, 78, 33],⟨areaIndex (4,5,9),true,(122647/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 76, 4, 77, 34],⟨areaIndex (4,8,9),true,(12683/100000)⟩⟩,
   .regular ⟨.polynomial 8,[87, 71, 4, 72, 11],⟨areaIndex (2,5,8),true,(110421/1000000)⟩⟩, .regular ⟨.polynomial 31,[89, 1, 9, 78, 40],⟨areaIndex (3,8,9),true,(15531/125000)⟩⟩,
   .regular ⟨.polynomial 11,[109, 1, 80, 39, 106, 93, 59],⟨areaIndex (0,3,8),true,(117607/1000000)⟩⟩, .regular ⟨.polynomial 12,[100, 7, 37, 41, 98, 90, 39],⟨areaIndex (1,4,7),true,(12373/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(12373/100000)⟩, ⟨areaIndex (0,3,8),true,(117607/1000000)⟩, ⟨areaIndex (3,8,9),true,(15531/125000)⟩,
   ⟨areaIndex (2,5,8),true,(110421/1000000)⟩, ⟨areaIndex (4,8,9),true,(12683/100000)⟩, ⟨areaIndex (4,5,9),true,(122647/500000)⟩,
   ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (0,3,9),true,(15727/100000)⟩, ⟨areaIndex (2,5,7),true,(55487/500000)⟩,
   ⟨areaIndex (2,4,9),true,(56549/500000)⟩, ⟨areaIndex (0,2,7),true,(106047/1000000)⟩, ⟨areaIndex (0,1,3),true,(221007/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[95, 105, 44, 85, 41, 33, 71],⟨areaIndex (5,7,9),true,(17493/125000)⟩⟩, .regular ⟨.polynomial 15,[2, 107, 80],⟨areaIndex (0,3,5),true,(303607/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[63, 92, 10],⟨areaIndex (4,5,7),false,(677603/1000000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,5,9),false,(377353/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[73, 89, 109, 14, 5, 20, 6],⟨areaIndex (3,7,8),true,(72507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,4,5, false⟩,[74, 90, 110, 15, 114, 96, 10],⟨areaIndex (4,5,7),true,(155207/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,4,8, false⟩,[75, 91, 111, 16, 114, 20, 10],⟨areaIndex (4,7,8),true,(126719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[75, 86, 113, 8, 112, 40, 6],⟨areaIndex (7,8,9),true,(25407/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[73, 98, 8, 111, 25, 100, 89],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[49, 88, 12, 25, 105, 70],⟨areaIndex (2,4,8),false,(669441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[71, 4, 18, 100, 50, 94],⟨areaIndex (3,5,7),false,(685437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[72, 87, 14, 25, 54, 7],⟨areaIndex (2,8,9),false,(77361/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(77361/125000)⟩, ⟨areaIndex (3,5,7),false,(685437/1000000)⟩, ⟨areaIndex (2,4,8),false,(669441/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (7,8,9),true,(25407/250000)⟩, ⟨areaIndex (4,7,8),true,(126719/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(155207/500000)⟩, ⟨areaIndex (3,7,8),true,(72507/500000)⟩, ⟨areaIndex (2,5,9),false,(377353/500000)⟩,
   ⟨areaIndex (4,5,7),false,(677603/1000000)⟩, ⟨areaIndex (0,3,5),true,(303607/1000000)⟩, ⟨areaIndex (5,7,9),true,(17493/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[73, 88, 15, 26, 104, 93, 18],⟨areaIndex (3,8,9),true,(71723/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 6, 99, 103, 126, 33],⟨areaIndex (0,2,7),true,(106669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 7, 100, 104, 105, 17],⟨areaIndex (2,5,7),true,(111751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 100, 101, 133, 36, 33],⟨areaIndex (0,1,7),true,(127827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 91, 11, 95, 27, 133, 0],⟨areaIndex (0,1,8),true,(115093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[14, 92, 10, 93, 130, 58, 3],⟨areaIndex (0,2,8),true,(202773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[15, 93, 11, 94, 109, 3],⟨areaIndex (2,5,8),true,(27647/250000)⟩⟩, .regular ⟨.polynomial 21,[3, 124, 116],⟨areaIndex (0,1,9),true,(313827/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[119, 117, 11],⟨areaIndex (1,3,9),true,(151983/500000)⟩⟩, .regular ⟨.polynomial 23,[115, 107, 16],⟨areaIndex (2,3,8),true,(165507/500000)⟩⟩,
   .regular ⟨.polynomial 0,[83, 112, 7],⟨areaIndex (4,5,7),false,(338413/500000)⟩⟩, .regular ⟨.polynomial 24,[113, 109, 16],⟨areaIndex (2,4,8),true,(312719/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(312719/1000000)⟩, ⟨areaIndex (4,5,7),false,(338413/500000)⟩, ⟨areaIndex (2,3,8),true,(165507/500000)⟩,
   ⟨areaIndex (1,3,9),true,(151983/500000)⟩, ⟨areaIndex (0,1,9),true,(313827/1000000)⟩, ⟨areaIndex (2,5,8),true,(27647/250000)⟩,
   ⟨areaIndex (0,2,8),true,(202773/1000000)⟩, ⟨areaIndex (0,1,8),true,(115093/1000000)⟩, ⟨areaIndex (0,1,7),true,(127827/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111751/1000000)⟩, ⟨areaIndex (0,2,7),true,(106669/1000000)⟩, ⟨areaIndex (3,8,9),true,(71723/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 25,[9, 109, 23],⟨areaIndex (2,5,9),true,(68939/200000)⟩⟩, .regular ⟨.polynomial 35,[101, 18, 100],⟨areaIndex (4,5,7),true,(312719/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[143, 5, 6, 126, 90],⟨areaIndex (0,1,3),true,(1807/8000)⟩⟩, .regular ⟨.polynomial 27,[140, 113, 9, 117, 17],⟨areaIndex (0,2,7),true,(107643/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[124, 3, 120, 119, 68],⟨areaIndex (2,4,9),true,(23233/200000)⟩⟩, .regular ⟨.polynomial 5,[120, 115, 119, 10, 19],⟨areaIndex (2,5,7),true,(55887/500000)⟩⟩,
   .regular ⟨.polynomial 29,[121, 111, 1, 114, 69],⟨areaIndex (4,5,9),true,(123113/500000)⟩⟩, .regular ⟨.polynomial 8,[122, 106, 1, 107, 8],⟨areaIndex (2,5,8),true,(55359/500000)⟩⟩,
   .regular ⟨.polynomial 36,[38, 145, 7, 143, 124, 141, 72],⟨areaIndex (0,4,9),true,(224871/1000000)⟩⟩, .regular ⟨.polynomial 11,[144, 1, 115, 74, 141, 128, 94],⟨areaIndex (0,3,8),true,(7353/62500)⟩⟩,
   .regular ⟨.polynomial 37,[25, 75, 139, 129, 41, 4, 30],⟨areaIndex (0,3,7),true,(152421/1000000)⟩⟩, .regular ⟨.polynomial 12,[136, 5, 73, 77, 134, 126, 75],⟨areaIndex (1,4,7),true,(61937/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(61937/500000)⟩, ⟨areaIndex (0,3,7),true,(152421/1000000)⟩, ⟨areaIndex (0,3,8),true,(7353/62500)⟩,
   ⟨areaIndex (0,4,9),true,(224871/1000000)⟩, ⟨areaIndex (2,5,8),true,(55359/500000)⟩, ⟨areaIndex (4,5,9),true,(123113/500000)⟩,
   ⟨areaIndex (2,5,7),true,(55887/500000)⟩, ⟨areaIndex (2,4,9),true,(23233/200000)⟩, ⟨areaIndex (0,2,7),true,(107643/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(1807/8000)⟩, ⟨areaIndex (4,5,7),true,(312719/1000000)⟩, ⟨areaIndex (2,5,9),true,(68939/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 32,[131, 141, 34, 121, 77, 27, 107],⟨areaIndex (5,7,9),true,(71371/500000)⟩⟩, .regular ⟨.polynomial 15,[3, 143, 116],⟨areaIndex (0,3,5),true,(9489/31250)⟩⟩,
   .regular ⟨.polynomial 33,[99, 128, 8],⟨areaIndex (4,5,7),false,(676803/1000000)⟩⟩, .regular ⟨.polynomial 34,[8],⟨areaIndex (2,5,9),false,(376887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[111, 134, 5, 12, 148, 16, 122],⟨areaIndex (4,7,8),true,(131033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[110, 126, 146, 13, 7, 19, 28],⟨areaIndex (3,7,8),true,(1881/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[110, 121, 148, 8, 147, 33, 5],⟨areaIndex (7,8,9),true,(102287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[108, 133, 7, 146, 22, 135, 124],⟨areaIndex (3,7,9),true,(118287/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[84, 123, 12, 22, 140, 105],⟨areaIndex (2,4,8),false,(334557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[106, 19, 15, 135, 85, 129],⟨areaIndex (3,5,7),false,(68453/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[107, 122, 14, 22, 89, 6],⟨areaIndex (2,8,9),false,(30901/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[108, 123, 15, 23, 139, 128, 53],⟨areaIndex (3,8,9),true,(18107/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(18107/125000)⟩, ⟨areaIndex (2,8,9),false,(30901/50000)⟩, ⟨areaIndex (3,5,7),false,(68453/100000)⟩,
   ⟨areaIndex (2,4,8),false,(334557/500000)⟩, ⟨areaIndex (3,7,9),true,(118287/1000000)⟩, ⟨areaIndex (7,8,9),true,(102287/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1881/12500)⟩, ⟨areaIndex (4,7,8),true,(131033/1000000)⟩, ⟨areaIndex (2,5,9),false,(376887/500000)⟩,
   ⟨areaIndex (4,5,7),false,(676803/1000000)⟩, ⟨areaIndex (0,3,5),true,(9489/31250)⟩, ⟨areaIndex (5,7,9),true,(71371/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 134, 138, 161, 30],⟨areaIndex (0,2,7),true,(21539/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 135, 139, 140, 17],⟨areaIndex (2,5,7),true,(111847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 135, 136, 168, 33, 30],⟨areaIndex (0,1,7),true,(64777/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 126, 9, 130, 24, 168, 0],⟨areaIndex (0,1,8),true,(58009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 127, 11, 128, 165, 93, 3],⟨areaIndex (0,2,8),true,(204671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[14, 128, 12, 129, 144, 3],⟨areaIndex (2,5,8),true,(27683/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 159, 151],⟨areaIndex (0,1,9),true,(157777/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 160, 140],⟨areaIndex (0,2,9),true,(58739/200000)⟩⟩,
   .regular ⟨.polynomial 22,[155, 153, 12],⟨areaIndex (1,3,9),true,(304287/1000000)⟩⟩, .regular ⟨.polynomial 23,[151, 143, 15],⟨areaIndex (2,3,8),true,(2103/6250)⟩⟩,
   .regular ⟨.polynomial 0,[119, 148, 8],⟨areaIndex (4,5,7),false,(67673/100000)⟩⟩, .regular ⟨.polynomial 24,[149, 145, 18],⟨areaIndex (2,4,8),true,(317033/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(317033/1000000)⟩, ⟨areaIndex (4,5,7),false,(67673/100000)⟩, ⟨areaIndex (2,3,8),true,(2103/6250)⟩,
   ⟨areaIndex (1,3,9),true,(304287/1000000)⟩, ⟨areaIndex (0,2,9),true,(58739/200000)⟩, ⟨areaIndex (0,1,9),true,(157777/500000)⟩,
   ⟨areaIndex (2,5,8),true,(27683/250000)⟩, ⟨areaIndex (0,2,8),true,(204671/1000000)⟩, ⟨areaIndex (0,1,8),true,(58009/500000)⟩,
   ⟨areaIndex (0,1,7),true,(64777/500000)⟩, ⟨areaIndex (2,5,7),true,(111847/1000000)⟩, ⟨areaIndex (0,2,7),true,(21539/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 25,[10, 145, 23],⟨areaIndex (2,5,9),true,(347589/1000000)⟩⟩, .regular ⟨.polynomial 35,[137, 20, 136],⟨areaIndex (4,5,7),true,(317033/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[179, 5, 7, 162, 126],⟨areaIndex (0,1,3),true,(56747/250000)⟩⟩, .regular ⟨.polynomial 27,[176, 149, 10, 153, 18],⟨areaIndex (0,2,7),true,(107959/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[160, 3, 156, 155, 104],⟨areaIndex (2,4,9),true,(116543/1000000)⟩⟩, .regular ⟨.polynomial 5,[156, 151, 155, 11, 20],⟨areaIndex (2,5,7),true,(111849/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[157, 147, 1, 150, 105],⟨areaIndex (4,5,9),true,(246341/1000000)⟩⟩, .regular ⟨.polynomial 8,[158, 142, 1, 143, 8],⟨areaIndex (2,5,8),true,(13843/125000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 149, 35, 160, 111],⟨areaIndex (0,3,9),true,(157603/1000000)⟩⟩, .regular ⟨.polynomial 36,[75, 182, 8, 180, 161, 178, 109],⟨areaIndex (0,4,9),true,(56313/250000)⟩⟩,
   .regular ⟨.polynomial 11,[181, 2, 152, 111, 178, 165, 131],⟨areaIndex (0,3,8),true,(117651/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 112, 176, 166, 2, 5, 31],⟨areaIndex (0,3,7),true,(152793/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(152793/1000000)⟩, ⟨areaIndex (0,3,8),true,(117651/1000000)⟩, ⟨areaIndex (0,4,9),true,(56313/250000)⟩,
   ⟨areaIndex (0,3,9),true,(157603/1000000)⟩, ⟨areaIndex (2,5,8),true,(13843/125000)⟩, ⟨areaIndex (4,5,9),true,(246341/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111849/1000000)⟩, ⟨areaIndex (2,4,9),true,(116543/1000000)⟩, ⟨areaIndex (0,2,7),true,(107959/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(56747/250000)⟩, ⟨areaIndex (4,5,7),true,(317033/1000000)⟩, ⟨areaIndex (2,5,9),true,(347589/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 12,[173, 6, 110, 114, 171, 163, 112],⟨areaIndex (1,4,7),true,(7743/62500)⟩⟩, .regular ⟨.polynomial 32,[168, 178, 35, 158, 114, 29, 144],⟨areaIndex (5,7,9),true,(2232/15625)⟩⟩,
   .regular ⟨.polynomial 15,[3, 180, 153],⟨areaIndex (0,3,5),true,(303651/1000000)⟩⟩, .regular ⟨.polynomial 33,[136, 165, 9],⟨areaIndex (4,5,7),false,(84591/125000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (2,5,9),false,(753659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[148, 171, 5, 13, 185, 17, 159],⟨areaIndex (4,7,8),true,(65937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[147, 163, 183, 14, 7, 20, 30],⟨areaIndex (3,7,8),true,(151453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[147, 158, 185, 8, 184, 35, 5],⟨areaIndex (7,8,9),true,(20467/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[145, 170, 7, 183, 23, 172, 161],⟨areaIndex (3,7,9),true,(4733/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[121, 160, 13, 23, 177, 142],⟨areaIndex (2,4,8),false,(133817/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[143, 20, 16, 172, 122, 166],⟨areaIndex (3,5,7),false,(136889/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[144, 159, 15, 23, 126, 6],⟨areaIndex (2,8,9),false,(617919/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(617919/1000000)⟩, ⟨areaIndex (3,5,7),false,(136889/200000)⟩, ⟨areaIndex (2,4,8),false,(133817/200000)⟩,
   ⟨areaIndex (3,7,9),true,(4733/40000)⟩, ⟨areaIndex (7,8,9),true,(20467/200000)⟩, ⟨areaIndex (3,7,8),true,(151453/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(65937/500000)⟩, ⟨areaIndex (2,5,9),false,(753659/1000000)⟩, ⟨areaIndex (4,5,7),false,(84591/125000)⟩,
   ⟨areaIndex (0,3,5),true,(303651/1000000)⟩, ⟨areaIndex (5,7,9),true,(2232/15625)⟩, ⟨areaIndex (1,4,7),true,(7743/62500)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[145, 160, 16, 24, 176, 165, 90],⟨areaIndex (3,8,9),true,(145571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 7, 171, 175, 198, 32],⟨areaIndex (0,2,7),true,(26991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 8, 172, 176, 177, 18],⟨areaIndex (2,5,7),true,(6991/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[3, 7, 172, 173, 205, 35, 32],⟨areaIndex (0,1,7),true,(129959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 163, 9, 167, 25, 205, 0],⟨areaIndex (0,1,8),true,(116227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 164, 11, 165, 202, 130, 3],⟨areaIndex (0,2,8),true,(102537/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 195, 187],⟨areaIndex (0,1,9),true,(315959/1000000)⟩⟩, .regular ⟨.polynomial 38,[5, 196, 176],⟨areaIndex (0,2,9),true,(73491/250000)⟩⟩,
   .regular ⟨.polynomial 22,[191, 189, 11],⟨areaIndex (1,3,9),true,(12173/40000)⟩⟩, .regular ⟨.polynomial 23,[187, 179, 14],⟨areaIndex (2,3,8),true,(337453/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[155, 184, 7],⟨areaIndex (4,5,7),false,(676721/1000000)⟩⟩, .regular ⟨.polynomial 24,[185, 181, 17],⟨areaIndex (2,4,8),true,(158937/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(158937/500000)⟩, ⟨areaIndex (4,5,7),false,(676721/1000000)⟩, ⟨areaIndex (2,3,8),true,(337453/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(12173/40000)⟩, ⟨areaIndex (0,2,9),true,(73491/250000)⟩, ⟨areaIndex (0,1,9),true,(315959/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(102537/500000)⟩, ⟨areaIndex (0,1,8),true,(116227/1000000)⟩, ⟨areaIndex (0,1,7),true,(129959/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6991/62500)⟩, ⟨areaIndex (0,2,7),true,(26991/250000)⟩, ⟨areaIndex (3,8,9),true,(145571/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 25,[9, 181, 22],⟨areaIndex (2,5,9),true,(43463/125000)⟩⟩, .regular ⟨.polynomial 35,[173, 19, 172],⟨areaIndex (4,5,7),true,(158937/500000)⟩⟩,
   .regular ⟨.polynomial 3,[215, 5, 7, 198, 162],⟨areaIndex (0,1,3),true,(113623/500000)⟩⟩, .regular ⟨.polynomial 27,[212, 185, 9, 189, 17],⟨areaIndex (0,2,7),true,(5401/50000)⟩⟩,
   .regular ⟨.polynomial 28,[196, 3, 192, 191, 140],⟨areaIndex (2,4,9),true,(58279/500000)⟩⟩, .regular ⟨.polynomial 29,[192, 182, 0, 185, 140],⟨areaIndex (4,5,9),true,(123173/500000)⟩⟩,
   .regular ⟨.polynomial 8,[193, 177, 15, 178, 7],⟨areaIndex (2,5,8),true,(55373/500000)⟩⟩, .regular ⟨.polynomial 39,[11, 184, 33, 195, 146],⟨areaIndex (0,3,9),true,(789/5000)⟩⟩,
   .regular ⟨.polynomial 36,[110, 217, 7, 215, 196, 213, 144],⟨areaIndex (0,4,9),true,(225267/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 146, 210, 200, 1, 18, 28],⟨areaIndex (0,3,7),true,(152861/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[207, 19, 144, 148, 205, 197, 146],⟨areaIndex (1,4,7),true,(123889/1000000)⟩⟩, .regular ⟨.polynomial 32,[202, 212, 32, 192, 148, 26, 178],⟨areaIndex (5,7,9),true,(142861/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(142861/1000000)⟩, ⟨areaIndex (1,4,7),true,(123889/1000000)⟩, ⟨areaIndex (0,3,7),true,(152861/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(225267/1000000)⟩, ⟨areaIndex (0,3,9),true,(789/5000)⟩, ⟨areaIndex (2,5,8),true,(55373/500000)⟩,
   ⟨areaIndex (4,5,9),true,(123173/500000)⟩, ⟨areaIndex (2,4,9),true,(58279/500000)⟩, ⟨areaIndex (0,2,7),true,(5401/50000)⟩,
   ⟨areaIndex (0,1,3),true,(113623/500000)⟩, ⟨areaIndex (4,5,7),true,(158937/500000)⟩, ⟨areaIndex (2,5,9),true,(43463/125000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[8, 213, 193],⟨areaIndex (0,2,9),true,(14701/50000)⟩⟩, .regular ⟨.polynomial 41,[22, 194, 1],⟨areaIndex (2,5,9),true,(347717/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[8],⟨areaIndex (2,5,9),false,(376827/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[182, 205, 5, 11, 219, 15, 193],⟨areaIndex (4,7,8),true,(66019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[181, 197, 217, 12, 41, 18, 27],⟨areaIndex (3,7,8),true,(151699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[181, 192, 219, 42, 218, 32, 5],⟨areaIndex (7,8,9),true,(102341/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[179, 204, 7, 217, 21, 206, 195],⟨areaIndex (3,7,9),true,(11833/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[155, 194, 12, 21, 211, 176],⟨areaIndex (2,4,8),false,(669083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[177, 18, 29, 206, 156, 200],⟨areaIndex (3,5,7),false,(684437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[178, 193, 14, 21, 160, 6],⟨areaIndex (2,8,9),false,(308957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[179, 194, 15, 22, 210, 199, 124],⟨areaIndex (3,8,9),true,(14571/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[1, 5, 204, 205, 237, 30, 28],⟨areaIndex (0,1,7),true,(32513/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(32513/250000)⟩, ⟨areaIndex (3,8,9),true,(14571/100000)⟩, ⟨areaIndex (2,8,9),false,(308957/500000)⟩,
   ⟨areaIndex (3,5,7),false,(684437/1000000)⟩, ⟨areaIndex (2,4,8),false,(669083/1000000)⟩, ⟨areaIndex (3,7,9),true,(11833/100000)⟩,
   ⟨areaIndex (7,8,9),true,(102341/1000000)⟩, ⟨areaIndex (3,7,8),true,(151699/1000000)⟩, ⟨areaIndex (4,7,8),true,(66019/500000)⟩,
   ⟨areaIndex (2,5,9),false,(376827/500000)⟩, ⟨areaIndex (2,5,9),true,(347717/1000000)⟩, ⟨areaIndex (0,2,9),true,(14701/50000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 195, 7, 199, 21, 237, 0],⟨areaIndex (0,1,8),true,(4651/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[26, 196, 9, 197, 234, 162, 21],⟨areaIndex (0,2,8),true,(102577/500000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 227, 219],⟨areaIndex (0,1,9),true,(79013/250000)⟩⟩, .regular ⟨.polynomial 22,[222, 220, 8],⟨areaIndex (1,3,9),true,(30433/100000)⟩⟩,
   .regular ⟨.polynomial 23,[218, 210, 11],⟨areaIndex (2,3,8),true,(337699/1000000)⟩⟩, .regular ⟨.polynomial 24,[215, 211, 13],⟨areaIndex (2,4,8),true,(159019/500000)⟩⟩,
   .regular ⟨.polynomial 3,[243, 2, 3, 226, 190],⟨areaIndex (0,1,3),true,(45461/200000)⟩⟩, .regular ⟨.polynomial 27,[240, 213, 5, 217, 11],⟨areaIndex (0,2,7),true,(108031/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[19, 209, 23, 220, 171],⟨areaIndex (0,3,9),true,(78911/500000)⟩⟩, .regular ⟨.polynomial 36,[135, 242, 19, 240, 221, 238, 169],⟨areaIndex (0,4,9),true,(225269/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[15, 171, 235, 225, 1, 43, 19],⟨areaIndex (0,3,7),true,(152867/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 236, 216],⟨areaIndex (0,2,9),true,(294031/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(294031/1000000)⟩, ⟨areaIndex (0,3,7),true,(152867/1000000)⟩, ⟨areaIndex (0,4,9),true,(225269/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(78911/500000)⟩, ⟨areaIndex (0,2,7),true,(108031/1000000)⟩, ⟨areaIndex (0,1,3),true,(45461/200000)⟩,
   ⟨areaIndex (2,4,8),true,(159019/500000)⟩, ⟨areaIndex (2,3,8),true,(337699/1000000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩,
   ⟨areaIndex (0,1,9),true,(79013/250000)⟩, ⟨areaIndex (0,2,8),true,(102577/500000)⟩, ⟨areaIndex (0,1,8),true,(4651/40000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[203, 226, 1, 4, 240, 6, 214],⟨areaIndex (4,7,8),true,(33017/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[202, 218, 238, 5, 62, 8, 14],⟨areaIndex (3,7,8),true,(75877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[195, 210, 31, 8, 226, 215, 140],⟨areaIndex (3,8,9),true,(72869/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[17, 21, 220, 221, 253, 14, 12],⟨areaIndex (0,1,7),true,(130073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[19, 211, 2, 215, 9, 253, 0],⟨areaIndex (0,1,8),true,(58143/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[42, 212, 4, 213, 250, 178, 9],⟨areaIndex (0,2,8),true,(205169/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 243, 235],⟨areaIndex (0,1,9),true,(316073/1000000)⟩⟩, .regular ⟨.polynomial 23,[233, 225, 5],⟨areaIndex (2,3,8),true,(168877/500000)⟩⟩,
   .regular ⟨.polynomial 24,[230, 226, 7],⟨areaIndex (2,4,8),true,(79517/250000)⟩⟩, .regular ⟨.polynomial 3,[258, 17, 2, 241, 205],⟨areaIndex (0,1,3),true,(113659/500000)⟩⟩,
   .regular ⟨.polynomial 27,[255, 228, 4, 232, 26],⟨areaIndex (0,2,7),true,(108033/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 224, 13, 235, 186],⟨areaIndex (0,3,9),true,(78913/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(78913/500000)⟩, ⟨areaIndex (0,2,7),true,(108033/1000000)⟩, ⟨areaIndex (0,1,3),true,(113659/500000)⟩,
   ⟨areaIndex (2,4,8),true,(79517/250000)⟩, ⟨areaIndex (2,3,8),true,(168877/500000)⟩, ⟨areaIndex (0,1,9),true,(316073/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(205169/1000000)⟩, ⟨areaIndex (0,1,8),true,(58143/500000)⟩, ⟨areaIndex (0,1,7),true,(130073/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(72869/500000)⟩, ⟨areaIndex (3,7,8),true,(75877/500000)⟩, ⟨areaIndex (4,7,8),true,(33017/250000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[29, 185, 249, 239, 0, 57, 33],⟨areaIndex (0,3,7),true,(38217/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[216, 239, 0, 2, 253, 4, 227],⟨areaIndex (4,7,8),true,(132073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[215, 231, 251, 3, 75, 6, 11],⟨areaIndex (3,7,8),true,(75883/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[29, 33, 232, 233, 265, 10, 8],⟨areaIndex (0,1,7),true,(65039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[31, 223, 1, 227, 6, 265, 0],⟨areaIndex (0,1,8),true,(1817/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[54, 224, 3, 225, 262, 190, 6],⟨areaIndex (0,2,8),true,(51293/250000)⟩⟩,
   .regular ⟨.polynomial 21,[2, 255, 247],⟨areaIndex (0,1,9),true,(158039/500000)⟩⟩, .regular ⟨.polynomial 24,[241, 237, 5],⟨areaIndex (2,4,8),true,(318073/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[265, 238, 2, 242, 36],⟨areaIndex (0,2,7),true,(54017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[224, 247, 8, 0, 261, 1, 235],⟨areaIndex (4,7,8),true,(66037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,1, false⟩,[36, 40, 239, 240, 272, 5, 3],⟨areaIndex (0,1,7),true,(130079/1000000)⟩⟩, .regular ⟨.polynomial 21,[0, 260, 252],⟨areaIndex (0,1,9),true,(316079/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(316079/1000000)⟩, ⟨areaIndex (0,1,7),true,(130079/1000000)⟩, ⟨areaIndex (4,7,8),true,(66037/500000)⟩,
   ⟨areaIndex (0,2,7),true,(54017/500000)⟩, ⟨areaIndex (2,4,8),true,(318073/1000000)⟩, ⟨areaIndex (0,1,9),true,(158039/500000)⟩,
   ⟨areaIndex (0,2,8),true,(51293/250000)⟩, ⟨areaIndex (0,1,8),true,(1817/15625)⟩, ⟨areaIndex (0,1,7),true,(65039/500000)⟩,
   ⟨areaIndex (3,7,8),true,(75883/500000)⟩, ⟨areaIndex (4,7,8),true,(132073/1000000)⟩, ⟨areaIndex (0,3,7),true,(38217/250000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 24,[246, 242, 2],⟨areaIndex (2,4,8),true,(159037/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159037/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(316079/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(30433/100000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(159037/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hsub : exported.all (state18.contains) = true := by decide +kernel
  intro e he
  exact hb19 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmpppmStage0
