module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmmmpmmmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmpStage0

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
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (3,5,8) true, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(164206821/200000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,3,5),false,(957046741/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(97190436649/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(876278216359/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,2),false,(2982878349/5000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60673/100000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(115459203/1000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (957046741/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (97190436649/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60673/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (115459203/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,3,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,3,9) 8

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,3,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 7 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 9 1 3 4 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 9 2 3 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 0 5 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 5 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 8 0 3 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 1 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 2 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 0 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 2 3 5 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 4 9 0 3 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 7 8 0 2 3 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,2,4,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,2,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,3,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (0,3,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,5,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,2,3,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (1,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,5,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,5,7,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (3,4,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (3,5,7,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((1),[(0,5,9),(0,3,9)]), ((20164/15625),[(0,5,9)]), ((20164/15625),[(0,3,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 5) (e := 0) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((38/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((38/125) : ℝ)^2 ≤ sarea (W 4) (W 5) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (38/125))
        (w := (38/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation49 : Relation := .fan (0,1,3) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,2,4) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,8) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (2,3,4) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,4,5) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (3,4,7) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,5,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 0 3 1 2 5 9

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 4 0 3 7 8

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 2 5 0 1 3 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 2 5 1 3 4 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 8 1 3 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 7 9 0 1 2 3

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,2,3,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def terms71 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms72 : SignedPoly := [((1),[(0,5,9),(0,8,9)]), ((1023/1000),[(0,5,9)]), ((-1023/1000),[(0,5,8)])]

def clause72 : Clause := [(terms72.index facts).getD []]

theorem clause72_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause72).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms72 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms72,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation73 : Relation := .fan (0,3,7) 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 0 3 2 4 8 9

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,5,7)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (0,8,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 8 9 0 3 4 5

def clause82 : Clause := [(relation82.index facts false).getD []]

def terms83 : SignedPoly := [((1),[(0,5,8),(0,3,8)]), ((1023/1000),[(0,5,8)]), ((1023/1000),[(0,3,5)])]

def clause83 : Clause := [(terms83.index facts).getD []]

theorem clause83_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause83).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms83 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 3) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms83,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms84 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause84 : Clause := [(terms84.index facts).getD []]

theorem clause84_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause84).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms84 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms84,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation85 : Relation := .six 4 8 1 2 3 5

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (0,2,3,7)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,4,7,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,3) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,3,4) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 5 1 3 7 8

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .affine (1,2,7,8)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (1,3,7,9)

def clause93 : Clause := [(relation93.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   clause71_holds S hs,
   clause72_holds S hs,
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   clause83_holds S hs,
   clause84_holds S hs,
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 54, 34],⟨areaIndex (0,2,8),false,(352323/500000)⟩⟩, .regular ⟨.polynomial 1,[9, 50, 18],⟨areaIndex (0,3,7),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[10, 57, 51],⟨areaIndex (3,7,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 2,[11, 57, 19],⟨areaIndex (0,8,9),false,(601137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[12, 58, 52],⟨areaIndex (3,8,9),false,(415137/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 58, 66, 62, 15],⟨areaIndex (0,1,9),true,(101599/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[64, 55, 63, 61, 14],⟨areaIndex (0,2,7),true,(114959/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 57, 60, 59, 14],⟨areaIndex (0,3,5),true,(109931/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[70, 41, 66, 53, 14],⟨areaIndex (0,2,9),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 7,[67, 40, 2, 45, 18],⟨areaIndex (2,3,7),true,(6891/62500)⟩⟩,
   .regular ⟨.polynomial 8,[68, 28, 64, 0, 8],⟨areaIndex (2,3,8),true,(124423/1000000)⟩⟩, .regular ⟨.polynomial 9,[66, 44, 64, 1, 21],⟨areaIndex (3,7,9),true,(23009/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23009/200000)⟩, ⟨areaIndex (2,3,8),true,(124423/1000000)⟩, ⟨areaIndex (2,3,7),true,(6891/62500)⟩,
   ⟨areaIndex (0,2,9),true,(52731/500000)⟩, ⟨areaIndex (0,3,5),true,(109931/1000000)⟩, ⟨areaIndex (0,2,7),true,(114959/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(101599/1000000)⟩, ⟨areaIndex (3,8,9),false,(415137/1000000)⟩, ⟨areaIndex (0,8,9),false,(601137/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(415137/1000000)⟩, ⟨areaIndex (0,3,7),false,(601137/1000000)⟩, ⟨areaIndex (0,2,8),false,(352323/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[66, 0, 65, 30, 10],⟨areaIndex (3,8,9),true,(31291/250000)⟩⟩, .regular ⟨.polynomial 11,[68, 26, 62, 34, 10],⟨areaIndex (0,5,7),true,(31251/250000)⟩⟩,
   .regular ⟨.polynomial 12,[68, 51, 62, 55, 9],⟨areaIndex (0,1,8),true,(31251/250000)⟩⟩, .regular ⟨.polynomial 13,[51, 1, 39, 8, 47, 70, 17],⟨areaIndex (0,4,7),true,(64473/500000)⟩⟩,
   .regular ⟨.polynomial 14,[60, 65, 39, 10, 58, 67, 24],⟨areaIndex (1,4,7),true,(101939/1000000)⟩⟩, .regular ⟨.polynomial 15,[53, 67, 41, 8, 49, 70, 19],⟨areaIndex (0,4,9),true,(146949/500000)⟩⟩,
   .regular ⟨.polynomial 16,[36, 9, 45, 71, 7, 67, 14],⟨areaIndex (2,3,7),true,(142931/1000000)⟩⟩, .regular ⟨.polynomial 17,[32, 80, 68, 62, 69, 61, 23],⟨areaIndex (0,5,7),true,(38469/250000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 62, 50, 64, 51, 63, 26],⟨areaIndex (4,5,7),true,(1951/12500)⟩⟩, .regular ⟨.polynomial 19,[51, 62, 48, 64, 50, 63, 27],⟨areaIndex (5,7,8),true,(26231/200000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 47, 71, 11, 75, 49, 21],⟨areaIndex (3,7,9),true,(144839/1000000)⟩⟩, .regular ⟨.polynomial 21,[37, 66, 60, 47, 63, 43, 23],⟨areaIndex (1,4,8),true,(131931/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(131931/1000000)⟩, ⟨areaIndex (3,7,9),true,(144839/1000000)⟩, ⟨areaIndex (5,7,8),true,(26231/200000)⟩,
   ⟨areaIndex (4,5,7),true,(1951/12500)⟩, ⟨areaIndex (0,5,7),true,(38469/250000)⟩, ⟨areaIndex (2,3,7),true,(142931/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(146949/500000)⟩, ⟨areaIndex (1,4,7),true,(101939/1000000)⟩, ⟨areaIndex (0,4,7),true,(64473/500000)⟩,
   ⟨areaIndex (0,1,8),true,(31251/250000)⟩, ⟨areaIndex (0,5,7),true,(31251/250000)⟩, ⟨areaIndex (3,8,9),true,(31291/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[43, 55, 52, 47, 57, 3, 26],⟨areaIndex (4,7,9),true,(123613/1000000)⟩⟩, .regular ⟨.polynomial 23,[17, 39, 75, 47, 78, 40, 25],⟨areaIndex (0,4,8),true,(24533/200000)⟩⟩,
   .regular ⟨.polynomial 24,[61, 40, 54, 48, 59, 41, 26],⟨areaIndex (2,4,8),true,(120747/1000000)⟩⟩, .regular ⟨.polynomial 25,[82, 41, 45, 9, 81, 2, 28],⟨areaIndex (0,7,8),true,(11667/125000)⟩⟩,
   .regular ⟨.polynomial 26,[61, 0, 81, 55, 19, 46, 38],⟨areaIndex (7,8,9),true,(11653/125000)⟩⟩, .regular ⟨.polynomial 27,[14, 83, 70],⟨areaIndex (0,1,3),true,(77751/250000)⟩⟩,
   .regular ⟨.polynomial 28,[23, 14, 61],⟨areaIndex (0,2,4),true,(67381/200000)⟩⟩, .regular ⟨.polynomial 29,[24, 3, 58],⟨areaIndex (0,2,8),true,(60259/200000)⟩⟩,
   .regular ⟨.polynomial 30,[86, 4, 50],⟨areaIndex (0,3,7),true,(34917/125000)⟩⟩, .regular ⟨.polynomial 31,[41, 82, 10],⟨areaIndex (0,3,7),false,(274649/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 83, 47],⟨areaIndex (0,5,9),true,(84969/250000)⟩⟩, .regular ⟨.polynomial 33,[7, 84, 6],⟨areaIndex (0,8,9),true,(6989/25000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(6989/25000)⟩, ⟨areaIndex (0,5,9),true,(84969/250000)⟩, ⟨areaIndex (0,3,7),false,(274649/500000)⟩,
   ⟨areaIndex (0,3,7),true,(34917/125000)⟩, ⟨areaIndex (0,2,8),true,(60259/200000)⟩, ⟨areaIndex (0,2,4),true,(67381/200000)⟩,
   ⟨areaIndex (0,1,3),true,(77751/250000)⟩, ⟨areaIndex (7,8,9),true,(11653/125000)⟩, ⟨areaIndex (0,7,8),true,(11667/125000)⟩,
   ⟨areaIndex (2,4,8),true,(120747/1000000)⟩, ⟨areaIndex (0,4,8),true,(24533/200000)⟩, ⟨areaIndex (4,7,9),true,(123613/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[83, 78, 17],⟨areaIndex (1,2,3),true,(328931/1000000)⟩⟩, .regular ⟨.polynomial 35,[78, 13, 59],⟨areaIndex (1,3,4),true,(317931/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[77, 76, 9],⟨areaIndex (1,8,9),true,(34903/125000)⟩⟩, .regular ⟨.polynomial 37,[28, 12, 61],⟨areaIndex (2,3,4),true,(33817/100000)⟩⟩,
   .regular ⟨.polynomial 38,[71, 70, 19],⟨areaIndex (2,4,5),true,(1069/3125)⟩⟩, .regular ⟨.polynomial 39,[71, 68, 19],⟨areaIndex (2,5,8),true,(63431/200000)⟩⟩,
   .regular ⟨.polynomial 40,[64, 29, 56],⟨areaIndex (3,4,9),true,(77791/250000)⟩⟩, .regular ⟨.polynomial 41,[63, 61, 21],⟨areaIndex (3,5,7),true,(63431/200000)⟩⟩,
   .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(328931/1000000)⟩⟩, .regular ⟨.polynomial 43,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 44,[6],⟨areaIndex (2,4,5),false,(66183/100000)⟩⟩, .regular ⟨.polynomial 44,[6],⟨areaIndex (2,3,4),false,(2056/3125)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(2056/3125)⟩, ⟨areaIndex (2,4,5),false,(66183/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(328931/1000000)⟩, ⟨areaIndex (3,5,7),true,(63431/200000)⟩, ⟨areaIndex (3,4,9),true,(77791/250000)⟩,
   ⟨areaIndex (2,5,8),true,(63431/200000)⟩, ⟨areaIndex (2,4,5),true,(1069/3125)⟩, ⟨areaIndex (2,3,4),true,(33817/100000)⟩,
   ⟨areaIndex (1,8,9),true,(34903/125000)⟩, ⟨areaIndex (1,3,4),true,(317931/1000000)⟩, ⟨areaIndex (1,2,3),true,(328931/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,1,2, true⟩,[59, 89, 102, 33, 60, 54],⟨areaIndex (1,2,8),false,(604729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,9, false⟩,[60, 90, 103, 34, 40, 94, 82],⟨areaIndex (2,8,9),true,(18881/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[60, 31, 17, 43, 102, 9, 74],⟨areaIndex (4,5,7),true,(171119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[61, 40, 105, 19, 103, 10, 75],⟨areaIndex (4,5,8),true,(3719/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[61, 83, 36, 45, 105, 85, 9],⟨areaIndex (3,7,9),true,(37081/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[62, 84, 37, 46, 17, 3, 67],⟨areaIndex (7,8,9),true,(56503/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[20, 72, 26, 108, 112, 35],⟨areaIndex (2,3,8),true,(70849/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,9, false⟩,[21, 73, 27, 109, 46, 88, 81],⟨areaIndex (2,8,9),true,(95109/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[22, 74, 28, 110, 109, 3],⟨areaIndex (3,8,9),true,(148889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[65, 4, 106, 24, 115, 48],⟨areaIndex (0,2,7),true,(119421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[66, 5, 107, 25, 66],⟨areaIndex (0,3,7),false,(127183/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[67, 2, 23, 113, 67],⟨areaIndex (0,8,9),false,(17039/31250)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),false,(17039/31250)⟩, ⟨areaIndex (0,3,7),false,(127183/250000)⟩, ⟨areaIndex (0,2,7),true,(119421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(148889/1000000)⟩, ⟨areaIndex (2,8,9),true,(95109/1000000)⟩, ⟨areaIndex (2,3,8),true,(70849/500000)⟩,
   ⟨areaIndex (7,8,9),true,(56503/500000)⟩, ⟨areaIndex (3,7,9),true,(37081/200000)⟩, ⟨areaIndex (4,5,8),true,(3719/31250)⟩,
   ⟨areaIndex (4,5,7),true,(171119/1000000)⟩, ⟨areaIndex (2,8,9),true,(18881/200000)⟩, ⟨areaIndex (1,2,8),false,(604729/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 6, 109, 32, 122, 106, 105],⟨areaIndex (1,2,7),true,(4989/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[67, 42, 103, 0, 16, 104],⟨areaIndex (1,5,7),true,(153119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[67, 93, 45, 1, 23, 6, 76],⟨areaIndex (7,8,9),true,(57799/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,0,4, true⟩,[14, 90, 102, 2, 123, 32, 37],⟨areaIndex (0,4,7),true,(9047/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[67, 77, 102, 2, 40, 12, 78],⟨areaIndex (4,7,8),true,(99213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 85, 23, 10, 127, 35, 124],⟨areaIndex (0,1,8),true,(16923/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[19, 15, 96, 97, 26, 101],⟨areaIndex (2,3,7),true,(145039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 16, 97, 98, 21, 91],⟨areaIndex (3,5,7),false,(63903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[69, 82, 11, 90, 103, 27, 96],⟨areaIndex (2,5,8),true,(69629/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[70, 83, 12, 91, 2, 100, 95],⟨areaIndex (2,7,8),true,(99973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[71, 84, 13, 92, 26, 19, 83],⟨areaIndex (5,7,8),true,(139797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 89, 91, 104, 99, 97],⟨areaIndex (2,8,9),true,(120069/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(120069/1000000)⟩, ⟨areaIndex (5,7,8),true,(139797/1000000)⟩, ⟨areaIndex (2,7,8),true,(99973/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(69629/200000)⟩, ⟨areaIndex (3,5,7),false,(63903/100000)⟩, ⟨areaIndex (2,3,7),true,(145039/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(16923/100000)⟩, ⟨areaIndex (4,7,8),true,(99213/1000000)⟩, ⟨areaIndex (0,4,7),true,(9047/62500)⟩,
   ⟨areaIndex (7,8,9),true,(57799/500000)⟩, ⟨areaIndex (1,5,7),true,(153119/1000000)⟩, ⟨areaIndex (1,2,7),true,(4989/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.support 45 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (20164/15625)⟩ [37, 80] ⟨areaIndex (0,3,5),true,(16571/125000)⟩, .regular ⟨.polynomial 46,[3, 91],⟨areaIndex (0,2,3),true,(699823/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[92, 11],⟨areaIndex (0,3,9),true,(89431/125000)⟩⟩, .regular ⟨.polynomial 48,[5, 93],⟨areaIndex (2,3,5),true,(699823/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 130, 117],⟨areaIndex (0,1,3),true,(35523/100000)⟩⟩, .regular ⟨.polynomial 50,[19, 13, 108],⟨areaIndex (0,2,4),true,(357173/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 120, 11],⟨areaIndex (1,2,3),true,(90691/250000)⟩⟩, .regular ⟨.polynomial 52,[18, 118, 9],⟨areaIndex (1,2,8),true,(158849/500000)⟩⟩,
   .regular ⟨.polynomial 53,[122, 118, 27],⟨areaIndex (1,3,9),true,(74281/200000)⟩⟩, .regular ⟨.polynomial 54,[26, 54, 103],⟨areaIndex (2,3,4),true,(71089/200000)⟩⟩,
   .regular ⟨.polynomial 55,[113, 112, 31],⟨areaIndex (2,4,5),true,(357119/1000000)⟩⟩, .regular ⟨.polynomial 56,[105, 101, 18],⟨areaIndex (3,4,7),true,(285213/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(285213/1000000)⟩, ⟨areaIndex (2,4,5),true,(357119/1000000)⟩, ⟨areaIndex (2,3,4),true,(71089/200000)⟩,
   ⟨areaIndex (1,3,9),true,(74281/200000)⟩, ⟨areaIndex (1,2,8),true,(158849/500000)⟩, ⟨areaIndex (1,2,3),true,(90691/250000)⟩,
   ⟨areaIndex (0,2,4),true,(357173/1000000)⟩, ⟨areaIndex (0,1,3),true,(35523/100000)⟩, ⟨areaIndex (2,3,5),true,(699823/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(89431/125000)⟩, ⟨areaIndex (0,2,3),true,(699823/1000000)⟩, ⟨areaIndex (0,3,5),true,(16571/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 57,[104, 102, 13],⟨areaIndex (3,5,7),true,(325797/1000000)⟩⟩, .regular ⟨.polynomial 3,[147, 10, 8, 76, 95],⟨areaIndex (0,1,9),true,(116769/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 135, 77, 53, 94],⟨areaIndex (0,2,7),true,(120109/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 117, 11, 118, 40],⟨areaIndex (2,3,7),true,(29657/200000)⟩⟩,
   .regular ⟨.polynomial 59,[15, 33, 142, 12, 98],⟨areaIndex (3,5,8),true,(18833/200000)⟩⟩, .regular ⟨.polynomial 8,[15, 107, 143, 1, 30],⟨areaIndex (2,3,8),true,(969/6250)⟩⟩,
   .regular ⟨.polynomial 10,[144, 37, 15, 108, 31],⟨areaIndex (3,8,9),true,(82341/500000)⟩⟩, .regular ⟨.polynomial 60,[150, 119, 56, 46, 94],⟨areaIndex (0,2,5),true,(35431/250000)⟩⟩,
   .regular ⟨.polynomial 61,[47, 7, 135, 122, 46],⟨areaIndex (1,5,7),true,(45091/250000)⟩⟩, .regular ⟨.polynomial 62,[7, 126, 18, 138, 97],⟨areaIndex (0,2,9),true,(109947/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[49, 19, 122, 17, 139, 21, 104],⟨areaIndex (1,5,9),true,(389347/1000000)⟩⟩, .regular ⟨.polynomial 13,[13, 75, 119, 8, 12, 62, 49],⟨areaIndex (0,4,7),true,(91301/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(91301/500000)⟩, ⟨areaIndex (1,5,9),true,(389347/1000000)⟩, ⟨areaIndex (0,2,9),true,(109947/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(45091/250000)⟩, ⟨areaIndex (0,2,5),true,(35431/250000)⟩, ⟨areaIndex (3,8,9),true,(82341/500000)⟩,
   ⟨areaIndex (2,3,8),true,(969/6250)⟩, ⟨areaIndex (3,5,8),true,(18833/200000)⟩, ⟨areaIndex (2,3,7),true,(29657/200000)⟩,
   ⟨areaIndex (0,2,7),true,(120109/1000000)⟩, ⟨areaIndex (0,1,9),true,(116769/1000000)⟩, ⟨areaIndex (3,5,7),true,(325797/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 16,[114, 2, 26, 21, 6, 145, 36],⟨areaIndex (2,3,7),true,(176377/1000000)⟩⟩, .regular ⟨.polynomial 17,[110, 20, 146, 140, 62, 139, 101],⟨areaIndex (0,5,7),true,(17199/100000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 140, 128, 60, 129, 141, 104],⟨areaIndex (4,5,7),true,(34353/200000)⟩⟩, .regular ⟨.polynomial 19,[129, 140, 29, 142, 30, 141, 105],⟨areaIndex (5,7,8),true,(146517/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[67, 73, 118, 22, 154, 131, 52],⟨areaIndex (0,7,8),true,(1149/10000)⟩⟩, .regular ⟨.polynomial 65,[24, 32, 142, 9, 155, 56, 55],⟨areaIndex (0,1,8),true,(184611/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[64, 132, 18, 57, 144, 19, 56],⟨areaIndex (1,4,7),true,(172651/1000000)⟩⟩, .regular ⟨.polynomial 67,[146, 117, 8, 125, 22, 51, 103],⟨areaIndex (1,4,8),true,(83331/500000)⟩⟩,
   .regular ⟨.polynomial 24,[28, 118, 132, 126, 137, 52, 104],⟨areaIndex (2,4,8),true,(124353/1000000)⟩⟩, .regular ⟨.polynomial 68,[167, 52, 26, 154, 28, 131, 115],⟨areaIndex (1,7,9),true,(94331/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 160, 147],⟨areaIndex (0,1,3),true,(370611/1000000)⟩⟩, .regular ⟨.polynomial 69,[117, 161, 17],⟨areaIndex (0,2,8),false,(321303/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(321303/500000)⟩, ⟨areaIndex (0,1,3),true,(370611/1000000)⟩, ⟨areaIndex (1,7,9),true,(94331/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(124353/1000000)⟩, ⟨areaIndex (1,4,8),true,(83331/500000)⟩, ⟨areaIndex (1,4,7),true,(172651/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(184611/1000000)⟩, ⟨areaIndex (0,7,8),true,(1149/10000)⟩, ⟨areaIndex (5,7,8),true,(146517/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(34353/200000)⟩, ⟨areaIndex (0,5,7),true,(17199/100000)⟩, ⟨areaIndex (2,3,7),true,(176377/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[21, 7, 38],⟨areaIndex (0,2,8),true,(167491/500000)⟩⟩, .regular ⟨.polynomial 30,[163, 8, 127],⟨areaIndex (0,3,7),true,(3009/10000)⟩⟩,
   .regular ⟨.polynomial 32,[12, 159, 123],⟨areaIndex (0,5,9),true,(35799/100000)⟩⟩, .regular ⟨.polynomial 33,[10, 160, 48],⟨areaIndex (0,8,9),true,(161749/500000)⟩⟩,
   .regular ⟨.polynomial 34,[51, 154, 15],⟨areaIndex (1,2,3),true,(197051/500000)⟩⟩, .regular ⟨.polynomial 35,[154, 9, 135],⟨areaIndex (1,3,4),true,(176331/500000)⟩⟩,
   .regular ⟨.polynomial 36,[153, 8, 51],⟨areaIndex (1,8,9),true,(302929/1000000)⟩⟩, .regular ⟨.polynomial 37,[25, 10, 137],⟨areaIndex (2,3,4),true,(372393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[147, 146, 17],⟨areaIndex (2,4,5),true,(71553/200000)⟩⟩, .regular ⟨.polynomial 41,[28, 135, 17],⟨areaIndex (3,5,7),true,(166841/500000)⟩⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(197051/500000)⟩⟩, .regular ⟨.polynomial 44,[3],⟨areaIndex (2,4,5),false,(627607/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(627607/1000000)⟩, ⟨areaIndex (1,2,5),true,(197051/500000)⟩, ⟨areaIndex (3,5,7),true,(166841/500000)⟩,
   ⟨areaIndex (2,4,5),true,(71553/200000)⟩, ⟨areaIndex (2,3,4),true,(372393/1000000)⟩, ⟨areaIndex (1,8,9),true,(302929/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(176331/500000)⟩, ⟨areaIndex (1,2,3),true,(197051/500000)⟩, ⟨areaIndex (0,8,9),true,(161749/500000)⟩,
   ⟨areaIndex (0,5,9),true,(35799/100000)⟩, ⟨areaIndex (0,3,7),true,(3009/10000)⟩, ⟨areaIndex (0,2,8),true,(167491/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 44,[3],⟨areaIndex (2,3,4),false,(128447/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[131, 24, 11, 34, 173, 4, 145],⟨areaIndex (4,5,7),true,(182449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[132, 32, 176, 13, 49, 46],⟨areaIndex (3,5,8),true,(96151/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[133, 33, 177, 14, 175, 6, 147],⟨areaIndex (4,5,8),true,(60323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[133, 155, 28, 37, 12, 52, 138],⟨areaIndex (7,8,9),true,(123103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[17, 55, 24, 38, 50, 158, 34],⟨areaIndex (3,7,9),true,(101617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[67, 144, 25, 180, 52, 29],⟨areaIndex (2,3,8),true,(6407/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[68, 145, 26, 181, 52, 1],⟨areaIndex (3,8,9),true,(167941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[136, 2, 177, 18, 54, 34],⟨areaIndex (0,2,7),true,(124713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[137, 3, 178, 19, 137],⟨areaIndex (0,3,7),false,(490903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[138, 2, 18, 184, 138],⟨areaIndex (0,8,9),false,(131549/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 6, 180, 30, 193, 51, 176],⟨areaIndex (1,2,7),true,(132713/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(132713/1000000)⟩, ⟨areaIndex (0,8,9),false,(131549/250000)⟩, ⟨areaIndex (0,3,7),false,(490903/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(124713/1000000)⟩, ⟨areaIndex (3,8,9),true,(167941/1000000)⟩, ⟨areaIndex (2,3,8),true,(6407/40000)⟩,
   ⟨areaIndex (3,7,9),true,(101617/500000)⟩, ⟨areaIndex (7,8,9),true,(123103/1000000)⟩, ⟨areaIndex (4,5,8),true,(60323/500000)⟩,
   ⟨areaIndex (3,5,8),true,(96151/1000000)⟩, ⟨areaIndex (4,5,7),true,(182449/1000000)⟩, ⟨areaIndex (2,3,4),false,(128447/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[137, 163, 29, 0, 17, 60, 146],⟨areaIndex (7,8,9),true,(62093/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[136, 146, 27, 40, 29, 9, 147],⟨areaIndex (4,7,8),true,(102731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[88, 11, 65, 7, 196, 27, 193],⟨areaIndex (0,1,8),true,(99779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 13, 165, 166, 89, 159],⟨areaIndex (3,5,7),false,(312209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[137, 150, 8, 158, 60, 19, 164],⟨areaIndex (2,5,8),true,(354453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[138, 151, 9, 159, 40, 168, 163],⟨areaIndex (2,7,8),true,(26043/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[139, 152, 10, 160, 20, 16, 151],⟨areaIndex (5,7,8),true,(73449/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 157, 16, 172, 167, 165],⟨areaIndex (2,8,9),true,(60351/500000)⟩⟩,
   .support 45 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (20164/15625)⟩ [29, 148] ⟨areaIndex (0,3,5),true,(69817/500000)⟩, .regular ⟨.polynomial 46,[3, 159],⟨areaIndex (0,2,3),true,(352011/500000)⟩⟩,
   .regular ⟨.polynomial 47,[160, 9],⟨areaIndex (0,3,9),true,(181009/250000)⟩⟩, .regular ⟨.polynomial 48,[5, 161],⟨areaIndex (2,3,5),true,(352011/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(352011/500000)⟩, ⟨areaIndex (0,3,9),true,(181009/250000)⟩, ⟨areaIndex (0,2,3),true,(352011/500000)⟩,
   ⟨areaIndex (0,3,5),true,(69817/500000)⟩, ⟨areaIndex (2,8,9),true,(60351/500000)⟩, ⟨areaIndex (5,7,8),true,(73449/500000)⟩,
   ⟨areaIndex (2,7,8),true,(26043/250000)⟩, ⟨areaIndex (2,5,8),true,(354453/1000000)⟩, ⟨areaIndex (3,5,7),false,(312209/500000)⟩,
   ⟨areaIndex (0,1,8),true,(99779/500000)⟩, ⟨areaIndex (4,7,8),true,(102731/1000000)⟩, ⟨areaIndex (7,8,9),true,(62093/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 49,[9, 198, 185],⟨areaIndex (0,1,3),true,(192779/500000)⟩⟩, .regular ⟨.polynomial 50,[16, 49, 176],⟨areaIndex (0,2,4),true,(80063/200000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 188, 49],⟨areaIndex (1,2,3),true,(40209/100000)⟩⟩, .regular ⟨.polynomial 52,[15, 186, 9],⟨areaIndex (1,2,8),true,(65977/200000)⟩⟩,
   .regular ⟨.polynomial 53,[190, 42, 22],⟨areaIndex (1,3,9),true,(78113/200000)⟩⟩, .regular ⟨.polynomial 54,[22, 44, 171],⟨areaIndex (2,3,4),true,(47191/125000)⟩⟩,
   .regular ⟨.polynomial 55,[181, 180, 28],⟨areaIndex (2,4,5),true,(368449/1000000)⟩⟩, .regular ⟨.polynomial 56,[173, 169, 17],⟨areaIndex (3,4,7),true,(288731/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[29, 170, 13],⟨areaIndex (3,5,7),true,(336049/1000000)⟩⟩, .regular ⟨.polynomial 3,[215, 10, 8, 59, 163],⟨areaIndex (0,1,9),true,(61599/500000)⟩⟩,
   .regular ⟨.polynomial 4,[12, 203, 60, 44, 162],⟨areaIndex (0,2,7),true,(125209/1000000)⟩⟩, .regular ⟨.polynomial 59,[14, 28, 209, 11, 165],⟨areaIndex (3,5,8),true,(1541/15625)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(1541/15625)⟩, ⟨areaIndex (0,2,7),true,(125209/1000000)⟩, ⟨areaIndex (0,1,9),true,(61599/500000)⟩,
   ⟨areaIndex (3,5,7),true,(336049/1000000)⟩, ⟨areaIndex (3,4,7),true,(288731/1000000)⟩, ⟨areaIndex (2,4,5),true,(368449/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(47191/125000)⟩, ⟨areaIndex (1,3,9),true,(78113/200000)⟩, ⟨areaIndex (1,2,8),true,(65977/200000)⟩,
   ⟨areaIndex (1,2,3),true,(40209/100000)⟩, ⟨areaIndex (0,2,4),true,(80063/200000)⟩, ⟨areaIndex (0,1,3),true,(192779/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 8,[14, 174, 210, 59, 26],⟨areaIndex (2,3,8),true,(41697/250000)⟩⟩, .regular ⟨.polynomial 10,[211, 31, 14, 175, 27],⟨areaIndex (3,8,9),true,(43917/250000)⟩⟩,
   .regular ⟨.polynomial 60,[217, 186, 47, 39, 161],⟨areaIndex (0,2,5),true,(8593/50000)⟩⟩, .regular ⟨.polynomial 61,[40, 6, 202, 189, 113],⟨areaIndex (1,5,7),true,(52057/250000)⟩⟩,
   .regular ⟨.polynomial 62,[6, 193, 17, 205, 164],⟨areaIndex (0,2,9),true,(11193/100000)⟩⟩, .regular ⟨.polynomial 63,[42, 18, 189, 16, 206, 20, 171],⟨areaIndex (1,5,9),true,(455737/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[12, 64, 186, 7, 11, 52, 116],⟨areaIndex (0,4,7),true,(206661/1000000)⟩⟩, .regular ⟨.polynomial 16,[181, 2, 25, 20, 6, 212, 32],⟨areaIndex (2,3,7),true,(192599/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[177, 19, 213, 207, 53, 206, 168],⟨areaIndex (0,5,7),true,(178389/1000000)⟩⟩, .regular ⟨.polynomial 19,[195, 206, 27, 208, 28, 207, 171],⟨areaIndex (5,7,8),true,(151033/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[56, 61, 184, 20, 220, 197, 45],⟨areaIndex (0,7,8),true,(129697/1000000)⟩⟩, .regular ⟨.polynomial 65,[22, 30, 208, 8, 221, 48, 121],⟨areaIndex (0,1,8),true,(104353/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(104353/500000)⟩, ⟨areaIndex (0,7,8),true,(129697/1000000)⟩, ⟨areaIndex (5,7,8),true,(151033/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(178389/1000000)⟩, ⟨areaIndex (2,3,7),true,(192599/1000000)⟩, ⟨areaIndex (0,4,7),true,(206661/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(455737/1000000)⟩, ⟨areaIndex (0,2,9),true,(11193/100000)⟩, ⟨areaIndex (1,5,7),true,(52057/250000)⟩,
   ⟨areaIndex (0,2,5),true,(8593/50000)⟩, ⟨areaIndex (3,8,9),true,(43917/250000)⟩, ⟨areaIndex (2,3,8),true,(41697/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 66,[54, 198, 16, 49, 210, 17, 122],⟨areaIndex (1,4,7),true,(49849/250000)⟩⟩, .regular ⟨.polynomial 67,[212, 183, 7, 191, 20, 45, 169],⟨areaIndex (1,4,8),true,(88869/500000)⟩⟩,
   .regular ⟨.polynomial 24,[26, 184, 198, 192, 203, 46, 170],⟨areaIndex (2,4,8),true,(62507/500000)⟩⟩, .regular ⟨.polynomial 68,[233, 45, 24, 220, 26, 197, 181],⟨areaIndex (1,7,9),true,(51733/500000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 226, 213],⟨areaIndex (0,1,3),true,(197353/500000)⟩⟩, .regular ⟨.polynomial 69,[183, 227, 16],⟨areaIndex (0,2,8),false,(315429/500000)⟩⟩,
   .regular ⟨.polynomial 29,[19, 7, 36],⟨areaIndex (0,2,8),true,(179539/500000)⟩⟩, .regular ⟨.polynomial 30,[229, 8, 193],⟨areaIndex (0,3,7),true,(315697/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[230, 184, 18],⟨areaIndex (0,8,9),false,(518469/1000000)⟩⟩, .regular ⟨.polynomial 32,[12, 226, 190],⟨areaIndex (0,5,9),true,(364389/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[11, 227, 45],⟨areaIndex (0,8,9),true,(346883/1000000)⟩⟩, .regular ⟨.polynomial 34,[47, 221, 15],⟨areaIndex (1,2,3),true,(52289/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(52289/125000)⟩, ⟨areaIndex (0,8,9),true,(346883/1000000)⟩, ⟨areaIndex (0,5,9),true,(364389/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(518469/1000000)⟩, ⟨areaIndex (0,3,7),true,(315697/1000000)⟩, ⟨areaIndex (0,2,8),true,(179539/500000)⟩,
   ⟨areaIndex (0,2,8),false,(315429/500000)⟩, ⟨areaIndex (0,1,3),true,(197353/500000)⟩, ⟨areaIndex (1,7,9),true,(51733/500000)⟩,
   ⟨areaIndex (2,4,8),true,(62507/500000)⟩, ⟨areaIndex (1,4,8),true,(88869/500000)⟩, ⟨areaIndex (1,4,7),true,(49849/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 35,[221, 10, 202],⟨areaIndex (1,3,4),true,(181869/500000)⟩⟩, .regular ⟨.polynomial 36,[220, 9, 48],⟨areaIndex (1,8,9),true,(80163/250000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 11, 204],⟨areaIndex (2,3,4),true,(192401/500000)⟩⟩, .regular ⟨.polynomial 41,[27, 201, 17],⟨areaIndex (3,5,7),true,(342657/1000000)⟩⟩,
   .support 71 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [32, 54] ⟨areaIndex (0,3,4),true,(75089/500000)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [7, 8] ⟨areaIndex (0,5,8),true,(2808/15625)⟩,
   .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(52289/125000)⟩⟩, .regular ⟨.polynomial 44,[4],⟨areaIndex (2,4,5),false,(307599/500000)⟩⟩,
   .regular ⟨.polynomial 44,[37],⟨areaIndex (2,3,4),false,(631551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[199, 25, 13, 34, 241, 38, 213],⟨areaIndex (4,5,7),true,(38127/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[200, 33, 244, 15, 49, 46],⟨areaIndex (3,5,8),true,(99661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[201, 34, 245, 16, 243, 40, 215],⟨areaIndex (4,5,8),true,(60881/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(60881/500000)⟩, ⟨areaIndex (3,5,8),true,(99661/1000000)⟩, ⟨areaIndex (4,5,7),true,(38127/200000)⟩,
   ⟨areaIndex (2,3,4),false,(631551/1000000)⟩, ⟨areaIndex (2,4,5),false,(307599/500000)⟩, ⟨areaIndex (1,2,5),true,(52289/125000)⟩,
   ⟨areaIndex (0,5,8),true,(2808/15625)⟩, ⟨areaIndex (0,3,4),true,(75089/500000)⟩, ⟨areaIndex (3,5,7),true,(342657/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(192401/500000)⟩, ⟨areaIndex (1,8,9),true,(80163/250000)⟩, ⟨areaIndex (1,3,4),true,(181869/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[201, 223, 29, 37, 13, 52, 206],⟨areaIndex (7,8,9),true,(126477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[19, 55, 26, 38, 50, 226, 35],⟨areaIndex (3,7,9),true,(26701/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[64, 212, 27, 248, 52, 30],⟨areaIndex (2,3,8),true,(169861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[65, 213, 28, 249, 52, 1],⟨areaIndex (3,8,9),true,(177633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[204, 2, 245, 20, 54, 35],⟨areaIndex (0,2,7),true,(128071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[205, 3, 246, 21, 205],⟨areaIndex (0,3,7),false,(480529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[206, 2, 19, 252, 206],⟨areaIndex (0,8,9),false,(64563/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 6, 248, 32, 261, 51, 244],⟨areaIndex (1,2,7),true,(33913/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[205, 231, 31, 0, 18, 60, 214],⟨areaIndex (7,8,9),true,(63703/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[204, 214, 29, 41, 31, 9, 215],⟨areaIndex (4,7,8),true,(10417/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[156, 11, 65, 7, 264, 29, 261],⟨areaIndex (0,1,8),true,(42181/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 13, 233, 234, 157, 227],⟨areaIndex (3,5,7),false,(309359/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(309359/500000)⟩, ⟨areaIndex (0,1,8),true,(42181/200000)⟩, ⟨areaIndex (4,7,8),true,(10417/100000)⟩,
   ⟨areaIndex (7,8,9),true,(63703/500000)⟩, ⟨areaIndex (1,2,7),true,(33913/250000)⟩, ⟨areaIndex (0,8,9),false,(64563/125000)⟩,
   ⟨areaIndex (0,3,7),false,(480529/1000000)⟩, ⟨areaIndex (0,2,7),true,(128071/1000000)⟩, ⟨areaIndex (3,8,9),true,(177633/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169861/1000000)⟩, ⟨areaIndex (3,7,9),true,(26701/125000)⟩, ⟨areaIndex (7,8,9),true,(126477/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[205, 218, 8, 226, 60, 53, 232],⟨areaIndex (2,5,8),true,(7177/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[206, 219, 9, 227, 41, 236, 231],⟨areaIndex (2,7,8),true,(53173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[207, 220, 10, 228, 22, 16, 219],⟨areaIndex (5,7,8),true,(30289/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 0, 225, 16, 240, 235, 233],⟨areaIndex (2,8,9),true,(120957/1000000)⟩⟩,
   .support 45 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (20164/15625)⟩ [30, 216] ⟨areaIndex (0,3,5),true,(14213/100000)⟩, .regular ⟨.polynomial 46,[3, 227],⟨areaIndex (0,2,3),true,(176549/250000)⟩⟩,
   .regular ⟨.polynomial 47,[228, 9],⟨areaIndex (0,3,9),true,(90907/125000)⟩⟩, .regular ⟨.polynomial 48,[5, 229],⟨areaIndex (2,3,5),true,(176549/250000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 266, 253],⟨areaIndex (0,1,3),true,(79381/200000)⟩⟩, .regular ⟨.polynomial 50,[16, 50, 244],⟨areaIndex (0,2,4),true,(106933/250000)⟩⟩,
   .regular ⟨.polynomial 73,[16, 268, 232],⟨areaIndex (0,7,8),false,(294529/1000000)⟩⟩, .regular ⟨.polynomial 51,[15, 257, 51],⟨areaIndex (1,2,3),true,(421251/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(421251/1000000)⟩, ⟨areaIndex (0,7,8),false,(294529/1000000)⟩, ⟨areaIndex (0,2,4),true,(106933/250000)⟩,
   ⟨areaIndex (0,1,3),true,(79381/200000)⟩, ⟨areaIndex (2,3,5),true,(176549/250000)⟩, ⟨areaIndex (0,3,9),true,(90907/125000)⟩,
   ⟨areaIndex (0,2,3),true,(176549/250000)⟩, ⟨areaIndex (0,3,5),true,(14213/100000)⟩, ⟨areaIndex (2,8,9),true,(120957/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(30289/200000)⟩, ⟨areaIndex (2,7,8),true,(53173/500000)⟩, ⟨areaIndex (2,5,8),true,(7177/20000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 52,[16, 255, 10],⟨areaIndex (1,2,8),true,(167499/500000)⟩⟩, .regular ⟨.polynomial 53,[259, 45, 23],⟨areaIndex (1,3,9),true,(205037/500000)⟩⟩,
   .regular ⟨.polynomial 54,[23, 47, 240],⟨areaIndex (2,3,4),true,(3103/8000)⟩⟩, .regular ⟨.polynomial 55,[250, 249, 29],⟨areaIndex (2,4,5),true,(75327/200000)⟩⟩,
   .regular ⟨.polynomial 56,[242, 238, 18],⟨areaIndex (3,4,7),true,(29017/100000)⟩⟩, .regular ⟨.polynomial 57,[30, 239, 14],⟨areaIndex (3,5,7),true,(172053/500000)⟩⟩,
   .regular ⟨.polynomial 3,[284, 11, 9, 61, 232],⟨areaIndex (0,1,9),true,(125819/1000000)⟩⟩, .regular ⟨.polynomial 4,[13, 272, 62, 47, 231],⟨areaIndex (0,2,7),true,(16041/125000)⟩⟩,
   .regular ⟨.polynomial 74,[5, 252, 257, 4, 178],⟨areaIndex (2,4,9),true,(157931/1000000)⟩⟩, .regular ⟨.polynomial 75,[233, 36, 40, 258, 15],⟨areaIndex (3,4,9),false,(2138/3125)⟩⟩,
   .regular ⟨.polynomial 8,[16, 244, 280, 62, 28],⟨areaIndex (2,3,8),true,(173949/1000000)⟩⟩, .regular ⟨.polynomial 10,[281, 33, 16, 245, 29],⟨areaIndex (3,8,9),true,(182091/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(182091/1000000)⟩, ⟨areaIndex (2,3,8),true,(173949/1000000)⟩, ⟨areaIndex (3,4,9),false,(2138/3125)⟩,
   ⟨areaIndex (2,4,9),true,(157931/1000000)⟩, ⟨areaIndex (0,2,7),true,(16041/125000)⟩, ⟨areaIndex (0,1,9),true,(125819/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(172053/500000)⟩, ⟨areaIndex (3,4,7),true,(29017/100000)⟩, ⟨areaIndex (2,4,5),true,(75327/200000)⟩,
   ⟨areaIndex (2,3,4),true,(3103/8000)⟩, ⟨areaIndex (1,3,9),true,(205037/500000)⟩, ⟨areaIndex (1,2,8),true,(167499/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 60,[287, 256, 50, 41, 231],⟨areaIndex (0,2,5),true,(183531/1000000)⟩⟩, .regular ⟨.polynomial 61,[42, 7, 272, 259, 183],⟨areaIndex (1,5,7),true,(110457/500000)⟩⟩,
   .regular ⟨.polynomial 76,[284, 23, 44, 248, 15],⟨areaIndex (3,5,8),true,(20913/200000)⟩⟩, .regular ⟨.polynomial 62,[8, 264, 20, 276, 235],⟨areaIndex (0,2,9),true,(56351/500000)⟩⟩,
   .regular ⟨.polynomial 63,[45, 21, 260, 19, 277, 23, 242],⟨areaIndex (1,5,9),true,(240373/500000)⟩⟩, .regular ⟨.polynomial 77,[247, 23, 25, 48, 8, 287, 241],⟨areaIndex (2,4,8),true,(125173/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[15, 69, 258, 10, 14, 58, 188],⟨areaIndex (0,4,7),true,(220539/1000000)⟩⟩, .regular ⟨.polynomial 16,[253, 3, 29, 24, 8, 284, 36],⟨areaIndex (2,3,7),true,(25169/125000)⟩⟩,
   .regular ⟨.polynomial 17,[249, 23, 285, 279, 58, 278, 240],⟨areaIndex (0,5,7),true,(90367/500000)⟩⟩, .regular ⟨.polynomial 19,[267, 278, 31, 280, 32, 279, 243],⟨areaIndex (5,7,8),true,(153523/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[62, 4, 256, 24, 292, 269, 49],⟨areaIndex (0,7,8),true,(34813/250000)⟩⟩, .regular ⟨.polynomial 65,[26, 34, 280, 10, 293, 52, 193],⟨areaIndex (0,1,8),true,(218743/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(218743/1000000)⟩, ⟨areaIndex (0,7,8),true,(34813/250000)⟩, ⟨areaIndex (5,7,8),true,(153523/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(90367/500000)⟩, ⟨areaIndex (2,3,7),true,(25169/125000)⟩, ⟨areaIndex (0,4,7),true,(220539/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(125173/1000000)⟩, ⟨areaIndex (1,5,9),true,(240373/500000)⟩, ⟨areaIndex (0,2,9),true,(56351/500000)⟩,
   ⟨areaIndex (3,5,8),true,(20913/200000)⟩, ⟨areaIndex (1,5,7),true,(110457/500000)⟩, ⟨areaIndex (0,2,5),true,(183531/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 66,[59, 270, 19, 53, 282, 20, 194],⟨areaIndex (1,4,7),true,(104871/500000)⟩⟩, .regular ⟨.polynomial 67,[284, 255, 8, 263, 23, 49, 241],⟨areaIndex (1,4,8),true,(36799/200000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 256, 270, 264, 275, 50, 242],⟨areaIndex (2,4,8),true,(125387/1000000)⟩⟩, .regular ⟨.polynomial 68,[305, 49, 27, 292, 30, 269, 253],⟨areaIndex (1,7,9),true,(21547/200000)⟩⟩,
   .regular ⟨.polynomial 27,[4, 298, 285],⟨areaIndex (0,1,3),true,(404743/1000000)⟩⟩, .regular ⟨.polynomial 69,[255, 299, 18],⟨areaIndex (0,2,8),false,(623697/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[22, 7, 40],⟨areaIndex (0,2,8),true,(186963/500000)⟩⟩, .regular ⟨.polynomial 30,[301, 8, 265],⟨areaIndex (0,3,7),true,(81313/250000)⟩⟩,
   .regular ⟨.polynomial 31,[0, 256, 297],⟨areaIndex (3,7,9),false,(73777/200000)⟩⟩, .regular ⟨.polynomial 70,[303, 257, 21],⟨areaIndex (0,8,9),false,(256023/500000)⟩⟩,
   .regular ⟨.polynomial 32,[13, 299, 263],⟨areaIndex (0,5,9),true,(183367/500000)⟩⟩, .regular ⟨.polynomial 33,[12, 300, 50],⟨areaIndex (0,8,9),true,(179829/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(179829/500000)⟩, ⟨areaIndex (0,5,9),true,(183367/500000)⟩, ⟨areaIndex (0,8,9),false,(256023/500000)⟩,
   ⟨areaIndex (3,7,9),false,(73777/200000)⟩, ⟨areaIndex (0,3,7),true,(81313/250000)⟩, ⟨areaIndex (0,2,8),true,(186963/500000)⟩,
   ⟨areaIndex (0,2,8),false,(623697/1000000)⟩, ⟨areaIndex (0,1,3),true,(404743/1000000)⟩, ⟨areaIndex (1,7,9),true,(21547/200000)⟩,
   ⟨areaIndex (2,4,8),true,(125387/1000000)⟩, ⟨areaIndex (1,4,8),true,(36799/200000)⟩, ⟨areaIndex (1,4,7),true,(104871/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 34,[52, 294, 16],⟨areaIndex (1,2,3),true,(107501/250000)⟩⟩, .regular ⟨.polynomial 36,[292, 9, 52],⟨areaIndex (1,8,9),true,(328141/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[208, 18, 284],⟨areaIndex (3,5,7),false,(76581/125000)⟩⟩, .regular ⟨.polynomial 41,[24, 273, 17],⟨areaIndex (3,5,7),true,(21943/62500)⟩⟩,
   .support 71 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [35, 58] ⟨areaIndex (0,3,4),true,(153869/1000000)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [6, 7] ⟨areaIndex (0,5,8),true,(183171/1000000)⟩,
   .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(107501/250000)⟩⟩, .regular ⟨.polynomial 44,[39],⟨areaIndex (2,3,4),false,(124673/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[270, 24, 12, 36, 270],⟨areaIndex (0,2,7),false,(182021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[271, 25, 13, 37, 313, 41, 285],⟨areaIndex (4,5,7),true,(196579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[272, 35, 316, 15, 314, 42, 286],⟨areaIndex (4,5,8),true,(15327/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[272, 294, 28, 39, 11, 55, 277],⟨areaIndex (7,8,9),true,(8021/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(8021/62500)⟩, ⟨areaIndex (4,5,8),true,(15327/125000)⟩, ⟨areaIndex (4,5,7),true,(196579/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(182021/500000)⟩, ⟨areaIndex (2,3,4),false,(124673/200000)⟩, ⟨areaIndex (1,2,5),true,(107501/250000)⟩,
   ⟨areaIndex (0,5,8),true,(183171/1000000)⟩, ⟨areaIndex (0,3,4),true,(153869/1000000)⟩, ⟨areaIndex (3,5,7),true,(21943/62500)⟩,
   ⟨areaIndex (3,5,7),false,(76581/125000)⟩, ⟨areaIndex (1,8,9),true,(328141/1000000)⟩, ⟨areaIndex (1,2,3),true,(107501/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[18, 58, 25, 40, 53, 297, 36],⟨areaIndex (3,7,9),true,(219477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[67, 283, 26, 319, 275, 4],⟨areaIndex (0,2,8),false,(154089/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[68, 284, 27, 320, 56, 30],⟨areaIndex (2,3,8),true,(175643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[69, 285, 28, 321, 56, 2],⟨areaIndex (3,8,9),true,(183227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,2, false⟩,[276, 3, 317, 20, 58, 36],⟨areaIndex (0,2,7),true,(65003/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[277, 4, 318, 21, 277],⟨areaIndex (0,3,7),false,(23733/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[278, 2, 18, 324, 278],⟨areaIndex (0,8,9),false,(51091/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 7, 320, 32, 333, 54, 316],⟨areaIndex (1,2,7),true,(2741/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[277, 303, 31, 0, 18, 64, 286],⟨areaIndex (7,8,9),true,(64371/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[276, 286, 29, 43, 31, 10, 287],⟨areaIndex (4,7,8),true,(10499/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[228, 18, 304, 38, 21, 15],⟨areaIndex (1,2,7),true,(2791/20000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[49, 289, 7, 297, 63, 55, 303],⟨areaIndex (2,5,8),true,(181609/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(181609/500000)⟩, ⟨areaIndex (1,2,7),true,(2791/20000)⟩, ⟨areaIndex (4,7,8),true,(10499/100000)⟩,
   ⟨areaIndex (7,8,9),true,(64371/500000)⟩, ⟨areaIndex (1,2,7),true,(2741/20000)⟩, ⟨areaIndex (0,8,9),false,(51091/100000)⟩,
   ⟨areaIndex (0,3,7),false,(23733/50000)⟩, ⟨areaIndex (0,2,7),true,(65003/500000)⟩, ⟨areaIndex (3,8,9),true,(183227/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(175643/1000000)⟩, ⟨areaIndex (0,2,8),false,(154089/250000)⟩, ⟨areaIndex (3,7,9),true,(219477/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[50, 290, 8, 298, 40, 307, 302],⟨areaIndex (2,7,8),true,(6733/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[51, 291, 9, 299, 21, 15, 290],⟨areaIndex (5,7,8),true,(77911/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[23, 0, 296, 47, 311, 306, 304],⟨areaIndex (2,8,9),true,(60617/500000)⟩⟩, .regular ⟨.polynomial 46,[2, 297],⟨areaIndex (0,2,3),true,(353789/500000)⟩⟩,
   .regular ⟨.polynomial 47,[298, 7],⟨areaIndex (0,3,9),true,(45537/62500)⟩⟩, .regular ⟨.polynomial 48,[4, 299],⟨areaIndex (2,3,5),true,(353789/500000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 47, 313],⟨areaIndex (0,2,4),true,(88709/200000)⟩⟩, .regular ⟨.polynomial 73,[13, 337, 301],⟨areaIndex (0,7,8),false,(14433/50000)⟩⟩,
   .regular ⟨.polynomial 51,[9, 326, 48],⟨areaIndex (1,2,3),true,(216951/500000)⟩⟩, .regular ⟨.polynomial 54,[18, 42, 307],⟨areaIndex (2,3,4),true,(39403/100000)⟩⟩,
   .regular ⟨.polynomial 55,[317, 316, 24],⟨areaIndex (2,4,5),true,(382579/1000000)⟩⟩, .regular ⟨.polynomial 56,[309, 305, 13],⟨areaIndex (3,4,7),true,(29099/100000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(29099/100000)⟩, ⟨areaIndex (2,4,5),true,(382579/1000000)⟩, ⟨areaIndex (2,3,4),true,(39403/100000)⟩,
   ⟨areaIndex (1,2,3),true,(216951/500000)⟩, ⟨areaIndex (0,7,8),false,(14433/50000)⟩, ⟨areaIndex (0,2,4),true,(88709/200000)⟩,
   ⟨areaIndex (2,3,5),true,(353789/500000)⟩, ⟨areaIndex (0,3,9),true,(45537/62500)⟩, ⟨areaIndex (0,2,3),true,(353789/500000)⟩,
   ⟨areaIndex (2,8,9),true,(60617/500000)⟩, ⟨areaIndex (5,7,8),true,(77911/500000)⟩, ⟨areaIndex (2,7,8),true,(6733/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 3,[350, 7, 43, 56, 298],⟨areaIndex (0,1,9),true,(63647/500000)⟩⟩, .regular ⟨.polynomial 79,[4, 319, 30, 53, 243],⟨areaIndex (1,2,7),true,(2799/20000)⟩⟩,
   .regular ⟨.polynomial 74,[4, 318, 323, 3, 244],⟨areaIndex (2,4,9),true,(80217/500000)⟩⟩, .regular ⟨.polynomial 75,[299, 31, 34, 324, 11],⟨areaIndex (3,4,9),false,(42077/62500)⟩⟩,
   .regular ⟨.polynomial 8,[12, 310, 346, 56, 22],⟨areaIndex (2,3,8),true,(89043/500000)⟩⟩, .regular ⟨.polynomial 10,[347, 28, 12, 311, 23],⟨areaIndex (3,8,9),true,(92877/500000)⟩⟩,
   .regular ⟨.polynomial 60,[353, 322, 43, 35, 297],⟨areaIndex (0,2,5),true,(23619/125000)⟩⟩, .regular ⟨.polynomial 80,[47, 321, 344, 59, 46],⟨areaIndex (0,2,7),true,(66381/500000)⟩⟩,
   .regular ⟨.polynomial 76,[350, 18, 38, 314, 12],⟨areaIndex (3,5,8),true,(3413/31250)⟩⟩, .regular ⟨.polynomial 62,[8, 330, 16, 342, 301],⟨areaIndex (0,2,9),true,(56537/500000)⟩⟩,
   .regular ⟨.polynomial 77,[312, 18, 19, 41, 7, 352, 306],⟨areaIndex (2,4,8),true,(63127/500000)⟩⟩, .regular ⟨.polynomial 13,[13, 62, 323, 3, 12, 51, 253],⟨areaIndex (0,4,7),true,(229323/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(229323/1000000)⟩, ⟨areaIndex (2,4,8),true,(63127/500000)⟩, ⟨areaIndex (0,2,9),true,(56537/500000)⟩,
   ⟨areaIndex (3,5,8),true,(3413/31250)⟩, ⟨areaIndex (0,2,7),true,(66381/500000)⟩, ⟨areaIndex (0,2,5),true,(23619/125000)⟩,
   ⟨areaIndex (3,8,9),true,(92877/500000)⟩, ⟨areaIndex (2,3,8),true,(89043/500000)⟩, ⟨areaIndex (3,4,9),false,(42077/62500)⟩,
   ⟨areaIndex (2,4,9),true,(80217/500000)⟩, ⟨areaIndex (1,2,7),true,(2799/20000)⟩, ⟨areaIndex (0,1,9),true,(63647/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 16,[318, 2, 23, 19, 7, 349, 29],⟨areaIndex (2,3,7),true,(103313/500000)⟩⟩, .regular ⟨.polynomial 17,[314, 56, 350, 344, 50, 343, 305],⟨areaIndex (0,5,7),true,(182079/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[54, 3, 320, 19, 356, 333, 42],⟨areaIndex (0,7,8),true,(72961/500000)⟩⟩, .regular ⟨.polynomial 65,[58, 27, 344, 8, 357, 44, 257],⟨areaIndex (0,1,8),true,(56387/250000)⟩⟩,
   .regular ⟨.polynomial 27,[0, 358, 345],⟨areaIndex (0,1,3),true,(102887/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 5, 336],⟨areaIndex (0,2,4),true,(91017/200000)⟩⟩,
   .regular ⟨.polynomial 30,[360, 3, 324],⟨areaIndex (0,3,7),true,(165961/500000)⟩⟩, .regular ⟨.polynomial 31,[0, 315, 356],⟨areaIndex (3,7,9),false,(72443/200000)⟩⟩,
   .regular ⟨.polynomial 70,[362, 316, 14],⟨areaIndex (0,8,9),false,(508383/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 358, 322],⟨areaIndex (0,5,9),true,(368079/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 359, 37],⟨areaIndex (0,8,9),true,(22979/62500)⟩⟩, .regular ⟨.polynomial 34,[21, 353, 10],⟨areaIndex (1,2,3),true,(54947/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(54947/125000)⟩, ⟨areaIndex (0,8,9),true,(22979/62500)⟩, ⟨areaIndex (0,5,9),true,(368079/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(508383/1000000)⟩, ⟨areaIndex (3,7,9),false,(72443/200000)⟩, ⟨areaIndex (0,3,7),true,(165961/500000)⟩,
   ⟨areaIndex (0,2,4),true,(91017/200000)⟩, ⟨areaIndex (0,1,3),true,(102887/250000)⟩, ⟨areaIndex (0,1,8),true,(56387/250000)⟩,
   ⟨areaIndex (0,7,8),true,(72961/500000)⟩, ⟨areaIndex (0,5,7),true,(182079/1000000)⟩, ⟨areaIndex (2,3,7),true,(103313/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[19, 13, 334],⟨areaIndex (2,3,4),true,(19867/50000)⟩⟩, .regular ⟨.polynomial 78,[267, 12, 343],⟨areaIndex (3,5,7),false,(303687/500000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 332, 36],⟨areaIndex (3,5,7),true,(179019/500000)⟩⟩, .support 71 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [27, 45] ⟨areaIndex (0,3,4),true,(77987/500000)⟩,
   .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [6, 7] ⟨areaIndex (0,5,8),true,(185161/1000000)⟩, .regular ⟨.polynomial 42,[5],⟨areaIndex (1,2,5),true,(54947/125000)⟩⟩,
   .regular ⟨.polynomial 43,[36],⟨areaIndex (3,4,5),false,(146211/500000)⟩⟩, .regular ⟨.polynomial 44,[6],⟨areaIndex (2,4,5),false,(30133/50000)⟩⟩,
   .regular ⟨.polynomial 44,[33],⟨areaIndex (2,3,4),false,(617421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[331, 20, 14, 25, 331],⟨areaIndex (0,2,7),false,(176049/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[332, 21, 15, 26, 374, 35, 346],⟨areaIndex (4,5,7),true,(200919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[332, 354, 23, 27, 12, 44, 337],⟨areaIndex (7,8,9),true,(129539/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(129539/1000000)⟩, ⟨areaIndex (4,5,7),true,(200919/1000000)⟩, ⟨areaIndex (0,2,7),false,(176049/500000)⟩,
   ⟨areaIndex (2,3,4),false,(617421/1000000)⟩, ⟨areaIndex (2,4,5),false,(30133/50000)⟩, ⟨areaIndex (3,4,5),false,(146211/500000)⟩,
   ⟨areaIndex (1,2,5),true,(54947/125000)⟩, ⟨areaIndex (0,5,8),true,(185161/1000000)⟩, ⟨areaIndex (0,3,4),true,(77987/500000)⟩,
   ⟨areaIndex (3,5,7),true,(179019/500000)⟩, ⟨areaIndex (3,5,7),false,(303687/500000)⟩, ⟨areaIndex (2,3,4),true,(19867/50000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 47, 21, 28, 43, 357, 30],⟨areaIndex (3,7,9),true,(224069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[55, 343, 22, 379, 335, 3],⟨areaIndex (0,2,8),false,(977/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[56, 344, 23, 380, 46, 25],⟨areaIndex (2,3,8),true,(179119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[57, 345, 24, 381, 46, 2],⟨areaIndex (3,8,9),true,(93327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[58, 346, 25, 382, 18, 328, 341],⟨areaIndex (5,8,9),false,(204483/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[337, 4, 378, 22, 337],⟨areaIndex (0,3,7),false,(117517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[338, 2, 19, 384, 338],⟨areaIndex (0,8,9),false,(507483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[285, 16, 361, 30, 19, 13],⟨areaIndex (1,2,7),true,(145213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 362, 363, 11, 13],⟨areaIndex (3,4,7),false,(471991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[41, 347, 5, 355, 51, 46, 361],⟨areaIndex (2,5,8),true,(9173/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[42, 348, 6, 356, 33, 365, 360],⟨areaIndex (2,7,8),true,(13587/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[43, 349, 7, 357, 20, 12, 348],⟨areaIndex (5,7,8),true,(39883/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(39883/250000)⟩, ⟨areaIndex (2,7,8),true,(13587/125000)⟩, ⟨areaIndex (2,5,8),true,(9173/25000)⟩,
   ⟨areaIndex (3,4,7),false,(471991/1000000)⟩, ⟨areaIndex (1,2,7),true,(145213/1000000)⟩, ⟨areaIndex (0,8,9),false,(507483/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(117517/250000)⟩, ⟨areaIndex (5,8,9),false,(204483/500000)⟩, ⟨areaIndex (3,8,9),true,(93327/500000)⟩,
   ⟨areaIndex (2,3,8),true,(179119/1000000)⟩, ⟨areaIndex (0,2,8),false,(977/1600)⟩, ⟨areaIndex (3,7,9),true,(224069/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[22, 0, 354, 39, 369, 364, 362],⟨areaIndex (2,8,9),true,(121479/1000000)⟩⟩, .support 45 ⟨areaIndex (0,5,9), areaIndex (0,3,9), areaIndex (0,3,5), (20164/15625)⟩ [27, 345] ⟨areaIndex (0,3,5),true,(143569/1000000)⟩,
   .regular ⟨.polynomial 46,[3, 356],⟨areaIndex (0,2,3),true,(354273/500000)⟩⟩, .regular ⟨.polynomial 47,[357, 15],⟨areaIndex (0,3,9),true,(729389/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[5, 358],⟨areaIndex (2,3,5),true,(354273/500000)⟩⟩, .regular ⟨.polynomial 73,[11, 395, 359],⟨areaIndex (0,7,8),false,(71017/250000)⟩⟩,
   .regular ⟨.polynomial 81,[39, 391, 18],⟨areaIndex (0,8,9),true,(368461/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 385, 42],⟨areaIndex (1,2,3),true,(444839/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 45, 366],⟨areaIndex (2,3,4),true,(398373/1000000)⟩⟩, .regular ⟨.polynomial 55,[376, 375, 22],⟨areaIndex (2,4,5),true,(386919/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[408, 6, 41, 48, 356],⟨areaIndex (0,1,9),true,(12841/100000)⟩⟩, .regular ⟨.polynomial 79,[3, 377, 29, 46, 301],⟨areaIndex (1,2,7),true,(18219/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18219/125000)⟩, ⟨areaIndex (0,1,9),true,(12841/100000)⟩, ⟨areaIndex (2,4,5),true,(386919/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(398373/1000000)⟩, ⟨areaIndex (1,2,3),true,(444839/1000000)⟩, ⟨areaIndex (0,8,9),true,(368461/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(71017/250000)⟩, ⟨areaIndex (2,3,5),true,(354273/500000)⟩, ⟨areaIndex (0,3,9),true,(729389/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(354273/500000)⟩, ⟨areaIndex (0,3,5),true,(143569/1000000)⟩, ⟨areaIndex (2,8,9),true,(121479/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 74,[3, 376, 381, 2, 302],⟨areaIndex (2,4,9),true,(32443/200000)⟩⟩, .regular ⟨.polynomial 8,[10, 367, 403, 48, 19],⟨areaIndex (2,3,8),true,(181061/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[404, 25, 10, 368, 20],⟨areaIndex (3,8,9),true,(37727/200000)⟩⟩, .regular ⟨.polynomial 60,[410, 379, 41, 33, 354],⟨areaIndex (0,2,5),true,(193173/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[45, 378, 401, 51, 44],⟨areaIndex (0,2,7),true,(69137/500000)⟩⟩, .regular ⟨.polynomial 76,[407, 17, 36, 371, 11],⟨areaIndex (3,5,8),true,(112847/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 387, 14, 399, 358],⟨areaIndex (0,2,9),true,(56663/500000)⟩⟩, .regular ⟨.polynomial 77,[369, 16, 18, 39, 6, 409, 363],⟨areaIndex (2,4,8),true,(126951/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 54, 380, 3, 10, 49, 310],⟨areaIndex (0,4,7),true,(117873/500000)⟩⟩, .regular ⟨.polynomial 16,[375, 2, 22, 17, 7, 406, 26],⟨areaIndex (2,3,7),true,(210173/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[371, 53, 407, 401, 48, 400, 362],⟨areaIndex (0,5,7),true,(45789/250000)⟩⟩, .regular ⟨.polynomial 64,[52, 3, 377, 53, 413, 390, 38],⟨areaIndex (0,7,8),true,(37701/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(37701/250000)⟩, ⟨areaIndex (0,5,7),true,(45789/250000)⟩, ⟨areaIndex (2,3,7),true,(210173/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(117873/500000)⟩, ⟨areaIndex (2,4,8),true,(126951/1000000)⟩, ⟨areaIndex (0,2,9),true,(56663/500000)⟩,
   ⟨areaIndex (3,5,8),true,(112847/1000000)⟩, ⟨areaIndex (0,2,7),true,(69137/500000)⟩, ⟨areaIndex (0,2,5),true,(193173/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(37727/200000)⟩, ⟨areaIndex (2,3,8),true,(181061/1000000)⟩, ⟨areaIndex (2,4,9),true,(32443/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 65,[55, 26, 401, 8, 414, 42, 314],⟨areaIndex (0,1,8),true,(28921/125000)⟩⟩, .regular ⟨.polynomial 82,[385, 18, 413, 10, 23, 375, 32],⟨areaIndex (0,3,4),true,(159333/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[1, 416, 403],⟨areaIndex (0,1,3),true,(52171/125000)⟩⟩, .regular ⟨.polynomial 28,[10, 6, 394],⟨areaIndex (0,2,4),true,(23351/50000)⟩⟩,
   .regular ⟨.polynomial 30,[418, 4, 382],⟨areaIndex (0,3,7),true,(84201/250000)⟩⟩, .regular ⟨.polynomial 30,[35, 5, 383],⟨areaIndex (0,3,8),false,(28283/125000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 374, 415],⟨areaIndex (3,7,9),false,(357333/1000000)⟩⟩, .regular ⟨.polynomial 70,[421, 375, 16],⟨areaIndex (0,8,9),false,(252751/500000)⟩⟩,
   .regular ⟨.polynomial 32,[9, 417, 381],⟨areaIndex (0,5,9),true,(92289/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 418, 45],⟨areaIndex (0,8,9),true,(373343/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 412, 12],⟨areaIndex (1,2,3),true,(17957/40000)⟩⟩, .regular ⟨.polynomial 37,[21, 15, 393],⟨areaIndex (2,3,4),true,(100253/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(100253/250000)⟩, ⟨areaIndex (1,2,3),true,(17957/40000)⟩, ⟨areaIndex (0,8,9),true,(373343/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(92289/250000)⟩, ⟨areaIndex (0,8,9),false,(252751/500000)⟩, ⟨areaIndex (3,7,9),false,(357333/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(28283/125000)⟩, ⟨areaIndex (0,3,7),true,(84201/250000)⟩, ⟨areaIndex (0,2,4),true,(23351/50000)⟩,
   ⟨areaIndex (0,1,3),true,(52171/125000)⟩, ⟨areaIndex (0,3,4),true,(159333/1000000)⟩, ⟨areaIndex (0,1,8),true,(28921/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 78,[326, 14, 402],⟨areaIndex (3,5,7),false,(603827/1000000)⟩⟩, .regular ⟨.polynomial 41,[19, 391, 37],⟨areaIndex (3,5,7),true,(365379/1000000)⟩⟩,
   .support 83 ⟨areaIndex (0,5,8), areaIndex (0,3,8), areaIndex (0,3,5), (1023/1000)⟩ [57, 8] ⟨areaIndex (0,3,5),true,(144207/1000000)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [6, 7] ⟨areaIndex (0,5,8),true,(93371/500000)⟩,
   .support 84 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [9, 43] ⟨areaIndex (3,4,9),false,(663423/1000000)⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(17957/40000)⟩⟩,
   .regular ⟨.polynomial 43,[37],⟨areaIndex (3,4,5),false,(145727/500000)⟩⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(149747/250000)⟩⟩,
   .regular ⟨.polynomial 44,[34],⟨areaIndex (2,3,4),false,(613081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[391, 23, 16, 28, 391],⟨areaIndex (0,2,7),false,(343669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[392, 24, 17, 29, 434, 36, 406],⟨areaIndex (4,5,7),true,(204147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[392, 414, 26, 30, 13, 46, 397],⟨areaIndex (7,8,9),true,(65207/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(65207/500000)⟩, ⟨areaIndex (4,5,7),true,(204147/1000000)⟩, ⟨areaIndex (0,2,7),false,(343669/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(613081/1000000)⟩, ⟨areaIndex (2,4,5),false,(149747/250000)⟩, ⟨areaIndex (3,4,5),false,(145727/500000)⟩,
   ⟨areaIndex (1,2,5),true,(17957/40000)⟩, ⟨areaIndex (3,4,9),false,(663423/1000000)⟩, ⟨areaIndex (0,5,8),true,(93371/500000)⟩,
   ⟨areaIndex (0,3,5),true,(144207/1000000)⟩, ⟨areaIndex (3,5,7),true,(365379/1000000)⟩, ⟨areaIndex (3,5,7),false,(603827/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[58, 49, 24, 31, 44, 417, 33],⟨areaIndex (3,7,9),true,(113969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[55, 403, 25, 439, 395, 3],⟨areaIndex (0,2,8),false,(303111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[56, 404, 26, 440, 47, 28],⟨areaIndex (2,3,8),true,(90881/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[57, 405, 27, 441, 47, 2],⟨areaIndex (3,8,9),true,(189401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[58, 406, 28, 442, 19, 388, 401],⟨areaIndex (5,8,9),false,(404727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[397, 4, 438, 24, 397],⟨areaIndex (0,3,7),false,(466199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[398, 2, 20, 444, 398],⟨areaIndex (0,8,9),false,(15773/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[345, 17, 421, 33, 20, 13],⟨areaIndex (1,2,7),true,(150057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 9, 422, 423, 11, 13],⟨areaIndex (3,4,7),false,(467957/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[16, 407, 5, 415, 52, 47, 421],⟨areaIndex (2,5,8),true,(46253/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[17, 408, 6, 416, 36, 425, 420],⟨areaIndex (2,7,8),true,(4377/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[18, 409, 7, 417, 21, 12, 408],⟨areaIndex (5,7,8),true,(81457/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(81457/500000)⟩, ⟨areaIndex (2,7,8),true,(4377/40000)⟩, ⟨areaIndex (2,5,8),true,(46253/125000)⟩,
   ⟨areaIndex (3,4,7),false,(467957/1000000)⟩, ⟨areaIndex (1,2,7),true,(150057/1000000)⟩, ⟨areaIndex (0,8,9),false,(15773/31250)⟩,
   ⟨areaIndex (0,3,7),false,(466199/1000000)⟩, ⟨areaIndex (5,8,9),false,(404727/1000000)⟩, ⟨areaIndex (3,8,9),true,(189401/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(90881/500000)⟩, ⟨areaIndex (0,2,8),false,(303111/500000)⟩, ⟨areaIndex (3,7,9),true,(113969/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[23, 0, 414, 42, 429, 424, 422],⟨areaIndex (2,8,9),true,(121647/1000000)⟩⟩, .regular ⟨.polynomial 46,[2, 415],⟨areaIndex (0,2,3),true,(28371/40000)⟩⟩,
   .regular ⟨.polynomial 47,[416, 14],⟨areaIndex (0,3,9),true,(91283/125000)⟩⟩, .regular ⟨.polynomial 48,[4, 417],⟨areaIndex (2,3,5),true,(28371/40000)⟩⟩,
   .regular ⟨.polynomial 73,[10, 454, 418],⟨areaIndex (0,7,8),false,(280199/1000000)⟩⟩, .regular ⟨.polynomial 81,[41, 450, 17],⟨areaIndex (0,8,9),true,(187109/500000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 444, 44],⟨areaIndex (1,2,3),true,(45323/100000)⟩⟩, .regular ⟨.polynomial 54,[16, 47, 425],⟨areaIndex (2,3,4),true,(401713/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[435, 434, 21],⟨areaIndex (2,4,5),true,(390147/1000000)⟩⟩, .regular ⟨.polynomial 57,[51, 423, 9],⟨areaIndex (3,5,7),true,(368761/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[468, 7, 43, 51, 416],⟨areaIndex (0,1,9),true,(129359/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 437, 29, 49, 361],⟨areaIndex (1,2,7),true,(75249/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(75249/500000)⟩, ⟨areaIndex (0,1,9),true,(129359/1000000)⟩, ⟨areaIndex (3,5,7),true,(368761/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(390147/1000000)⟩, ⟨areaIndex (2,3,4),true,(401713/1000000)⟩, ⟨areaIndex (1,2,3),true,(45323/100000)⟩,
   ⟨areaIndex (0,8,9),true,(187109/500000)⟩, ⟨areaIndex (0,7,8),false,(280199/1000000)⟩, ⟨areaIndex (2,3,5),true,(28371/40000)⟩,
   ⟨areaIndex (0,3,9),true,(91283/125000)⟩, ⟨areaIndex (0,2,3),true,(28371/40000)⟩, ⟨areaIndex (2,8,9),true,(121647/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 74,[4, 436, 441, 3, 362],⟨areaIndex (2,4,9),true,(163573/1000000)⟩⟩, .regular ⟨.polynomial 8,[11, 427, 463, 51, 19],⟨areaIndex (2,3,8),true,(22927/125000)⟩⟩,
   .regular ⟨.polynomial 10,[464, 25, 11, 428, 20],⟨areaIndex (3,8,9),true,(191147/1000000)⟩⟩, .regular ⟨.polynomial 60,[470, 439, 42, 33, 414],⟨areaIndex (0,2,5),true,(197211/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[47, 438, 461, 54, 45],⟨areaIndex (0,2,7),true,(142357/1000000)⟩⟩, .regular ⟨.polynomial 11,[48, 426, 462, 7, 46],⟨areaIndex (0,5,7),true,(183631/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[468, 18, 38, 432, 13],⟨areaIndex (3,5,8),true,(116053/1000000)⟩⟩, .regular ⟨.polynomial 62,[8, 448, 16, 460, 419],⟨areaIndex (0,2,9),true,(113567/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[430, 18, 19, 54, 7, 470, 424],⟨areaIndex (2,4,8),true,(511/4000)⟩⟩, .regular ⟨.polynomial 13,[13, 3, 441, 4, 12, 52, 371],⟨areaIndex (0,4,7),true,(60201/250000)⟩⟩,
   .regular ⟨.polynomial 16,[436, 2, 23, 19, 8, 467, 27],⟨areaIndex (2,3,7),true,(213039/1000000)⟩⟩, .regular ⟨.polynomial 17,[432, 56, 468, 462, 50, 461, 423],⟨areaIndex (0,5,7),true,(184067/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(184067/1000000)⟩, ⟨areaIndex (2,3,7),true,(213039/1000000)⟩, ⟨areaIndex (0,4,7),true,(60201/250000)⟩,
   ⟨areaIndex (2,4,8),true,(511/4000)⟩, ⟨areaIndex (0,2,9),true,(113567/1000000)⟩, ⟨areaIndex (3,5,8),true,(116053/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(183631/1000000)⟩, ⟨areaIndex (0,2,7),true,(142357/1000000)⟩, ⟨areaIndex (0,2,5),true,(197211/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(191147/1000000)⟩, ⟨areaIndex (2,3,8),true,(22927/125000)⟩, ⟨areaIndex (2,4,9),true,(163573/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 64,[55, 3, 438, 56, 474, 451, 39],⟨areaIndex (0,7,8),true,(38783/250000)⟩⟩, .regular ⟨.polynomial 65,[58, 27, 462, 9, 475, 43, 375],⟨areaIndex (0,1,8),true,(236523/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[446, 20, 474, 11, 47, 436, 33],⟨areaIndex (0,3,4),true,(20381/125000)⟩⟩, .regular ⟨.polynomial 27,[1, 477, 464],⟨areaIndex (0,1,3),true,(422523/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 6, 455],⟨areaIndex (0,2,4),true,(476161/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 4, 30],⟨areaIndex (0,2,8),true,(203457/500000)⟩⟩,
   .regular ⟨.polynomial 30,[480, 5, 444],⟨areaIndex (0,3,7),true,(85283/250000)⟩⟩, .regular ⟨.polynomial 30,[37, 6, 445],⟨areaIndex (0,3,8),false,(218067/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 436, 477],⟨areaIndex (3,7,9),false,(70601/200000)⟩⟩, .regular ⟨.polynomial 70,[483, 437, 18],⟨areaIndex (0,8,9),false,(50299/100000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 479, 443],⟨areaIndex (0,5,9),true,(370067/1000000)⟩⟩, .regular ⟨.polynomial 33,[10, 480, 47],⟨areaIndex (0,8,9),true,(189273/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(189273/500000)⟩, ⟨areaIndex (0,5,9),true,(370067/1000000)⟩, ⟨areaIndex (0,8,9),false,(50299/100000)⟩,
   ⟨areaIndex (3,7,9),false,(70601/200000)⟩, ⟨areaIndex (0,3,8),false,(218067/1000000)⟩, ⟨areaIndex (0,3,7),true,(85283/250000)⟩,
   ⟨areaIndex (0,2,8),true,(203457/500000)⟩, ⟨areaIndex (0,2,4),true,(476161/1000000)⟩, ⟨areaIndex (0,1,3),true,(422523/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(20381/125000)⟩, ⟨areaIndex (0,1,8),true,(236523/1000000)⟩, ⟨areaIndex (0,7,8),true,(38783/250000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[24, 474, 13],⟨areaIndex (1,2,3),true,(456537/1000000)⟩⟩, .regular ⟨.polynomial 37,[23, 16, 455],⟨areaIndex (2,3,4),true,(202083/500000)⟩⟩,
   .regular ⟨.polynomial 78,[388, 15, 464],⟨areaIndex (3,5,7),false,(600961/1000000)⟩⟩, .regular ⟨.polynomial 41,[20, 453, 39],⟨areaIndex (3,5,7),true,(371967/1000000)⟩⟩,
   .support 83 ⟨areaIndex (0,5,8), areaIndex (0,3,8), areaIndex (0,3,5), (1023/1000)⟩ [60, 8] ⟨areaIndex (0,3,5),true,(29387/200000)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [6, 7] ⟨areaIndex (0,5,8),true,(188111/1000000)⟩,
   .support 84 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [9, 45] ⟨areaIndex (3,4,9),false,(10166/15625)⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(456537/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[40],⟨areaIndex (3,4,5),false,(11629/40000)⟩⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(297917/500000)⟩⟩,
   .regular ⟨.polynomial 44,[37],⟨areaIndex (2,3,4),false,(609853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[453, 24, 16, 30, 453],⟨areaIndex (0,2,7),false,(13459/40000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,7),false,(13459/40000)⟩, ⟨areaIndex (2,3,4),false,(609853/1000000)⟩, ⟨areaIndex (2,4,5),false,(297917/500000)⟩,
   ⟨areaIndex (3,4,5),false,(11629/40000)⟩, ⟨areaIndex (1,2,5),true,(456537/1000000)⟩, ⟨areaIndex (3,4,9),false,(10166/15625)⟩,
   ⟨areaIndex (0,5,8),true,(188111/1000000)⟩, ⟨areaIndex (0,3,5),true,(29387/200000)⟩, ⟨areaIndex (3,5,7),true,(371967/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(600961/1000000)⟩, ⟨areaIndex (2,3,4),true,(202083/500000)⟩, ⟨areaIndex (1,2,3),true,(456537/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[454, 25, 17, 31, 496, 39, 468],⟨areaIndex (4,5,7),true,(51703/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[455, 35, 499, 19, 497, 40, 469],⟨areaIndex (4,5,8),true,(124027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[455, 477, 28, 33, 14, 49, 460],⟨areaIndex (7,8,9),true,(131177/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[61, 52, 26, 34, 48, 480, 36],⟨areaIndex (3,7,9),true,(9243/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[58, 466, 27, 502, 458, 4],⟨areaIndex (0,2,8),false,(301213/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[59, 467, 28, 503, 51, 30],⟨areaIndex (2,3,8),true,(45997/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[60, 468, 29, 504, 51, 2],⟨areaIndex (3,8,9),true,(191773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[61, 469, 30, 505, 20, 451, 464],⟨areaIndex (5,8,9),false,(40109/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[460, 4, 501, 25, 460],⟨areaIndex (0,3,7),false,(231531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[461, 2, 21, 507, 461],⟨areaIndex (0,8,9),false,(125591/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[408, 18, 484, 35, 21, 14],⟨areaIndex (1,2,7),true,(38511/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 10, 485, 486, 12, 14],⟨areaIndex (3,4,7),false,(92971/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(92971/200000)⟩, ⟨areaIndex (1,2,7),true,(38511/250000)⟩, ⟨areaIndex (0,8,9),false,(125591/250000)⟩,
   ⟨areaIndex (0,3,7),false,(231531/500000)⟩, ⟨areaIndex (5,8,9),false,(40109/100000)⟩, ⟨areaIndex (3,8,9),true,(191773/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(45997/250000)⟩, ⟨areaIndex (0,2,8),false,(301213/500000)⟩, ⟨areaIndex (3,7,9),true,(9243/40000)⟩,
   ⟨areaIndex (7,8,9),true,(131177/1000000)⟩, ⟨areaIndex (4,5,8),true,(124027/1000000)⟩, ⟨areaIndex (4,5,7),true,(51703/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[17, 470, 5, 478, 56, 51, 484],⟨areaIndex (2,5,8),true,(23329/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[18, 471, 6, 479, 38, 488, 483],⟨areaIndex (2,7,8),true,(55079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[19, 472, 7, 480, 22, 13, 471],⟨areaIndex (5,7,8),true,(166421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[24, 0, 477, 44, 492, 487, 485],⟨areaIndex (2,8,9),true,(121783/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 478],⟨areaIndex (0,2,3),true,(88751/125000)⟩⟩, .regular ⟨.polynomial 47,[479, 14],⟨areaIndex (0,3,9),true,(731027/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[4, 480],⟨areaIndex (2,3,5),true,(88751/125000)⟩⟩, .regular ⟨.polynomial 73,[10, 517, 481],⟨areaIndex (0,7,8),false,(138531/500000)⟩⟩,
   .regular ⟨.polynomial 81,[43, 513, 17],⟨areaIndex (0,8,9),true,(379309/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 507, 46],⟨areaIndex (1,2,3),true,(460083/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[16, 49, 488],⟨areaIndex (2,3,4),true,(202369/500000)⟩⟩, .regular ⟨.polynomial 55,[498, 497, 22],⟨areaIndex (2,4,5),true,(98203/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(98203/250000)⟩, ⟨areaIndex (2,3,4),true,(202369/500000)⟩, ⟨areaIndex (1,2,3),true,(460083/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(379309/1000000)⟩, ⟨areaIndex (0,7,8),false,(138531/500000)⟩, ⟨areaIndex (2,3,5),true,(88751/125000)⟩,
   ⟨areaIndex (0,3,9),true,(731027/1000000)⟩, ⟨areaIndex (0,2,3),true,(88751/125000)⟩, ⟨areaIndex (2,8,9),true,(121783/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(166421/1000000)⟩, ⟨areaIndex (2,7,8),true,(55079/500000)⟩, ⟨areaIndex (2,5,8),true,(23329/62500)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 57,[53, 486, 9],⟨areaIndex (3,5,7),true,(187737/500000)⟩⟩, .regular ⟨.polynomial 3,[531, 7, 45, 53, 479],⟨areaIndex (0,1,9),true,(130209/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[4, 500, 30, 51, 424],⟨areaIndex (1,2,7),true,(154407/1000000)⟩⟩, .regular ⟨.polynomial 74,[4, 499, 504, 3, 425],⟨areaIndex (2,4,9),true,(164777/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 490, 526, 53, 19],⟨areaIndex (2,3,8),true,(92691/500000)⟩⟩, .regular ⟨.polynomial 10,[527, 25, 11, 491, 20],⟨areaIndex (3,8,9),true,(7729/40000)⟩⟩,
   .regular ⟨.polynomial 60,[533, 502, 43, 34, 477],⟨areaIndex (0,2,5),true,(20053/100000)⟩⟩, .regular ⟨.polynomial 61,[35, 6, 518, 505, 429],⟨areaIndex (1,5,7),true,(50241/200000)⟩⟩,
   .regular ⟨.polynomial 80,[49, 502, 525, 57, 47],⟨areaIndex (0,2,7),true,(145997/1000000)⟩⟩, .regular ⟨.polynomial 11,[50, 490, 526, 8, 48],⟨areaIndex (0,5,7),true,(188791/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[532, 19, 40, 496, 14],⟨areaIndex (3,5,8),true,(119003/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 512, 17, 524, 483],⟨areaIndex (0,2,9),true,(5689/50000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(5689/50000)⟩, ⟨areaIndex (3,5,8),true,(119003/1000000)⟩, ⟨areaIndex (0,5,7),true,(188791/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(145997/1000000)⟩, ⟨areaIndex (1,5,7),true,(50241/200000)⟩, ⟨areaIndex (0,2,5),true,(20053/100000)⟩,
   ⟨areaIndex (3,8,9),true,(7729/40000)⟩, ⟨areaIndex (2,3,8),true,(92691/500000)⟩, ⟨areaIndex (2,4,9),true,(164777/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(154407/1000000)⟩, ⟨areaIndex (0,1,9),true,(130209/1000000)⟩, ⟨areaIndex (3,5,7),true,(187737/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 77,[494, 19, 20, 57, 8, 534, 488],⟨areaIndex (2,4,8),true,(128581/1000000)⟩⟩, .regular ⟨.polynomial 13,[14, 3, 505, 4, 13, 54, 435],⟨areaIndex (0,4,7),true,(61739/250000)⟩⟩,
   .regular ⟨.polynomial 16,[500, 2, 24, 20, 9, 531, 28],⟨areaIndex (2,3,7),true,(215681/1000000)⟩⟩, .regular ⟨.polynomial 64,[56, 2, 501, 58, 537, 514, 40],⟨areaIndex (0,7,8),true,(79359/500000)⟩⟩,
   .regular ⟨.polynomial 65,[60, 27, 525, 9, 538, 44, 438],⟨areaIndex (0,1,8),true,(30157/125000)⟩⟩, .regular ⟨.polynomial 20,[58, 25, 534, 12, 23, 27, 36],⟨areaIndex (3,7,9),true,(231253/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[49, 500, 55, 508, 24, 40, 486],⟨areaIndex (0,4,8),true,(5281/31250)⟩⟩, .regular ⟨.polynomial 85,[21, 41, 530, 6, 47, 509, 441],⟨areaIndex (1,4,8),true,(97869/500000)⟩⟩,
   .regular ⟨.polynomial 68,[550, 2, 22, 537, 64, 514, 498],⟨areaIndex (1,7,9),true,(116307/1000000)⟩⟩, .regular ⟨.polynomial 82,[513, 24, 541, 15, 52, 503, 37],⟨areaIndex (0,3,4),true,(166821/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 544, 531],⟨areaIndex (0,1,3),true,(53407/125000)⟩⟩, .regular ⟨.polynomial 28,[14, 9, 522],⟨areaIndex (0,2,4),true,(485953/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(485953/1000000)⟩, ⟨areaIndex (0,1,3),true,(53407/125000)⟩, ⟨areaIndex (0,3,4),true,(166821/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(116307/1000000)⟩, ⟨areaIndex (1,4,8),true,(97869/500000)⟩, ⟨areaIndex (0,4,8),true,(5281/31250)⟩,
   ⟨areaIndex (3,7,9),true,(231253/1000000)⟩, ⟨areaIndex (0,1,8),true,(30157/125000)⟩, ⟨areaIndex (0,7,8),true,(79359/500000)⟩,
   ⟨areaIndex (2,3,7),true,(215681/1000000)⟩, ⟨areaIndex (0,4,7),true,(61739/250000)⟩, ⟨areaIndex (2,4,8),true,(128581/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[15, 8, 34],⟨areaIndex (0,2,8),true,(414873/1000000)⟩⟩, .regular ⟨.polynomial 30,[547, 9, 511],⟨areaIndex (0,3,7),true,(172359/500000)⟩⟩,
   .regular ⟨.polynomial 30,[41, 10, 512],⟨areaIndex (0,3,8),false,(13209/62500)⟩⟩, .regular ⟨.polynomial 31,[503, 544, 9],⟨areaIndex (0,3,7),false,(115721/250000)⟩⟩,
   .regular ⟨.polynomial 31,[2, 504, 545],⟨areaIndex (3,7,9),false,(349419/1000000)⟩⟩, .regular ⟨.polynomial 70,[551, 505, 23],⟨areaIndex (0,8,9),false,(31307/62500)⟩⟩,
   .regular ⟨.polynomial 32,[20, 547, 511],⟨areaIndex (0,5,9),true,(374791/1000000)⟩⟩, .regular ⟨.polynomial 33,[15, 548, 52],⟨areaIndex (0,8,9),true,(76579/200000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 542, 17],⟨areaIndex (1,2,3),true,(28943/62500)⟩⟩, .regular ⟨.polynomial 37,[28, 20, 523],⟨areaIndex (2,3,4),true,(406963/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[456, 19, 532],⟨areaIndex (3,5,7),false,(598319/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 521, 44],⟨areaIndex (3,5,7),true,(47303/125000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(47303/125000)⟩, ⟨areaIndex (3,5,7),false,(598319/1000000)⟩, ⟨areaIndex (2,3,4),true,(406963/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(28943/62500)⟩, ⟨areaIndex (0,8,9),true,(76579/200000)⟩, ⟨areaIndex (0,5,9),true,(374791/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(31307/62500)⟩, ⟨areaIndex (3,7,9),false,(349419/1000000)⟩, ⟨areaIndex (0,3,7),false,(115721/250000)⟩,
   ⟨areaIndex (0,3,8),false,(13209/62500)⟩, ⟨areaIndex (0,3,7),true,(172359/500000)⟩, ⟨areaIndex (0,2,8),true,(414873/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.support 83 ⟨areaIndex (0,5,8), areaIndex (0,3,8), areaIndex (0,3,5), (1023/1000)⟩ [66, 9] ⟨areaIndex (0,3,5),true,(2332/15625)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [6, 7] ⟨areaIndex (0,5,8),true,(95637/500000)⟩,
   .support 84 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [9, 50] ⟨areaIndex (3,4,9),false,(160109/250000)⟩, .regular ⟨.polynomial 42,[6],⟨areaIndex (1,2,5),true,(28943/62500)⟩⟩,
   .regular ⟨.polynomial 43,[45],⟨areaIndex (3,4,5),false,(36249/125000)⟩⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(593037/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[42],⟨areaIndex (2,3,4),false,(151797/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[521, 28, 17, 34, 521],⟨areaIndex (0,2,7),false,(330247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[522, 29, 18, 35, 564, 44, 536],⟨areaIndex (4,5,7),true,(2613/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[523, 40, 567, 20, 565, 45, 537],⟨areaIndex (4,5,8),true,(24861/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[523, 545, 32, 37, 14, 54, 528],⟨areaIndex (7,8,9),true,(65939/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[66, 57, 31, 38, 53, 548, 41],⟨areaIndex (3,7,9),true,(233957/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(233957/1000000)⟩, ⟨areaIndex (7,8,9),true,(65939/500000)⟩, ⟨areaIndex (4,5,8),true,(24861/200000)⟩,
   ⟨areaIndex (4,5,7),true,(2613/12500)⟩, ⟨areaIndex (0,2,7),false,(330247/1000000)⟩, ⟨areaIndex (2,3,4),false,(151797/250000)⟩,
   ⟨areaIndex (2,4,5),false,(593037/1000000)⟩, ⟨areaIndex (3,4,5),false,(36249/125000)⟩, ⟨areaIndex (1,2,5),true,(28943/62500)⟩,
   ⟨areaIndex (3,4,9),false,(160109/250000)⟩, ⟨areaIndex (0,5,8),true,(95637/500000)⟩, ⟨areaIndex (0,3,5),true,(2332/15625)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[20, 534, 32, 570, 526, 4],⟨areaIndex (0,2,8),false,(599111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[21, 535, 33, 571, 56, 34],⟨areaIndex (2,3,8),true,(2906/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[22, 536, 34, 572, 56, 2],⟨areaIndex (3,8,9),true,(193879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[23, 537, 35, 573, 20, 519, 532],⟨areaIndex (5,8,9),false,(198567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[528, 4, 569, 26, 528],⟨areaIndex (0,3,7),false,(23009/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[529, 2, 21, 575, 529],⟨areaIndex (0,8,9),false,(250129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[525, 535, 33, 46, 34, 8, 536],⟨areaIndex (4,7,8),true,(106577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[477, 19, 553, 40, 22, 15],⟨areaIndex (1,2,7),true,(157603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[14, 11, 554, 555, 13, 15],⟨areaIndex (3,4,7),false,(462227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[18, 539, 6, 547, 62, 57, 553],⟨areaIndex (2,5,8),true,(188021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[19, 540, 7, 548, 43, 557, 552],⟨areaIndex (2,7,8),true,(55407/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[20, 541, 8, 549, 23, 14, 540],⟨areaIndex (5,7,8),true,(21197/125000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(21197/125000)⟩, ⟨areaIndex (2,7,8),true,(55407/500000)⟩, ⟨areaIndex (2,5,8),true,(188021/500000)⟩,
   ⟨areaIndex (3,4,7),false,(462227/1000000)⟩, ⟨areaIndex (1,2,7),true,(157603/1000000)⟩, ⟨areaIndex (4,7,8),true,(106577/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(250129/500000)⟩, ⟨areaIndex (0,3,7),false,(23009/50000)⟩, ⟨areaIndex (5,8,9),false,(198567/500000)⟩,
   ⟨areaIndex (3,8,9),true,(193879/1000000)⟩, ⟨areaIndex (2,3,8),true,(2906/15625)⟩, ⟨areaIndex (0,2,8),false,(599111/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[25, 0, 546, 49, 561, 556, 554],⟨areaIndex (2,8,9),true,(12191/100000)⟩⟩, .regular ⟨.polynomial 46,[2, 547],⟨areaIndex (0,2,3),true,(88833/125000)⟩⟩,
   .regular ⟨.polynomial 47,[548, 15],⟨areaIndex (0,3,9),true,(45733/62500)⟩⟩, .regular ⟨.polynomial 48,[4, 549],⟨areaIndex (2,3,5),true,(88833/125000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 586, 550],⟨areaIndex (0,7,8),false,(13709/50000)⟩⟩, .regular ⟨.polynomial 81,[49, 582, 18],⟨areaIndex (0,8,9),true,(95899/250000)⟩⟩,
   .regular ⟨.polynomial 51,[10, 576, 51],⟨areaIndex (1,2,3),true,(116571/250000)⟩⟩, .regular ⟨.polynomial 54,[17, 54, 557],⟨areaIndex (2,3,4),true,(81513/200000)⟩⟩,
   .regular ⟨.polynomial 55,[567, 566, 23],⟨areaIndex (2,4,5),true,(2469/6250)⟩⟩, .regular ⟨.polynomial 57,[58, 555, 9],⟨areaIndex (3,5,7),true,(381579/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[600, 7, 47, 58, 548],⟨areaIndex (0,1,9),true,(130987/1000000)⟩⟩, .regular ⟨.polynomial 79,[4, 569, 31, 56, 493],⟨areaIndex (1,2,7),true,(157931/1000000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(157931/1000000)⟩, ⟨areaIndex (0,1,9),true,(130987/1000000)⟩, ⟨areaIndex (3,5,7),true,(381579/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(2469/6250)⟩, ⟨areaIndex (2,3,4),true,(81513/200000)⟩, ⟨areaIndex (1,2,3),true,(116571/250000)⟩,
   ⟨areaIndex (0,8,9),true,(95899/250000)⟩, ⟨areaIndex (0,7,8),false,(13709/50000)⟩, ⟨areaIndex (2,3,5),true,(88833/125000)⟩,
   ⟨areaIndex (0,3,9),true,(45733/62500)⟩, ⟨areaIndex (0,2,3),true,(88833/125000)⟩, ⟨areaIndex (2,8,9),true,(12191/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 74,[4, 568, 573, 3, 494],⟨areaIndex (2,4,9),true,(1327/8000)⟩⟩, .regular ⟨.polynomial 8,[11, 559, 595, 58, 20],⟨areaIndex (2,3,8),true,(187209/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[596, 26, 11, 560, 21],⟨areaIndex (3,8,9),true,(195159/1000000)⟩⟩, .regular ⟨.polynomial 60,[602, 571, 44, 35, 546],⟨areaIndex (0,2,5),true,(8211/40000)⟩⟩,
   .regular ⟨.polynomial 61,[36, 6, 587, 574, 498],⟨areaIndex (1,5,7),true,(128517/500000)⟩⟩, .regular ⟨.polynomial 80,[51, 571, 594, 62, 48],⟨areaIndex (0,2,7),true,(149153/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[52, 559, 595, 8, 49],⟨areaIndex (0,5,7),true,(48327/250000)⟩⟩, .regular ⟨.polynomial 86,[601, 24, 60, 565, 14],⟨areaIndex (3,4,8),true,(93471/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[602, 20, 42, 566, 15],⟨areaIndex (3,5,8),true,(122397/1000000)⟩⟩, .regular ⟨.polynomial 62,[10, 582, 18, 594, 553],⟨areaIndex (0,2,9),true,(14247/125000)⟩⟩,
   .regular ⟨.polynomial 77,[564, 20, 21, 60, 9, 604, 558],⟨areaIndex (2,4,8),true,(129399/1000000)⟩⟩, .regular ⟨.polynomial 13,[15, 4, 575, 5, 14, 57, 505],⟨areaIndex (0,4,7),true,(252297/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(252297/1000000)⟩, ⟨areaIndex (2,4,8),true,(129399/1000000)⟩, ⟨areaIndex (0,2,9),true,(14247/125000)⟩,
   ⟨areaIndex (3,5,8),true,(122397/1000000)⟩, ⟨areaIndex (3,4,8),true,(93471/1000000)⟩, ⟨areaIndex (0,5,7),true,(48327/250000)⟩,
   ⟨areaIndex (0,2,7),true,(149153/1000000)⟩, ⟨areaIndex (1,5,7),true,(128517/500000)⟩, ⟨areaIndex (0,2,5),true,(8211/40000)⟩,
   ⟨areaIndex (3,8,9),true,(195159/1000000)⟩, ⟨areaIndex (2,3,8),true,(187209/1000000)⟩, ⟨areaIndex (2,4,9),true,(1327/8000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 16,[570, 2, 25, 21, 10, 601, 30],⟨areaIndex (2,3,7),true,(218079/1000000)⟩⟩, .regular ⟨.polynomial 64,[59, 2, 571, 61, 607, 584, 42],⟨areaIndex (0,7,8),true,(81069/500000)⟩⟩,
   .regular ⟨.polynomial 65,[63, 28, 595, 10, 608, 46, 508],⟨areaIndex (0,1,8),true,(245671/1000000)⟩⟩, .regular ⟨.polynomial 20,[61, 26, 604, 13, 24, 28, 38],⟨areaIndex (3,7,9),true,(58637/250000)⟩⟩,
   .regular ⟨.polynomial 23,[51, 570, 57, 8, 25, 42, 556],⟨areaIndex (0,4,8),true,(170357/1000000)⟩⟩, .regular ⟨.polynomial 85,[22, 43, 600, 6, 49, 9, 511],⟨areaIndex (1,4,8),true,(49547/250000)⟩⟩,
   .regular ⟨.polynomial 68,[620, 2, 23, 607, 67, 584, 568],⟨areaIndex (1,7,9),true,(117793/1000000)⟩⟩, .regular ⟨.polynomial 82,[583, 25, 611, 16, 54, 573, 39],⟨areaIndex (0,3,4),true,(85241/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 614, 601],⟨areaIndex (0,1,3),true,(431671/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 67, 8],⟨areaIndex (0,2,3),true,(14239/20000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 10, 593],⟨areaIndex (0,2,4),true,(9889/20000)⟩⟩, .regular ⟨.polynomial 29,[17, 9, 36],⟨areaIndex (0,2,8),true,(84421/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(84421/200000)⟩, ⟨areaIndex (0,2,4),true,(9889/20000)⟩, ⟨areaIndex (0,2,3),true,(14239/20000)⟩,
   ⟨areaIndex (0,1,3),true,(431671/1000000)⟩, ⟨areaIndex (0,3,4),true,(85241/500000)⟩, ⟨areaIndex (1,7,9),true,(117793/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(49547/250000)⟩, ⟨areaIndex (0,4,8),true,(170357/1000000)⟩, ⟨areaIndex (3,7,9),true,(58637/250000)⟩,
   ⟨areaIndex (0,1,8),true,(245671/1000000)⟩, ⟨areaIndex (0,7,8),true,(81069/500000)⟩, ⟨areaIndex (2,3,7),true,(218079/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 30,[618, 10, 582],⟨areaIndex (0,3,7),true,(174069/500000)⟩⟩, .regular ⟨.polynomial 30,[44, 11, 583],⟨areaIndex (0,3,8),false,(102521/500000)⟩⟩,
   .regular ⟨.polynomial 31,[574, 615, 10],⟨areaIndex (0,3,7),false,(459589/1000000)⟩⟩, .regular ⟨.polynomial 31,[2, 575, 616],⟨areaIndex (3,7,9),false,(345999/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[622, 576, 25],⟨areaIndex (0,8,9),false,(249489/500000)⟩⟩, .regular ⟨.polynomial 32,[22, 618, 582],⟨areaIndex (0,5,9),true,(94827/250000)⟩⟩,
   .regular ⟨.polynomial 33,[16, 619, 55],⟨areaIndex (0,8,9),true,(48377/125000)⟩⟩, .regular ⟨.polynomial 34,[31, 613, 18],⟨areaIndex (1,2,3),true,(46901/100000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 21, 24],⟨areaIndex (2,3,4),true,(410079/1000000)⟩⟩, .regular ⟨.polynomial 78,[527, 20, 603],⟨areaIndex (3,5,7),false,(595921/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[26, 592, 51],⟨areaIndex (3,4,7),true,(36631/125000)⟩⟩, .regular ⟨.polynomial 41,[26, 593, 47],⟨areaIndex (3,5,7),true,(384973/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(384973/1000000)⟩, ⟨areaIndex (3,4,7),true,(36631/125000)⟩, ⟨areaIndex (3,5,7),false,(595921/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(410079/1000000)⟩, ⟨areaIndex (1,2,3),true,(46901/100000)⟩, ⟨areaIndex (0,8,9),true,(48377/125000)⟩,
   ⟨areaIndex (0,5,9),true,(94827/250000)⟩, ⟨areaIndex (0,8,9),false,(249489/500000)⟩, ⟨areaIndex (3,7,9),false,(345999/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(459589/1000000)⟩, ⟨areaIndex (0,3,8),false,(102521/500000)⟩, ⟨areaIndex (0,3,7),true,(174069/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 83 ⟨areaIndex (0,5,8), areaIndex (0,3,8), areaIndex (0,3,5), (1023/1000)⟩ [70, 10] ⟨areaIndex (0,3,5),true,(19117/125000)⟩, .support 72 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [7, 8] ⟨areaIndex (0,5,8),true,(24287/125000)⟩,
   .support 84 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [10, 53] ⟨areaIndex (3,4,9),false,(126239/200000)⟩, .regular ⟨.polynomial 42,[7],⟨areaIndex (1,2,5),true,(46901/100000)⟩⟩,
   .regular ⟨.polynomial 43,[48],⟨areaIndex (3,4,5),false,(36167/125000)⟩⟩, .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(589921/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[45],⟨areaIndex (2,3,4),false,(3781/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[593, 30, 18, 37, 593],⟨areaIndex (0,2,7),false,(324429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[594, 31, 19, 38, 636, 47, 608],⟨areaIndex (4,5,7),true,(105531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[595, 43, 639, 21, 637, 48, 609],⟨areaIndex (4,5,8),true,(62269/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[595, 617, 34, 40, 15, 57, 600],⟨areaIndex (7,8,9),true,(132527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 60, 33, 41, 56, 620, 44],⟨areaIndex (3,7,9),true,(118287/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(118287/500000)⟩, ⟨areaIndex (7,8,9),true,(132527/1000000)⟩, ⟨areaIndex (4,5,8),true,(62269/500000)⟩,
   ⟨areaIndex (4,5,7),true,(105531/500000)⟩, ⟨areaIndex (0,2,7),false,(324429/1000000)⟩, ⟨areaIndex (2,3,4),false,(3781/6250)⟩,
   ⟨areaIndex (2,4,5),false,(589921/1000000)⟩, ⟨areaIndex (3,4,5),false,(36167/125000)⟩, ⟨areaIndex (1,2,5),true,(46901/100000)⟩,
   ⟨areaIndex (3,4,9),false,(126239/200000)⟩, ⟨areaIndex (0,5,8),true,(24287/125000)⟩, ⟨areaIndex (0,3,5),true,(19117/125000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,0,2, true⟩,[21, 606, 34, 642, 598, 4],⟨areaIndex (0,2,8),false,(595843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,2,3, false⟩,[22, 607, 35, 643, 27, 36],⟨areaIndex (2,3,8),true,(37639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[23, 608, 36, 644, 30, 15],⟨areaIndex (3,4,8),true,(93797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[24, 609, 37, 645, 60, 3],⟨areaIndex (3,8,9),true,(9797/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,5,9, true⟩,[25, 610, 38, 646, 22, 592, 605],⟨areaIndex (5,8,9),false,(393181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,3, false⟩,[601, 5, 642, 28, 601],⟨areaIndex (0,3,7),false,(457563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,0,9, true⟩,[602, 2, 23, 648, 602],⟨areaIndex (0,8,9),false,(498197/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[598, 608, 36, 50, 37, 9, 609],⟨areaIndex (4,7,8),true,(106887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[550, 20, 626, 43, 24, 16],⟨areaIndex (1,2,7),true,(160859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 12, 627, 628, 14, 16],⟨areaIndex (3,4,7),false,(57479/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[19, 612, 6, 7, 66, 61, 626],⟨areaIndex (2,5,8),true,(378623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[20, 613, 7, 8, 46, 630, 625],⟨areaIndex (2,7,8),true,(111429/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(111429/1000000)⟩, ⟨areaIndex (2,5,8),true,(378623/1000000)⟩, ⟨areaIndex (3,4,7),false,(57479/125000)⟩,
   ⟨areaIndex (1,2,7),true,(160859/1000000)⟩, ⟨areaIndex (4,7,8),true,(106887/1000000)⟩, ⟨areaIndex (0,8,9),false,(498197/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(457563/1000000)⟩, ⟨areaIndex (5,8,9),false,(393181/1000000)⟩, ⟨areaIndex (3,8,9),true,(9797/50000)⟩,
   ⟨areaIndex (3,4,8),true,(93797/1000000)⟩, ⟨areaIndex (2,3,8),true,(37639/200000)⟩, ⟨areaIndex (0,2,8),false,(595843/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[21, 614, 8, 9, 24, 15, 613],⟨areaIndex (5,7,8),true,(43167/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[27, 0, 619, 52, 634, 629, 627],⟨areaIndex (2,8,9),true,(122027/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[620, 15],⟨areaIndex (0,3,9),true,(732377/1000000)⟩⟩, .regular ⟨.polynomial 48,[3, 621],⟨areaIndex (2,3,5),true,(711279/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[58, 39, 51],⟨areaIndex (0,2,3),true,(71537/100000)⟩⟩, .regular ⟨.polynomial 73,[11, 659, 623],⟨areaIndex (0,7,8),false,(271563/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[52, 655, 19],⟨areaIndex (0,8,9),true,(77533/200000)⟩⟩, .regular ⟨.polynomial 51,[10, 649, 54],⟨areaIndex (1,2,3),true,(235969/500000)⟩⟩,
   .regular ⟨.polynomial 90,[649, 50, 17],⟨areaIndex (1,3,4),true,(76997/200000)⟩⟩, .regular ⟨.polynomial 54,[19, 58, 18],⟨areaIndex (2,3,4),true,(411391/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[641, 640, 25],⟨areaIndex (2,4,5),true,(198531/500000)⟩⟩, .regular ⟨.polynomial 56,[20, 629, 15],⟨areaIndex (3,4,7),true,(73421/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(73421/250000)⟩, ⟨areaIndex (2,4,5),true,(198531/500000)⟩, ⟨areaIndex (2,3,4),true,(411391/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(76997/200000)⟩, ⟨areaIndex (1,2,3),true,(235969/500000)⟩, ⟨areaIndex (0,8,9),true,(77533/200000)⟩,
   ⟨areaIndex (0,7,8),false,(271563/1000000)⟩, ⟨areaIndex (0,2,3),true,(71537/100000)⟩, ⟨areaIndex (2,3,5),true,(711279/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(732377/1000000)⟩, ⟨areaIndex (2,8,9),true,(122027/1000000)⟩, ⟨areaIndex (5,7,8),true,(43167/250000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 57,[63, 630, 11],⟨areaIndex (3,5,7),true,(77613/200000)⟩⟩, .regular ⟨.polynomial 3,[675, 10, 52, 63, 623],⟨areaIndex (0,1,9),true,(65857/500000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 644, 34, 61, 568],⟨areaIndex (1,2,7),true,(161159/1000000)⟩⟩, .regular ⟨.polynomial 74,[5, 643, 648, 4, 569],⟨areaIndex (2,4,9),true,(8363/50000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 634, 670, 63, 22],⟨areaIndex (2,3,8),true,(47431/250000)⟩⟩, .regular ⟨.polynomial 10,[671, 29, 14, 635, 23],⟨areaIndex (3,8,9),true,(196939/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[677, 646, 48, 38, 621],⟨areaIndex (0,2,5),true,(104869/500000)⟩⟩, .regular ⟨.polynomial 61,[39, 6, 662, 649, 573],⟨areaIndex (1,5,7),true,(1643/6250)⟩⟩,
   .regular ⟨.polynomial 80,[55, 646, 669, 67, 52],⟨areaIndex (0,2,7),true,(152191/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 634, 670, 8, 53],⟨areaIndex (0,5,7),true,(197881/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[676, 26, 65, 640, 16],⟨areaIndex (3,4,8),true,(18989/200000)⟩⟩, .regular ⟨.polynomial 76,[677, 22, 45, 641, 17],⟨areaIndex (3,5,8),true,(125671/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(125671/1000000)⟩, ⟨areaIndex (3,4,8),true,(18989/200000)⟩, ⟨areaIndex (0,5,7),true,(197881/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(152191/1000000)⟩, ⟨areaIndex (1,5,7),true,(1643/6250)⟩, ⟨areaIndex (0,2,5),true,(104869/500000)⟩,
   ⟨areaIndex (3,8,9),true,(196939/1000000)⟩, ⟨areaIndex (2,3,8),true,(47431/250000)⟩, ⟨areaIndex (2,4,9),true,(8363/50000)⟩,
   ⟨areaIndex (1,2,7),true,(161159/1000000)⟩, ⟨areaIndex (0,1,9),true,(65857/500000)⟩, ⟨areaIndex (3,5,7),true,(77613/200000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 62,[10, 657, 21, 669, 628],⟨areaIndex (0,2,9),true,(57079/500000)⟩⟩, .regular ⟨.polynomial 77,[639, 20, 23, 65, 9, 679, 633],⟨areaIndex (2,4,8),true,(130711/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[644, 1, 26, 23, 9, 675, 31],⟨areaIndex (2,3,7),true,(220533/1000000)⟩⟩, .regular ⟨.polynomial 64,[62, 1, 645, 64, 681, 658, 44],⟨areaIndex (0,7,8),true,(20691/125000)⟩⟩,
   .regular ⟨.polynomial 65,[67, 29, 669, 9, 682, 48, 582],⟨areaIndex (0,1,8),true,(49959/200000)⟩⟩, .regular ⟨.polynomial 66,[20, 659, 17, 49, 671, 18, 583],⟨areaIndex (1,4,7),true,(232051/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[672, 31, 648, 50, 671, 660, 584],⟨areaIndex (1,7,8),true,(1507/15625)⟩⟩, .regular ⟨.polynomial 20,[66, 29, 680, 14, 28, 31, 42],⟨areaIndex (3,7,9),true,(14867/62500)⟩⟩,
   .regular ⟨.polynomial 85,[24, 46, 675, 6, 52, 9, 586],⟨areaIndex (1,4,8),true,(100667/500000)⟩⟩, .regular ⟨.polynomial 68,[695, 1, 25, 682, 72, 659, 643],⟨areaIndex (1,7,9),true,(119191/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[658, 27, 686, 16, 57, 648, 41],⟨areaIndex (0,3,4),true,(43613/250000)⟩⟩, .regular ⟨.polynomial 27,[6, 689, 676],⟨areaIndex (0,1,3),true,(87159/200000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(87159/200000)⟩, ⟨areaIndex (0,3,4),true,(43613/250000)⟩, ⟨areaIndex (1,7,9),true,(119191/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(100667/500000)⟩, ⟨areaIndex (3,7,9),true,(14867/62500)⟩, ⟨areaIndex (1,7,8),true,(1507/15625)⟩,
   ⟨areaIndex (1,4,7),true,(232051/1000000)⟩, ⟨areaIndex (0,1,8),true,(49959/200000)⟩, ⟨areaIndex (0,7,8),true,(20691/125000)⟩,
   ⟨areaIndex (2,3,7),true,(220533/1000000)⟩, ⟨areaIndex (2,4,8),true,(130711/1000000)⟩, ⟨areaIndex (0,2,9),true,(57079/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.polynomial 87,[15, 71, 9],⟨areaIndex (0,2,3),true,(360431/500000)⟩⟩, .regular ⟨.polynomial 29,[16, 9, 37],⟨areaIndex (0,2,8),true,(107287/250000)⟩⟩,
   .regular ⟨.polynomial 30,[692, 10, 656],⟨areaIndex (0,3,7),true,(43941/125000)⟩⟩, .regular ⟨.polynomial 31,[647, 688, 7],⟨areaIndex (0,3,7),false,(91253/200000)⟩⟩,
   .regular ⟨.polynomial 31,[1, 648, 689],⟨areaIndex (3,7,9),false,(342609/1000000)⟩⟩, .regular ⟨.polynomial 32,[19, 690, 654],⟨areaIndex (0,5,9),true,(383881/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[14, 691, 55],⟨areaIndex (0,8,9),true,(78211/200000)⟩⟩, .regular ⟨.polynomial 34,[28, 685, 16],⟨areaIndex (1,2,3),true,(118673/250000)⟩⟩,
   .regular ⟨.polynomial 92,[29, 13, 44],⟨areaIndex (1,2,8),true,(92259/250000)⟩⟩, .regular ⟨.polynomial 35,[686, 12, 22],⟨areaIndex (1,3,4),true,(389279/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[688, 12, 14],⟨areaIndex (1,3,9),true,(450063/1000000)⟩⟩, .regular ⟨.polynomial 37,[30, 21, 24],⟨areaIndex (2,3,4),true,(20769/50000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(20769/50000)⟩, ⟨areaIndex (1,3,9),true,(450063/1000000)⟩, ⟨areaIndex (1,3,4),true,(389279/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(92259/250000)⟩, ⟨areaIndex (1,2,3),true,(118673/250000)⟩, ⟨areaIndex (0,8,9),true,(78211/200000)⟩,
   ⟨areaIndex (0,5,9),true,(383881/1000000)⟩, ⟨areaIndex (3,7,9),false,(342609/1000000)⟩, ⟨areaIndex (0,3,7),false,(91253/200000)⟩,
   ⟨areaIndex (0,3,7),true,(43941/125000)⟩, ⟨areaIndex (0,2,8),true,(107287/250000)⟩, ⟨areaIndex (0,2,3),true,(360431/500000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 78,[602, 21, 678],⟨areaIndex (3,5,7),false,(593467/1000000)⟩⟩, .regular ⟨.polynomial 88,[26, 667, 53],⟨areaIndex (3,4,7),true,(18427/62500)⟩⟩,
   .regular ⟨.polynomial 40,[27, 32, 664],⟨areaIndex (3,4,9),true,(96221/250000)⟩⟩, .regular ⟨.polynomial 41,[27, 669, 50],⟨areaIndex (3,5,7),true,(391339/1000000)⟩⟩,
   .support 84 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [11, 54] ⟨areaIndex (3,4,9),false,(622353/1000000)⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (1,2,5),true,(118673/250000)⟩⟩,
   .regular ⟨.polynomial 43,[50],⟨areaIndex (3,4,5),false,(288721/1000000)⟩⟩, .regular ⟨.polynomial 44,[7],⟨areaIndex (2,4,5),false,(29231/50000)⟩⟩,
   .regular ⟨.polynomial 44,[45],⟨areaIndex (2,3,4),false,(301469/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[667, 30, 18, 36, 709, 46, 681],⟨areaIndex (4,5,7),true,(213009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[668, 41, 712, 20, 710, 47, 682],⟨areaIndex (4,5,8),true,(124749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[70, 59, 31, 38, 56, 692, 41],⟨areaIndex (3,7,9),true,(119559/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(119559/500000)⟩, ⟨areaIndex (4,5,8),true,(124749/1000000)⟩, ⟨areaIndex (4,5,7),true,(213009/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(301469/500000)⟩, ⟨areaIndex (2,4,5),false,(29231/50000)⟩, ⟨areaIndex (3,4,5),false,(288721/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(118673/250000)⟩, ⟨areaIndex (3,4,9),false,(622353/1000000)⟩, ⟨areaIndex (3,5,7),true,(391339/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(96221/250000)⟩, ⟨areaIndex (3,4,7),true,(18427/62500)⟩, ⟨areaIndex (3,5,7),false,(593467/1000000)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,3), 8,3,4, false⟩,[20, 678, 32, 714, 25, 10],⟨areaIndex (3,4,8),true,(95653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,3,9, true⟩,[21, 679, 33, 715, 58, 1],⟨areaIndex (3,8,9),true,(99009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,3, true⟩,[670, 0, 19, 716, 672, 695],⟨areaIndex (2,3,8),false,(6639/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,3,9, false⟩,[671, 1, 20, 717, 671],⟨areaIndex (3,8,9),false,(151541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[667, 677, 30, 44, 31, 5, 678],⟨areaIndex (4,7,8),true,(107259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[619, 13, 695, 38, 21, 11],⟨areaIndex (1,2,7),true,(41023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 8, 696, 697, 9, 11],⟨areaIndex (3,4,7),false,(5713/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[0, 2, 685, 6, 691, 18],⟨areaIndex (3,5,8),false,(314507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[15, 682, 6, 7, 41, 699, 694],⟨areaIndex (2,7,8),true,(112057/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(112057/1000000)⟩, ⟨areaIndex (3,5,8),false,(314507/1000000)⟩, ⟨areaIndex (3,4,7),false,(5713/12500)⟩,
   ⟨areaIndex (1,2,7),true,(41023/250000)⟩, ⟨areaIndex (4,7,8),true,(107259/1000000)⟩, ⟨areaIndex (3,8,9),false,(151541/500000)⟩,
   ⟨areaIndex (2,3,8),false,(6639/20000)⟩, ⟨areaIndex (3,8,9),true,(99009/500000)⟩, ⟨areaIndex (3,4,8),true,(95653/1000000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(87159/200000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(360431/500000)⟩, ⟨areaIndex (0,2,5),true,(104869/500000)⟩, ⟨areaIndex (0,2,8),true,(107287/250000)⟩,
   ⟨areaIndex (0,3,7),true,(43941/125000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(732377/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(383881/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(78211/200000)⟩,
   ⟨areaIndex (1,2,5),true,(118673/250000)⟩, ⟨areaIndex (1,2,7),true,(41023/250000)⟩, ⟨areaIndex (1,2,8),true,(92259/250000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(389279/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(450063/1000000)⟩, ⟨areaIndex (1,4,7),true,(232051/1000000)⟩, ⟨areaIndex (2,3,4),true,(20769/50000)⟩,
   ⟨areaIndex (2,3,4),false,(301469/500000)⟩, ⟨areaIndex (2,3,7),true,(220533/1000000)⟩, ⟨areaIndex (2,3,8),false,(6639/20000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(130711/1000000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(112057/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(96221/250000)⟩,
   ⟨areaIndex (3,5,7),false,(593467/1000000)⟩, ⟨areaIndex (3,5,8),false,(314507/1000000)⟩, ⟨areaIndex (3,7,9),true,(119559/500000)⟩,
   ⟨areaIndex (3,8,9),true,(99009/500000)⟩, ⟨areaIndex (3,8,9),false,(151541/500000)⟩, ⟨areaIndex (4,7,8),true,(107259/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hb54 := replay_sound hs hx hr hb53 steps53_checked
  have hb55 := replay_sound hs hx hr hb54 steps54_checked
  have hb56 := replay_sound hs hx hr hb55 steps55_checked
  have hsub : exported.all (state55.contains) = true := by decide +kernel
  intro e he
  exact hb56 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmmmpmmmpStage0
