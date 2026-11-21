module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmpmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(672461/1000000)), ((21139/200000),(201211/500000)), ((145693/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((145693/250000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(148103/200000)), ((212863/1000000),(539841/1000000)), ((125349/500000),(732849/1000000)), ((473851/1000000),(441847/500000)), ((370223/500000),(1)), ((119863/1000000),(411887/1000000))]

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
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(164316052691/250000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(236450551/250000000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(74599302393/125000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(144927010091/200000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(2186062027/20000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(50400697607/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (164316052691/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (236450551/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (74599302393/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (144927010091/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (2186062027/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (50400697607/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 1 2 4 5 8

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 2 1 3 4 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 0 5 7 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 3 2 5 7 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 0 3 4 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 8 0 2 3 4

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 7 1 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 0 4 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 3 7 0 1 2 4

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 0 2 4 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,1,4,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,2,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (3,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,1,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,5) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (3,5,7) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 2 5 0 1 4 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 2 4

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,3,5,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,3,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,0,2,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 3 5 2 4 7 8

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .affine (0,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,2,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def terms64 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause64 : Clause := [(terms64.index facts).getD []]

theorem clause64_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause64).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms64 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms64,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   clause64_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 51, 31],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 52, 16],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 39, 19],⟨areaIndex (1,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[67, 53, 65, 59, 15],⟨areaIndex (0,1,9),true,(25661/250000)⟩⟩,
   .regular ⟨.polynomial 4,[62, 51, 60, 56, 12],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 5,[69, 35, 63, 47, 11],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 33, 39, 38, 8],⟨areaIndex (2,4,9),true,(103173/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 44, 58, 53, 20],⟨areaIndex (2,4,8),true,(999/8000)⟩⟩,
   .regular ⟨.polynomial 8,[53, 27, 48, 36, 10],⟨areaIndex (1,5,8),true,(23691/125000)⟩⟩, .regular ⟨.polynomial 9,[41, 28, 37, 32, 11],⟨areaIndex (4,5,8),true,(47837/500000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 74, 38, 72, 2, 71, 11],⟨areaIndex (0,1,8),true,(111563/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 68, 32, 75, 48, 70, 23],⟨areaIndex (1,3,8),true,(103927/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(103927/1000000)⟩, ⟨areaIndex (0,1,8),true,(111563/1000000)⟩, ⟨areaIndex (4,5,8),true,(47837/500000)⟩,
   ⟨areaIndex (1,5,8),true,(23691/125000)⟩, ⟨areaIndex (2,4,8),true,(999/8000)⟩, ⟨areaIndex (2,4,9),true,(103173/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩, ⟨areaIndex (0,1,9),true,(25661/250000)⟩,
   ⟨areaIndex (1,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[28, 6, 38, 62, 4, 59, 10],⟨areaIndex (2,4,7),true,(2447/20000)⟩⟩, .regular ⟨.polynomial 13,[27, 76, 60, 53, 62, 52, 17],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 2, 40, 54, 42, 53, 21],⟨areaIndex (5,7,8),true,(13253/100000)⟩⟩, .regular ⟨.polynomial 15,[70, 51, 35, 75, 65, 54, 24],⟨areaIndex (1,4,7),true,(125947/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 53, 51, 5, 71, 59, 28],⟨areaIndex (1,3,8),true,(145819/1000000)⟩⟩, .regular ⟨.polynomial 17,[57, 43, 36, 61, 0, 46, 14],⟨areaIndex (2,3,7),true,(56481/500000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 42, 65, 10, 68, 44, 17],⟨areaIndex (4,7,9),true,(36697/250000)⟩⟩, .regular ⟨.polynomial 19,[83, 41, 77, 58, 81, 1, 25],⟨areaIndex (0,3,7),true,(16869/125000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 68, 70, 46, 14, 36, 32],⟨areaIndex (7,8,9),true,(94047/1000000)⟩⟩, .regular ⟨.polynomial 21,[56, 6, 44, 47, 55, 37, 22],⟨areaIndex (3,7,8),true,(4033/40000)⟩⟩,
   .regular ⟨.polynomial 22,[11, 73, 59],⟨areaIndex (0,1,4),true,(297563/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 71, 49],⟨areaIndex (0,2,8),true,(72203/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(72203/250000)⟩, ⟨areaIndex (0,1,4),true,(297563/1000000)⟩, ⟨areaIndex (3,7,8),true,(4033/40000)⟩,
   ⟨areaIndex (7,8,9),true,(94047/1000000)⟩, ⟨areaIndex (0,3,7),true,(16869/125000)⟩, ⟨areaIndex (4,7,9),true,(36697/250000)⟩,
   ⟨areaIndex (2,3,7),true,(56481/500000)⟩, ⟨areaIndex (1,3,8),true,(145819/1000000)⟩, ⟨areaIndex (1,4,7),true,(125947/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(13253/100000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (2,4,7),true,(2447/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[4, 71, 42],⟨areaIndex (0,3,9),true,(40119/125000)⟩⟩, .regular ⟨.polynomial 25,[11, 72, 39],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[70, 65, 8],⟨areaIndex (1,2,3),true,(149481/500000)⟩⟩, .regular ⟨.polynomial 27,[71, 11, 14],⟨areaIndex (1,2,4),true,(341297/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 64, 9],⟨areaIndex (1,4,9),true,(73147/200000)⟩⟩, .regular ⟨.polynomial 29,[30, 16, 58],⟨areaIndex (4,5,7),false,(666227/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 56, 15],⟨areaIndex (2,5,8),true,(31853/100000)⟩⟩, .regular ⟨.polynomial 31,[50, 9, 16],⟨areaIndex (3,5,7),true,(65271/200000)⟩⟩,
   .regular ⟨.polynomial 32,[22, 48, 17],⟨areaIndex (4,5,7),true,(80301/250000)⟩⟩, .support 33 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [7, 33] ⟨areaIndex (0,2,5),true,(116389/1000000)⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (1,2,5),true,(149481/500000)⟩⟩, .regular ⟨.polynomial 35,[58],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(149481/500000)⟩, ⟨areaIndex (0,2,5),true,(116389/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(80301/250000)⟩, ⟨areaIndex (3,5,7),true,(65271/200000)⟩, ⟨areaIndex (2,5,8),true,(31853/100000)⟩,
   ⟨areaIndex (4,5,7),false,(666227/1000000)⟩, ⟨areaIndex (1,4,9),true,(73147/200000)⟩, ⟨areaIndex (1,2,4),true,(341297/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(149481/500000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(40119/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[49, 73, 87, 25, 100, 48],⟨areaIndex (0,2,8),false,(321679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[50, 74, 88, 26, 33, 45],⟨areaIndex (0,8,9),false,(12821/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[51, 75, 89, 27, 96, 10],⟨areaIndex (2,4,8),true,(13287/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[52, 76, 90, 28, 5, 4, 40],⟨areaIndex (2,5,8),false,(601987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[53, 77, 91, 29, 15, 78, 60],⟨areaIndex (3,8,9),true,(73063/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[54, 78, 92, 30, 91, 12],⟨areaIndex (4,8,9),true,(68003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[5, 68, 90, 37, 97, 77, 63],⟨areaIndex (3,4,7),true,(61781/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 69, 91, 38, 18, 76, 2],⟨areaIndex (3,7,9),true,(134441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[7, 70, 92, 39, 94, 37, 2],⟨areaIndex (4,7,9),true,(96913/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[56, 66, 96, 98, 105, 84, 29],⟨areaIndex (1,7,8),true,(49067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[54, 1, 93, 98, 54],⟨areaIndex (0,4,7),false,(593311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[9, 26, 94, 95, 111, 90, 89],⟨areaIndex (1,2,7),true,(119983/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(119983/1000000)⟩, ⟨areaIndex (0,4,7),false,(593311/1000000)⟩, ⟨areaIndex (1,7,8),true,(49067/500000)⟩,
   ⟨areaIndex (4,7,9),true,(96913/500000)⟩, ⟨areaIndex (3,7,9),true,(134441/1000000)⟩, ⟨areaIndex (3,4,7),true,(61781/500000)⟩,
   ⟨areaIndex (4,8,9),true,(68003/500000)⟩, ⟨areaIndex (3,8,9),true,(73063/500000)⟩, ⟨areaIndex (2,5,8),false,(601987/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(13287/100000)⟩, ⟨areaIndex (0,8,9),false,(12821/20000)⟩, ⟨areaIndex (0,2,8),false,(321679/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[55, 30, 87, 0, 25, 106, 103],⟨areaIndex (0,4,7),true,(337633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[56, 31, 88, 1, 38, 25, 102],⟨areaIndex (0,7,8),true,(122261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[54, 6, 86, 89, 111, 104, 24],⟨areaIndex (0,5,7),true,(18537/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[55, 7, 87, 90, 88, 72, 9],⟨areaIndex (4,7,8),true,(98681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[55, 42, 43, 89, 25, 87, 86],⟨areaIndex (2,3,8),true,(39747/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[56, 43, 44, 90, 92, 10, 21],⟨areaIndex (3,7,8),true,(124187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[18, 73, 23, 1, 20, 108],⟨areaIndex (0,5,8),true,(27479/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[19, 74, 24, 2, 20, 95],⟨areaIndex (1,5,8),true,(243497/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[20, 75, 25, 3, 88, 79],⟨areaIndex (4,5,8),true,(5191/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[58, 24, 86, 44, 121, 34, 118],⟨areaIndex (0,1,7),true,(114579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[59, 1, 27, 19, 122, 35, 119],⟨areaIndex (0,1,8),true,(2608/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 44, 85, 88, 93, 6],⟨areaIndex (2,3,7),true,(137917/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(137917/1000000)⟩, ⟨areaIndex (0,1,8),true,(2608/15625)⟩, ⟨areaIndex (0,1,7),true,(114579/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(5191/50000)⟩, ⟨areaIndex (1,5,8),true,(243497/1000000)⟩, ⟨areaIndex (0,5,8),true,(27479/250000)⟩,
   ⟨areaIndex (3,7,8),true,(124187/1000000)⟩, ⟨areaIndex (2,3,8),true,(39747/200000)⟩, ⟨areaIndex (4,7,8),true,(98681/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(18537/125000)⟩, ⟨areaIndex (0,7,8),true,(122261/1000000)⟩, ⟨areaIndex (0,4,7),true,(337633/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[20, 45, 86, 89, 92, 21],⟨areaIndex (2,4,7),true,(127741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[31, 46, 9, 4, 96, 95, 1],⟨areaIndex (2,3,8),true,(103357/500000)⟩⟩,
   .regular ⟨.polynomial 36,[88, 10],⟨areaIndex (0,2,4),true,(698531/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 42],⟨areaIndex (0,4,9),true,(349789/500000)⟩⟩,
   .regular ⟨.polynomial 38,[90, 10],⟨areaIndex (2,3,5),true,(724037/1000000)⟩⟩, .regular ⟨.polynomial 39,[91, 13],⟨areaIndex (2,4,5),true,(698531/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[7, 117, 103],⟨areaIndex (0,1,4),true,(22057/62500)⟩⟩, .regular ⟨.polynomial 41,[120, 12, 86],⟨areaIndex (0,3,5),true,(73979/250000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 115, 82],⟨areaIndex (0,5,9),true,(41787/125000)⟩⟩, .regular ⟨.polynomial 43,[21, 53, 8],⟨areaIndex (1,2,4),true,(373671/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 24, 96],⟨areaIndex (1,2,8),true,(311117/1000000)⟩⟩, .regular ⟨.polynomial 45,[55, 107, 26],⟨areaIndex (1,4,9),true,(412773/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(412773/1000000)⟩, ⟨areaIndex (1,2,8),true,(311117/1000000)⟩, ⟨areaIndex (1,2,4),true,(373671/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(41787/125000)⟩, ⟨areaIndex (0,3,5),true,(73979/250000)⟩, ⟨areaIndex (0,1,4),true,(22057/62500)⟩,
   ⟨areaIndex (2,4,5),true,(698531/1000000)⟩, ⟨areaIndex (2,3,5),true,(724037/1000000)⟩, ⟨areaIndex (0,4,9),true,(349789/500000)⟩,
   ⟨areaIndex (0,2,4),true,(698531/1000000)⟩, ⟨areaIndex (2,3,8),true,(103357/500000)⟩, ⟨areaIndex (2,4,7),true,(127741/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[91, 18, 57],⟨areaIndex (3,5,7),true,(349717/1000000)⟩⟩, .regular ⟨.polynomial 47,[137, 128, 6, 132, 85],⟨areaIndex (0,1,3),true,(190843/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[11, 121, 68, 25, 82],⟨areaIndex (0,2,7),true,(109997/1000000)⟩⟩, .regular ⟨.polynomial 5,[139, 68, 12, 117, 81],⟨areaIndex (0,2,9),true,(19219/200000)⟩⟩,
   .regular ⟨.polynomial 6,[111, 103, 109, 10, 40],⟨areaIndex (2,4,9),true,(27013/250000)⟩⟩, .regular ⟨.polynomial 48,[12, 103, 15, 106, 37],⟨areaIndex (2,3,7),true,(14379/100000)⟩⟩,
   .regular ⟨.polynomial 7,[15, 115, 129, 8, 91],⟨areaIndex (2,4,8),true,(68803/500000)⟩⟩, .regular ⟨.polynomial 49,[12, 99, 134, 7, 87],⟨areaIndex (1,3,4),true,(84069/500000)⟩⟩,
   .regular ⟨.polynomial 50,[131, 35, 16, 28, 33],⟨areaIndex (4,8,9),true,(146737/1000000)⟩⟩, .regular ⟨.polynomial 51,[142, 16, 13, 46, 86],⟨areaIndex (0,2,5),true,(157349/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 101, 14, 51, 46],⟨areaIndex (0,5,8),true,(15007/125000)⟩⟩, .regular ⟨.polynomial 53,[48, 10, 123, 112, 47],⟨areaIndex (1,5,7),true,(35483/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(35483/200000)⟩, ⟨areaIndex (0,5,8),true,(15007/125000)⟩, ⟨areaIndex (0,2,5),true,(157349/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(146737/1000000)⟩, ⟨areaIndex (1,3,4),true,(84069/500000)⟩, ⟨areaIndex (2,4,8),true,(68803/500000)⟩,
   ⟨areaIndex (2,3,7),true,(14379/100000)⟩, ⟨areaIndex (2,4,9),true,(27013/250000)⟩, ⟨areaIndex (0,2,9),true,(19219/200000)⟩,
   ⟨areaIndex (0,2,7),true,(109997/1000000)⟩, ⟨areaIndex (0,1,3),true,(190843/1000000)⟩, ⟨areaIndex (3,5,7),true,(349717/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[18, 103, 53, 107, 48],⟨areaIndex (4,5,8),true,(20857/200000)⟩⟩, .regular ⟨.polynomial 12,[33, 9, 111, 21, 6, 132, 47],⟨areaIndex (2,4,7),true,(68123/500000)⟩⟩,
   .regular ⟨.polynomial 13,[100, 12, 133, 126, 17, 125, 90],⟨areaIndex (0,5,7),true,(74723/500000)⟩⟩, .regular ⟨.polynomial 14,[116, 70, 113, 127, 56, 126, 94],⟨areaIndex (5,7,8),true,(143441/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 57, 125, 6, 139, 53, 89],⟨areaIndex (0,1,8),true,(175651/1000000)⟩⟩, .regular ⟨.polynomial 55,[9, 118, 46, 54, 128, 23, 53],⟨areaIndex (1,4,7),true,(16199/125000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 59, 111, 55, 127, 25, 91],⟨areaIndex (1,3,8),true,(16867/100000)⟩⟩, .regular ⟨.polynomial 19,[155, 48, 28, 130, 24, 13, 97],⟨areaIndex (0,3,7),true,(81971/500000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 42, 28, 118, 16, 40, 104],⟨areaIndex (7,8,9),true,(49771/500000)⟩⟩, .regular ⟨.polynomial 57,[157, 48, 23, 140, 26, 118, 105],⟨areaIndex (1,7,9),true,(12137/125000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 145, 131],⟨areaIndex (0,1,4),true,(361651/1000000)⟩⟩, .regular ⟨.polynomial 23,[20, 45, 121],⟨areaIndex (0,2,8),true,(162629/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(162629/500000)⟩, ⟨areaIndex (0,1,4),true,(361651/1000000)⟩, ⟨areaIndex (1,7,9),true,(12137/125000)⟩,
   ⟨areaIndex (7,8,9),true,(49771/500000)⟩, ⟨areaIndex (0,3,7),true,(81971/500000)⟩, ⟨areaIndex (1,3,8),true,(16867/100000)⟩,
   ⟨areaIndex (1,4,7),true,(16199/125000)⟩, ⟨areaIndex (0,1,8),true,(175651/1000000)⟩, ⟨areaIndex (5,7,8),true,(143441/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(74723/500000)⟩, ⟨areaIndex (2,4,7),true,(68123/500000)⟩, ⟨areaIndex (4,5,8),true,(20857/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 58,[149, 13, 115],⟨areaIndex (0,3,5),true,(38257/125000)⟩⟩, .regular ⟨.polynomial 24,[5, 144, 53],⟨areaIndex (0,3,9),true,(391383/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[11, 145, 112],⟨areaIndex (0,5,9),true,(167723/500000)⟩⟩, .regular ⟨.polynomial 26,[51, 138, 21],⟨areaIndex (1,2,3),true,(356773/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[52, 10, 14],⟨areaIndex (1,2,4),true,(385821/1000000)⟩⟩, .regular ⟨.polynomial 59,[140, 7, 57],⟨areaIndex (1,3,9),true,(324537/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[103, 16, 131],⟨areaIndex (4,5,7),false,(652331/1000000)⟩⟩, .regular ⟨.polynomial 30,[132, 129, 15],⟨areaIndex (2,5,8),true,(329441/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[123, 50, 16],⟨areaIndex (3,5,7),true,(90157/250000)⟩⟩, .regular ⟨.polynomial 32,[20, 53, 17],⟨areaIndex (4,5,7),true,(346407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (1,2,5),true,(356773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[120, 144, 158, 18, 44, 6],⟨areaIndex (2,4,8),true,(69583/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(69583/500000)⟩, ⟨areaIndex (1,2,5),true,(356773/1000000)⟩, ⟨areaIndex (4,5,7),true,(346407/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(90157/250000)⟩, ⟨areaIndex (2,5,8),true,(329441/1000000)⟩, ⟨areaIndex (4,5,7),false,(652331/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(324537/1000000)⟩, ⟨areaIndex (1,2,4),true,(385821/1000000)⟩, ⟨areaIndex (1,2,3),true,(356773/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(167723/500000)⟩, ⟨areaIndex (0,3,9),true,(391383/1000000)⟩, ⟨areaIndex (0,3,5),true,(38257/125000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[121, 145, 159, 19, 26, 1, 109],⟨areaIndex (2,5,8),false,(589311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[122, 146, 160, 20, 11, 7, 129],⟨areaIndex (3,8,9),true,(16101/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[122, 2, 161, 14, 34, 118],⟨areaIndex (0,8,9),false,(638213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[74, 137, 61, 36, 166, 146, 132],⟨areaIndex (3,4,7),true,(62359/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[75, 138, 62, 37, 14, 145, 2],⟨areaIndex (3,7,9),true,(1847/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[76, 139, 63, 38, 49, 36, 32],⟨areaIndex (4,7,9),true,(200173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[124, 133, 31, 167, 56, 153, 30],⟨areaIndex (1,7,8),true,(104199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[68, 63, 65, 166, 51, 1],⟨areaIndex (4,8,9),true,(36933/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[124, 2, 163, 67, 124],⟨areaIndex (0,4,7),false,(146741/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 24, 164, 67, 181, 46, 159],⟨areaIndex (1,2,7),true,(124783/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[125, 40, 157, 0, 23, 55, 173],⟨areaIndex (0,4,7),true,(44043/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[126, 41, 158, 1, 30, 23, 172],⟨areaIndex (0,7,8),true,(2207/15625)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2207/15625)⟩, ⟨areaIndex (0,4,7),true,(44043/125000)⟩, ⟨areaIndex (1,2,7),true,(124783/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(146741/250000)⟩, ⟨areaIndex (4,8,9),true,(36933/250000)⟩, ⟨areaIndex (1,7,8),true,(104199/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(200173/1000000)⟩, ⟨areaIndex (3,7,9),true,(1847/12500)⟩, ⟨areaIndex (3,4,7),true,(62359/500000)⟩,
   ⟨areaIndex (0,8,9),false,(638213/1000000)⟩, ⟨areaIndex (3,8,9),true,(16101/100000)⟩, ⟨areaIndex (2,5,8),false,(589311/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[124, 7, 26, 159, 181, 23, 21],⟨areaIndex (0,5,7),true,(154417/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[125, 8, 27, 160, 158, 142, 5],⟨areaIndex (4,7,8),true,(10023/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[125, 37, 66, 159, 22, 157, 57],⟨areaIndex (2,3,8),true,(105253/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[126, 38, 67, 160, 162, 11, 18],⟨areaIndex (3,7,8),true,(129993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[88, 143, 20, 1, 42, 27],⟨areaIndex (0,5,8),true,(127299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[89, 144, 21, 2, 18, 165],⟨areaIndex (1,5,8),true,(51343/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[90, 145, 22, 3, 60, 149],⟨areaIndex (4,5,8),true,(105403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[128, 21, 156, 41, 191, 32, 188],⟨areaIndex (0,1,7),true,(6067/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[129, 22, 157, 42, 92, 151],⟨areaIndex (3,5,7),false,(661333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[130, 2, 25, 21, 193, 34, 190],⟨areaIndex (0,1,8),true,(193393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[21, 42, 156, 159, 65, 7],⟨areaIndex (2,3,7),true,(147481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[28, 43, 9, 4, 166, 66, 0],⟨areaIndex (2,3,8),true,(21617/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(21617/100000)⟩, ⟨areaIndex (2,3,7),true,(147481/1000000)⟩, ⟨areaIndex (0,1,8),true,(193393/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(661333/1000000)⟩, ⟨areaIndex (0,1,7),true,(6067/50000)⟩, ⟨areaIndex (4,5,8),true,(105403/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(51343/200000)⟩, ⟨areaIndex (0,5,8),true,(127299/1000000)⟩, ⟨areaIndex (3,7,8),true,(129993/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(105253/500000)⟩, ⟨areaIndex (4,7,8),true,(10023/100000)⟩, ⟨areaIndex (0,5,7),true,(154417/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 36,[158, 10],⟨areaIndex (0,2,4),true,(8751/12500)⟩⟩, .regular ⟨.polynomial 37,[11, 40],⟨areaIndex (0,4,9),true,(353311/500000)⟩⟩,
   .regular ⟨.polynomial 38,[160, 10],⟨areaIndex (2,3,5),true,(729843/1000000)⟩⟩, .regular ⟨.polynomial 39,[161, 13],⟨areaIndex (2,4,5),true,(8751/12500)⟩⟩,
   .regular ⟨.polynomial 40,[6, 187, 173],⟨areaIndex (0,1,4),true,(379393/1000000)⟩⟩, .regular ⟨.polynomial 41,[190, 12, 156],⟨areaIndex (0,3,5),true,(313299/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[17, 185, 152],⟨areaIndex (0,5,9),true,(340417/1000000)⟩⟩, .regular ⟨.polynomial 43,[21, 49, 53],⟨areaIndex (1,2,4),true,(390621/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[22, 25, 166],⟨areaIndex (1,2,8),true,(160991/500000)⟩⟩, .regular ⟨.polynomial 45,[51, 47, 27],⟨areaIndex (1,4,9),true,(426861/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 18, 54],⟨areaIndex (3,5,7),true,(183217/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 190, 67, 24, 151],⟨areaIndex (0,2,7),true,(112443/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(112443/1000000)⟩, ⟨areaIndex (3,5,7),true,(183217/500000)⟩, ⟨areaIndex (1,4,9),true,(426861/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(160991/500000)⟩, ⟨areaIndex (1,2,4),true,(390621/1000000)⟩, ⟨areaIndex (0,5,9),true,(340417/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(313299/1000000)⟩, ⟨areaIndex (0,1,4),true,(379393/1000000)⟩, ⟨areaIndex (2,4,5),true,(8751/12500)⟩,
   ⟨areaIndex (2,3,5),true,(729843/1000000)⟩, ⟨areaIndex (0,4,9),true,(353311/500000)⟩, ⟨areaIndex (0,2,4),true,(8751/12500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 5,[208, 67, 11, 186, 150],⟨areaIndex (0,2,9),true,(19373/200000)⟩⟩, .regular ⟨.polynomial 6,[180, 172, 178, 9, 109],⟨areaIndex (2,4,9),true,(108211/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 172, 14, 175, 37],⟨areaIndex (2,3,7),true,(149291/1000000)⟩⟩, .regular ⟨.polynomial 49,[10, 167, 202, 5, 155],⟨areaIndex (1,3,4),true,(175401/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 26, 199, 62, 31],⟨areaIndex (2,4,8),true,(35283/250000)⟩⟩, .regular ⟨.polynomial 50,[200, 35, 15, 27, 32],⟨areaIndex (4,8,9),true,(76189/500000)⟩⟩,
   .regular ⟨.polynomial 51,[211, 15, 12, 43, 155],⟨areaIndex (0,2,5),true,(36287/200000)⟩⟩, .regular ⟨.polynomial 52,[0, 170, 13, 47, 115],⟨areaIndex (0,5,8),true,(331/2500)⟩⟩,
   .regular ⟨.polynomial 53,[45, 9, 192, 181, 116],⟨areaIndex (1,5,7),true,(206281/1000000)⟩⟩, .regular ⟨.polynomial 9,[17, 172, 49, 176, 117],⟨areaIndex (4,5,8),true,(52781/500000)⟩⟩,
   .regular ⟨.polynomial 12,[32, 9, 180, 20, 5, 201, 43],⟨areaIndex (2,4,7),true,(69373/500000)⟩⟩, .regular ⟨.polynomial 14,[184, 64, 181, 195, 51, 194, 162],⟨areaIndex (5,7,8),true,(29593/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(29593/200000)⟩, ⟨areaIndex (2,4,7),true,(69373/500000)⟩, ⟨areaIndex (4,5,8),true,(52781/500000)⟩,
   ⟨areaIndex (1,5,7),true,(206281/1000000)⟩, ⟨areaIndex (0,5,8),true,(331/2500)⟩, ⟨areaIndex (0,2,5),true,(36287/200000)⟩,
   ⟨areaIndex (4,8,9),true,(76189/500000)⟩, ⟨areaIndex (2,4,8),true,(35283/250000)⟩, ⟨areaIndex (1,3,4),true,(175401/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(149291/1000000)⟩, ⟨areaIndex (2,4,9),true,(108211/1000000)⟩, ⟨areaIndex (0,2,9),true,(19373/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 54,[19, 52, 193, 5, 207, 49, 157],⟨areaIndex (0,1,8),true,(99277/500000)⟩⟩, .regular ⟨.polynomial 55,[9, 186, 45, 50, 196, 21, 121],⟨areaIndex (1,4,7),true,(69413/500000)⟩⟩,
   .regular ⟨.polynomial 56,[10, 54, 179, 51, 195, 23, 159],⟨areaIndex (1,3,8),true,(11261/62500)⟩⟩, .regular ⟨.polynomial 61,[4, 178, 37, 24, 185, 182, 30],⟨areaIndex (2,4,8),true,(71601/500000)⟩⟩,
   .regular ⟨.polynomial 19,[224, 48, 27, 199, 23, 13, 166],⟨areaIndex (0,3,7),true,(171863/1000000)⟩⟩, .regular ⟨.polynomial 20,[15, 41, 27, 187, 16, 39, 173],⟨areaIndex (7,8,9),true,(51447/500000)⟩⟩,
   .regular ⟨.polynomial 57,[226, 48, 22, 209, 25, 187, 174],⟨areaIndex (1,7,9),true,(102347/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 214, 200],⟨areaIndex (0,1,4),true,(192277/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 44, 190],⟨areaIndex (0,2,8),true,(346691/1000000)⟩⟩, .regular ⟨.polynomial 58,[218, 13, 184],⟨areaIndex (0,3,5),true,(199/625)⟩⟩,
   .regular ⟨.polynomial 24,[5, 213, 53],⟨areaIndex (0,3,9),true,(412623/1000000)⟩⟩, .regular ⟨.polynomial 26,[49, 206, 20],⟨areaIndex (1,2,3),true,(183537/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(183537/500000)⟩, ⟨areaIndex (0,3,9),true,(412623/1000000)⟩, ⟨areaIndex (0,3,5),true,(199/625)⟩,
   ⟨areaIndex (0,2,8),true,(346691/1000000)⟩, ⟨areaIndex (0,1,4),true,(192277/500000)⟩, ⟨areaIndex (1,7,9),true,(102347/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(51447/500000)⟩, ⟨areaIndex (0,3,7),true,(171863/1000000)⟩, ⟨areaIndex (2,4,8),true,(71601/500000)⟩,
   ⟨areaIndex (1,3,8),true,(11261/62500)⟩, ⟨areaIndex (1,4,7),true,(69413/500000)⟩, ⟨areaIndex (0,1,8),true,(99277/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[207, 5, 55],⟨areaIndex (1,3,9),true,(343107/1000000)⟩⟩, .regular ⟨.polynomial 29,[170, 14, 198],⟨areaIndex (4,5,7),false,(649831/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[199, 196, 14],⟨areaIndex (2,5,8),true,(66793/200000)⟩⟩, .regular ⟨.polynomial 31,[190, 47, 15],⟨areaIndex (3,5,7),true,(185479/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 50, 16],⟨areaIndex (4,5,7),true,(353757/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(183537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[187, 211, 225, 17, 23, 0, 175],⟨areaIndex (2,5,8),false,(292449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[188, 212, 226, 18, 8, 6, 195],⟨areaIndex (3,8,9),true,(166119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,9, true⟩,[188, 16, 227, 11, 31, 184],⟨areaIndex (0,8,9),false,(634103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[140, 203, 57, 33, 232, 212, 198],⟨areaIndex (3,4,7),true,(31367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[141, 204, 58, 34, 11, 211, 2],⟨areaIndex (3,7,9),true,(75991/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[142, 205, 59, 35, 45, 33, 29],⟨areaIndex (4,7,9),true,(202433/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(202433/1000000)⟩, ⟨areaIndex (3,7,9),true,(75991/500000)⟩, ⟨areaIndex (3,4,7),true,(31367/250000)⟩,
   ⟨areaIndex (0,8,9),false,(634103/1000000)⟩, ⟨areaIndex (3,8,9),true,(166119/1000000)⟩, ⟨areaIndex (2,5,8),false,(292449/500000)⟩,
   ⟨areaIndex (1,2,5),true,(183537/500000)⟩, ⟨areaIndex (4,5,7),true,(353757/1000000)⟩, ⟨areaIndex (3,5,7),true,(185479/500000)⟩,
   ⟨areaIndex (2,5,8),true,(66793/200000)⟩, ⟨areaIndex (4,5,7),false,(649831/1000000)⟩, ⟨areaIndex (1,3,9),true,(343107/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[190, 199, 28, 233, 52, 219, 27],⟨areaIndex (1,7,8),true,(26991/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[64, 59, 61, 232, 47, 1],⟨areaIndex (4,8,9),true,(4773/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[190, 2, 229, 63, 190],⟨areaIndex (0,4,7),false,(9136/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[6, 21, 230, 63, 247, 42, 225],⟨areaIndex (1,2,7),true,(126583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[191, 37, 223, 0, 27, 19, 237],⟨areaIndex (0,7,8),true,(74851/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[189, 6, 22, 224, 21, 240, 51],⟨areaIndex (0,4,7),true,(358283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[190, 7, 23, 225, 247, 20, 47],⟨areaIndex (0,5,7),true,(79229/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[191, 8, 24, 226, 224, 208, 5],⟨areaIndex (4,7,8),true,(100891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[191, 34, 62, 225, 227, 10, 16],⟨areaIndex (3,7,8),true,(131777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[153, 208, 18, 57, 38, 23],⟨areaIndex (0,5,8),true,(135841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[154, 209, 19, 58, 16, 230],⟨areaIndex (1,5,8),true,(130397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[155, 210, 20, 59, 55, 214],⟨areaIndex (4,5,8),true,(53013/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(53013/500000)⟩, ⟨areaIndex (1,5,8),true,(130397/500000)⟩, ⟨areaIndex (0,5,8),true,(135841/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(131777/1000000)⟩, ⟨areaIndex (4,7,8),true,(100891/1000000)⟩, ⟨areaIndex (0,5,7),true,(79229/500000)⟩,
   ⟨areaIndex (0,4,7),true,(358283/1000000)⟩, ⟨areaIndex (0,7,8),true,(74851/500000)⟩, ⟨areaIndex (1,2,7),true,(126583/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(9136/15625)⟩, ⟨areaIndex (4,8,9),true,(4773/31250)⟩, ⟨areaIndex (1,7,8),true,(26991/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[193, 19, 221, 37, 256, 28, 253],⟨areaIndex (0,1,7),true,(30939/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[194, 20, 222, 38, 157, 216],⟨areaIndex (3,5,7),false,(658761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[195, 2, 23, 34, 258, 30, 255],⟨areaIndex (0,1,8),true,(25431/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 39, 221, 224, 60, 63],⟨areaIndex (2,3,7),true,(75209/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[26, 40, 8, 4, 231, 61, 0],⟨areaIndex (2,3,8),true,(21857/100000)⟩⟩, .regular ⟨.polynomial 36,[223, 9],⟨areaIndex (0,2,4),true,(700741/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[10, 36],⟨areaIndex (0,4,9),true,(142127/200000)⟩⟩, .regular ⟨.polynomial 38,[225, 10],⟨areaIndex (2,3,5),true,(731627/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[226, 12],⟨areaIndex (2,4,5),true,(700741/1000000)⟩⟩, .regular ⟨.polynomial 40,[6, 252, 238],⟨areaIndex (0,1,4),true,(48681/125000)⟩⟩,
   .regular ⟨.polynomial 41,[255, 12, 221],⟨areaIndex (0,3,5),true,(321841/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 250, 217],⟨areaIndex (0,5,9),true,(172229/500000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(172229/500000)⟩, ⟨areaIndex (0,3,5),true,(321841/1000000)⟩, ⟨areaIndex (0,1,4),true,(48681/125000)⟩,
   ⟨areaIndex (2,4,5),true,(700741/1000000)⟩, ⟨areaIndex (2,3,5),true,(731627/1000000)⟩, ⟨areaIndex (0,4,9),true,(142127/200000)⟩,
   ⟨areaIndex (0,2,4),true,(700741/1000000)⟩, ⟨areaIndex (2,3,8),true,(21857/100000)⟩, ⟨areaIndex (2,3,7),true,(75209/500000)⟩,
   ⟨areaIndex (0,1,8),true,(25431/125000)⟩, ⟨areaIndex (3,5,7),false,(658761/1000000)⟩, ⟨areaIndex (0,1,7),true,(30939/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 43,[20, 46, 49],⟨areaIndex (1,2,4),true,(80831/200000)⟩⟩, .regular ⟨.polynomial 44,[21, 24, 231],⟨areaIndex (1,2,8),true,(327547/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[48, 43, 26],⟨areaIndex (1,4,9),true,(221803/500000)⟩⟩, .regular ⟨.polynomial 46,[226, 18, 51],⟨areaIndex (3,5,7),true,(186371/500000)⟩⟩,
   .regular ⟨.polynomial 4,[10, 255, 63, 22, 216],⟨areaIndex (0,2,7),true,(4539/40000)⟩⟩, .regular ⟨.polynomial 5,[273, 63, 11, 251, 215],⟨areaIndex (0,2,9),true,(96963/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[245, 237, 243, 9, 174],⟨areaIndex (2,4,9),true,(54139/500000)⟩⟩, .regular ⟨.polynomial 48,[11, 237, 14, 240, 36],⟨areaIndex (2,3,7),true,(151083/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 232, 267, 5, 220],⟨areaIndex (1,3,4),true,(45443/250000)⟩⟩, .regular ⟨.polynomial 50,[264, 33, 14, 25, 30],⟨areaIndex (4,8,9),true,(77409/500000)⟩⟩,
   .regular ⟨.polynomial 51,[275, 14, 11, 40, 219],⟨areaIndex (0,2,5),true,(188029/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 234, 12, 44, 179],⟨areaIndex (0,5,8),true,(17223/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(17223/125000)⟩, ⟨areaIndex (0,2,5),true,(188029/1000000)⟩, ⟨areaIndex (4,8,9),true,(77409/500000)⟩,
   ⟨areaIndex (1,3,4),true,(45443/250000)⟩, ⟨areaIndex (2,3,7),true,(151083/1000000)⟩, ⟨areaIndex (2,4,9),true,(54139/500000)⟩,
   ⟨areaIndex (0,2,9),true,(96963/1000000)⟩, ⟨areaIndex (0,2,7),true,(4539/40000)⟩, ⟨areaIndex (3,5,7),true,(186371/500000)⟩,
   ⟨areaIndex (1,4,9),true,(221803/500000)⟩, ⟨areaIndex (1,2,8),true,(327547/1000000)⟩, ⟨areaIndex (1,2,4),true,(80831/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[42, 8, 256, 245, 180],⟨areaIndex (1,5,7),true,(53249/250000)⟩⟩, .regular ⟨.polynomial 9,[16, 236, 46, 240, 181],⟨areaIndex (4,5,8),true,(53047/500000)⟩⟩,
   .regular ⟨.polynomial 12,[30, 8, 244, 19, 58, 265, 41],⟨areaIndex (2,4,7),true,(70327/500000)⟩⟩, .regular ⟨.polynomial 14,[248, 60, 245, 259, 48, 258, 226],⟨areaIndex (5,7,8),true,(150113/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 49, 257, 5, 271, 46, 221],⟨areaIndex (0,1,8),true,(51523/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 250, 43, 47, 260, 20, 185],⟨areaIndex (1,4,7),true,(141267/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 51, 243, 48, 259, 22, 223],⟨areaIndex (1,3,8),true,(36953/200000)⟩⟩, .regular ⟨.polynomial 61,[4, 242, 35, 23, 249, 246, 29],⟨areaIndex (2,4,8),true,(36259/250000)⟩⟩,
   .regular ⟨.polynomial 19,[288, 46, 26, 263, 22, 12, 230],⟨areaIndex (0,3,7),true,(174867/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 40, 26, 251, 15, 37, 237],⟨areaIndex (7,8,9),true,(2089/20000)⟩⟩,
   .regular ⟨.polynomial 57,[290, 46, 21, 273, 24, 251, 238],⟨areaIndex (1,7,9),true,(52537/500000)⟩⟩, .regular ⟨.polynomial 22,[6, 278, 264],⟨areaIndex (0,1,4),true,(98023/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(98023/250000)⟩, ⟨areaIndex (1,7,9),true,(52537/500000)⟩, ⟨areaIndex (7,8,9),true,(2089/20000)⟩,
   ⟨areaIndex (0,3,7),true,(174867/1000000)⟩, ⟨areaIndex (2,4,8),true,(36259/250000)⟩, ⟨areaIndex (1,3,8),true,(36953/200000)⟩,
   ⟨areaIndex (1,4,7),true,(141267/1000000)⟩, ⟨areaIndex (0,1,8),true,(51523/250000)⟩, ⟨areaIndex (5,7,8),true,(150113/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(70327/500000)⟩, ⟨areaIndex (4,5,8),true,(53047/500000)⟩, ⟨areaIndex (1,5,7),true,(53249/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 23,[19, 43, 254],⟨areaIndex (0,2,8),true,(356177/1000000)⟩⟩, .regular ⟨.polynomial 58,[282, 13, 248],⟨areaIndex (0,3,5),true,(40473/125000)⟩⟩,
   .regular ⟨.polynomial 24,[5, 277, 51],⟨areaIndex (0,3,9),true,(419849/1000000)⟩⟩, .regular ⟨.polynomial 62,[46, 278, 5],⟨areaIndex (0,8,9),true,(21697/62500)⟩⟩,
   .regular ⟨.polynomial 26,[48, 271, 20],⟨areaIndex (1,2,3),true,(185333/500000)⟩⟩, .regular ⟨.polynomial 59,[272, 6, 54],⟨areaIndex (1,3,9),true,(43757/125000)⟩⟩,
   .regular ⟨.polynomial 29,[235, 15, 263],⟨areaIndex (4,5,7),false,(647923/1000000)⟩⟩, .regular ⟨.polynomial 30,[264, 261, 15],⟨areaIndex (2,5,8),true,(336113/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[255, 47, 16],⟨areaIndex (3,5,7),true,(37489/100000)⟩⟩, .regular ⟨.polynomial 32,[19, 49, 17],⟨areaIndex (4,5,7),true,(178549/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(185333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[252, 276, 290, 18, 24, 0, 240],⟨areaIndex (2,5,8),false,(58359/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(58359/100000)⟩, ⟨areaIndex (1,2,5),true,(185333/500000)⟩, ⟨areaIndex (4,5,7),true,(178549/500000)⟩,
   ⟨areaIndex (3,5,7),true,(37489/100000)⟩, ⟨areaIndex (2,5,8),true,(336113/1000000)⟩, ⟨areaIndex (4,5,7),false,(647923/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(43757/125000)⟩, ⟨areaIndex (1,2,3),true,(185333/500000)⟩, ⟨areaIndex (0,8,9),true,(21697/62500)⟩,
   ⟨areaIndex (0,3,9),true,(419849/1000000)⟩, ⟨areaIndex (0,3,5),true,(40473/125000)⟩, ⟨areaIndex (0,2,8),true,(356177/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[253, 277, 291, 19, 9, 6, 260],⟨areaIndex (3,8,9),true,(83969/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[204, 267, 56, 32, 296, 276, 262],⟨areaIndex (3,4,7),true,(62901/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[205, 268, 57, 33, 11, 275, 1],⟨areaIndex (3,7,9),true,(19183/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[206, 269, 58, 34, 44, 32, 29],⟨areaIndex (4,7,9),true,(203559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[254, 263, 28, 297, 51, 283, 27],⟨areaIndex (1,7,8),true,(108929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[62, 57, 60, 296, 46, 1],⟨areaIndex (4,8,9),true,(154997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[254, 2, 293, 60, 254],⟨areaIndex (0,4,7),false,(291789/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[255, 1, 15, 298, 255],⟨areaIndex (0,8,9),false,(31607/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 295, 63, 312, 42, 290],⟨areaIndex (1,2,7),true,(63753/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[256, 37, 288, 0, 28, 20, 302],⟨areaIndex (0,7,8),true,(152887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[254, 7, 23, 289, 22, 305, 51],⟨areaIndex (0,4,7),true,(360679/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[255, 8, 24, 290, 312, 21, 47],⟨areaIndex (0,5,7),true,(160669/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(160669/1000000)⟩, ⟨areaIndex (0,4,7),true,(360679/1000000)⟩, ⟨areaIndex (0,7,8),true,(152887/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63753/500000)⟩, ⟨areaIndex (0,8,9),false,(31607/50000)⟩, ⟨areaIndex (0,4,7),false,(291789/500000)⟩,
   ⟨areaIndex (4,8,9),true,(154997/1000000)⟩, ⟨areaIndex (1,7,8),true,(108929/1000000)⟩, ⟨areaIndex (4,7,9),true,(203559/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(19183/125000)⟩, ⟨areaIndex (3,4,7),true,(62901/500000)⟩, ⟨areaIndex (3,8,9),true,(83969/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[256, 9, 25, 291, 289, 273, 6],⟨areaIndex (4,7,8),true,(10119/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[256, 35, 62, 290, 292, 11, 16],⟨areaIndex (3,7,8),true,(132441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[218, 273, 18, 57, 39, 24],⟨areaIndex (0,5,8),true,(69633/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[219, 274, 19, 58, 16, 295],⟨areaIndex (1,5,8),true,(131299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[220, 275, 20, 59, 55, 279],⟨areaIndex (4,5,8),true,(53157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[258, 19, 286, 38, 321, 29, 318],⟨areaIndex (0,1,7),true,(15569/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[259, 20, 287, 39, 222, 281],⟨areaIndex (3,5,7),false,(328399/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[260, 2, 23, 35, 323, 31, 320],⟨areaIndex (0,1,8),true,(25879/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 40, 286, 289, 60, 63],⟨areaIndex (2,3,7),true,(151421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[26, 41, 8, 4, 296, 61, 0],⟨areaIndex (2,3,8),true,(43921/200000)⟩⟩,
   .regular ⟨.polynomial 36,[288, 9],⟨areaIndex (0,2,4),true,(8763/12500)⟩⟩, .regular ⟨.polynomial 37,[10, 37],⟨areaIndex (0,4,9),true,(71249/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(71249/100000)⟩, ⟨areaIndex (0,2,4),true,(8763/12500)⟩, ⟨areaIndex (2,3,8),true,(43921/200000)⟩,
   ⟨areaIndex (2,3,7),true,(151421/1000000)⟩, ⟨areaIndex (0,1,8),true,(25879/125000)⟩, ⟨areaIndex (3,5,7),false,(328399/500000)⟩,
   ⟨areaIndex (0,1,7),true,(15569/125000)⟩, ⟨areaIndex (4,5,8),true,(53157/500000)⟩, ⟨areaIndex (1,5,8),true,(131299/500000)⟩,
   ⟨areaIndex (0,5,8),true,(69633/500000)⟩, ⟨areaIndex (3,7,8),true,(132441/1000000)⟩, ⟨areaIndex (4,7,8),true,(10119/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[290, 10],⟨areaIndex (2,3,5),true,(732291/1000000)⟩⟩, .regular ⟨.polynomial 39,[291, 12],⟨areaIndex (2,4,5),true,(8763/12500)⟩⟩,
   .regular ⟨.polynomial 40,[6, 317, 303],⟨areaIndex (0,1,4),true,(49129/125000)⟩⟩, .regular ⟨.polynomial 41,[320, 12, 286],⟨areaIndex (0,3,5),true,(162633/500000)⟩⟩,
   .regular ⟨.polynomial 42,[16, 315, 282],⟨areaIndex (0,5,9),true,(346669/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 47, 50],⟨areaIndex (1,2,4),true,(409427/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[21, 25, 296],⟨areaIndex (1,2,8),true,(65887/200000)⟩⟩, .regular ⟨.polynomial 45,[49, 44, 27],⟨areaIndex (1,4,9),true,(4499/10000)⟩⟩,
   .regular ⟨.polynomial 46,[291, 18, 52],⟨areaIndex (3,5,7),true,(187777/500000)⟩⟩, .regular ⟨.polynomial 4,[10, 320, 63, 22, 281],⟨areaIndex (0,2,7),true,(11381/100000)⟩⟩,
   .regular ⟨.polynomial 5,[338, 63, 11, 316, 280],⟨areaIndex (0,2,9),true,(97007/1000000)⟩⟩, .regular ⟨.polynomial 6,[310, 302, 308, 9, 239],⟨areaIndex (2,4,9),true,(108309/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(108309/1000000)⟩, ⟨areaIndex (0,2,9),true,(97007/1000000)⟩, ⟨areaIndex (0,2,7),true,(11381/100000)⟩,
   ⟨areaIndex (3,5,7),true,(187777/500000)⟩, ⟨areaIndex (1,4,9),true,(4499/10000)⟩, ⟨areaIndex (1,2,8),true,(65887/200000)⟩,
   ⟨areaIndex (1,2,4),true,(409427/1000000)⟩, ⟨areaIndex (0,5,9),true,(346669/1000000)⟩, ⟨areaIndex (0,3,5),true,(162633/500000)⟩,
   ⟨areaIndex (0,1,4),true,(49129/125000)⟩, ⟨areaIndex (2,4,5),true,(8763/12500)⟩, ⟨areaIndex (2,3,5),true,(732291/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 48,[11, 302, 14, 305, 36],⟨areaIndex (2,3,7),true,(37923/250000)⟩⟩, .regular ⟨.polynomial 49,[10, 297, 332, 5, 285],⟨areaIndex (1,3,4),true,(92073/500000)⟩⟩,
   .regular ⟨.polynomial 50,[329, 34, 14, 25, 31],⟨areaIndex (4,8,9),true,(77991/500000)⟩⟩, .regular ⟨.polynomial 51,[340, 14, 11, 40, 284],⟨areaIndex (0,2,5),true,(190541/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 299, 12, 44, 244],⟨areaIndex (0,5,8),true,(140073/1000000)⟩⟩, .regular ⟨.polynomial 53,[42, 8, 321, 310, 245],⟨areaIndex (1,5,7),true,(215621/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 301, 46, 305, 246],⟨areaIndex (4,5,8),true,(21269/200000)⟩⟩, .regular ⟨.polynomial 12,[30, 8, 309, 19, 59, 330, 35],⟨areaIndex (2,4,7),true,(141687/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[313, 61, 310, 324, 48, 323, 291],⟨areaIndex (5,7,8),true,(18877/125000)⟩⟩, .regular ⟨.polynomial 54,[18, 49, 322, 5, 336, 46, 286],⟨areaIndex (0,1,8),true,(209051/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 315, 44, 47, 325, 20, 250],⟨areaIndex (1,4,7),true,(5687/40000)⟩⟩, .regular ⟨.polynomial 56,[9, 51, 308, 48, 324, 22, 288],⟨areaIndex (1,3,8),true,(93281/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(93281/500000)⟩, ⟨areaIndex (1,4,7),true,(5687/40000)⟩, ⟨areaIndex (0,1,8),true,(209051/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(18877/125000)⟩, ⟨areaIndex (2,4,7),true,(141687/1000000)⟩, ⟨areaIndex (4,5,8),true,(21269/200000)⟩,
   ⟨areaIndex (1,5,7),true,(215621/1000000)⟩, ⟨areaIndex (0,5,8),true,(140073/1000000)⟩, ⟨areaIndex (0,2,5),true,(190541/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(77991/500000)⟩, ⟨areaIndex (1,3,4),true,(92073/500000)⟩, ⟨areaIndex (2,3,7),true,(37923/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 61,[4, 307, 35, 23, 314, 311, 29],⟨areaIndex (2,4,8),true,(146051/1000000)⟩⟩, .regular ⟨.polynomial 19,[353, 47, 26, 328, 22, 12, 295],⟨areaIndex (0,3,7),true,(175949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 40, 26, 316, 15, 37, 302],⟨areaIndex (7,8,9),true,(2627/25000)⟩⟩, .regular ⟨.polynomial 57,[355, 47, 21, 338, 24, 316, 303],⟨areaIndex (1,7,9),true,(106127/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 343, 329],⟨areaIndex (0,1,4),true,(395051/1000000)⟩⟩, .regular ⟨.polynomial 63,[305, 344, 4],⟨areaIndex (0,2,8),false,(321263/500000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 44, 320],⟨areaIndex (0,2,8),true,(359697/1000000)⟩⟩, .regular ⟨.polynomial 58,[348, 14, 314],⟨areaIndex (0,3,5),true,(326073/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 343, 53],⟨areaIndex (0,3,9),true,(422413/1000000)⟩⟩, .regular ⟨.polynomial 62,[47, 344, 6],⟨areaIndex (0,8,9),true,(350967/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[49, 337, 21],⟨areaIndex (1,2,3),true,(186099/500000)⟩⟩, .regular ⟨.polynomial 59,[338, 7, 56],⟨areaIndex (1,3,9),true,(352591/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(352591/1000000)⟩, ⟨areaIndex (1,2,3),true,(186099/500000)⟩, ⟨areaIndex (0,8,9),true,(350967/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(422413/1000000)⟩, ⟨areaIndex (0,3,5),true,(326073/1000000)⟩, ⟨areaIndex (0,2,8),true,(359697/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(321263/500000)⟩, ⟨areaIndex (0,1,4),true,(395051/1000000)⟩, ⟨areaIndex (1,7,9),true,(106127/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(2627/25000)⟩, ⟨areaIndex (0,3,7),true,(175949/1000000)⟩, ⟨areaIndex (2,4,8),true,(146051/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 29,[301, 16, 329],⟨areaIndex (4,5,7),false,(64689/100000)⟩⟩, .regular ⟨.polynomial 30,[330, 327, 16],⟨areaIndex (2,5,8),true,(42127/125000)⟩⟩,
   .regular ⟨.polynomial 31,[321, 48, 17],⟨areaIndex (3,5,7),true,(376457/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 50, 18],⟨areaIndex (4,5,7),true,(358551/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(186099/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[318, 342, 356, 19, 25, 0, 306],⟨areaIndex (2,5,8),false,(583071/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[319, 343, 357, 20, 9, 6, 326],⟨areaIndex (3,8,9),true,(168593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 333, 57, 33, 362, 342, 328],⟨areaIndex (3,4,7),true,(125971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 334, 58, 34, 11, 341, 1],⟨areaIndex (3,7,9),true,(154069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 335, 59, 35, 45, 33, 30],⟨areaIndex (4,7,9),true,(204203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[320, 329, 29, 363, 52, 349, 28],⟨areaIndex (1,7,8),true,(10929/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[64, 58, 61, 362, 47, 1],⟨areaIndex (4,8,9),true,(39021/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(39021/250000)⟩, ⟨areaIndex (1,7,8),true,(10929/100000)⟩, ⟨areaIndex (4,7,9),true,(204203/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154069/1000000)⟩, ⟨areaIndex (3,4,7),true,(125971/1000000)⟩, ⟨areaIndex (3,8,9),true,(168593/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(583071/1000000)⟩, ⟨areaIndex (1,2,5),true,(186099/500000)⟩, ⟨areaIndex (4,5,7),true,(358551/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(376457/1000000)⟩, ⟨areaIndex (2,5,8),true,(42127/125000)⟩, ⟨areaIndex (4,5,7),false,(64689/100000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[320, 2, 359, 61, 320],⟨areaIndex (0,4,7),false,(291467/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[321, 1, 15, 364, 321],⟨areaIndex (0,8,9),false,(631053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 361, 64, 378, 43, 356],⟨areaIndex (1,2,7),true,(31961/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[322, 38, 354, 0, 29, 20, 368],⟨areaIndex (0,7,8),true,(19263/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[320, 7, 24, 355, 23, 371, 52],⟨areaIndex (0,4,7),true,(361669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[321, 8, 25, 356, 378, 21, 48],⟨areaIndex (0,5,7),true,(161651/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[322, 9, 26, 357, 355, 339, 6],⟨areaIndex (4,7,8),true,(50667/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[322, 36, 63, 356, 358, 11, 16],⟨areaIndex (3,7,8),true,(132723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[284, 339, 18, 58, 40, 24],⟨areaIndex (0,5,8),true,(17587/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[285, 340, 19, 59, 16, 361],⟨areaIndex (1,5,8),true,(263359/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[286, 341, 20, 60, 56, 345],⟨areaIndex (4,5,8),true,(106437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[324, 19, 352, 39, 387, 30, 384],⟨areaIndex (0,1,7),true,(1951/15625)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(1951/15625)⟩, ⟨areaIndex (4,5,8),true,(106437/1000000)⟩, ⟨areaIndex (1,5,8),true,(263359/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(17587/125000)⟩, ⟨areaIndex (3,7,8),true,(132723/1000000)⟩, ⟨areaIndex (4,7,8),true,(50667/500000)⟩,
   ⟨areaIndex (0,5,7),true,(161651/1000000)⟩, ⟨areaIndex (0,4,7),true,(361669/1000000)⟩, ⟨areaIndex (0,7,8),true,(19263/125000)⟩,
   ⟨areaIndex (1,2,7),true,(31961/250000)⟩, ⟨areaIndex (0,8,9),false,(631053/1000000)⟩, ⟨areaIndex (0,4,7),false,(291467/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[325, 20, 353, 40, 288, 347],⟨areaIndex (3,5,7),false,(131147/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 40, 351, 354, 60, 63],⟨areaIndex (2,3,7),true,(151827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 41, 7, 3, 361, 61, 0],⟨areaIndex (2,3,8),true,(2751/12500)⟩⟩, .regular ⟨.polynomial 36,[353, 8],⟨areaIndex (0,2,4),true,(10956/15625)⟩⟩,
   .regular ⟨.polynomial 37,[9, 37],⟨areaIndex (0,4,9),true,(44579/62500)⟩⟩, .regular ⟨.polynomial 38,[355, 9],⟨areaIndex (2,3,5),true,(732573/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[356, 11],⟨areaIndex (2,4,5),true,(10956/15625)⟩⟩, .regular ⟨.polynomial 41,[384, 10, 350],⟨areaIndex (0,3,5),true,(40837/125000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 379, 346],⟨areaIndex (0,5,9),true,(347651/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 46, 49],⟨areaIndex (1,2,4),true,(205853/500000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 23, 360],⟨areaIndex (1,2,8),true,(165067/500000)⟩⟩, .regular ⟨.polynomial 45,[48, 43, 25],⟨areaIndex (1,4,9),true,(90501/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(90501/200000)⟩, ⟨areaIndex (1,2,8),true,(165067/500000)⟩, ⟨areaIndex (1,2,4),true,(205853/500000)⟩,
   ⟨areaIndex (0,5,9),true,(347651/1000000)⟩, ⟨areaIndex (0,3,5),true,(40837/125000)⟩, ⟨areaIndex (2,4,5),true,(10956/15625)⟩,
   ⟨areaIndex (2,3,5),true,(732573/1000000)⟩, ⟨areaIndex (0,4,9),true,(44579/62500)⟩, ⟨areaIndex (0,2,4),true,(10956/15625)⟩,
   ⟨areaIndex (2,3,8),true,(2751/12500)⟩, ⟨areaIndex (2,3,7),true,(151827/1000000)⟩, ⟨areaIndex (3,5,7),false,(131147/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[355, 16, 51],⟨areaIndex (3,5,7),true,(376739/1000000)⟩⟩, .regular ⟨.polynomial 4,[9, 384, 62, 20, 345],⟨areaIndex (0,2,7),true,(113953/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[402, 62, 10, 380, 344],⟨areaIndex (0,2,9),true,(24257/250000)⟩⟩, .regular ⟨.polynomial 6,[374, 366, 372, 8, 303],⟨areaIndex (2,4,9),true,(27081/250000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 366, 13, 369, 34],⟨areaIndex (2,3,7),true,(37987/250000)⟩⟩, .regular ⟨.polynomial 49,[48, 361, 396, 5, 349],⟨areaIndex (1,3,4),true,(37037/200000)⟩⟩,
   .regular ⟨.polynomial 50,[393, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(156567/1000000)⟩⟩, .regular ⟨.polynomial 51,[404, 13, 11, 38, 348],⟨areaIndex (0,2,5),true,(23951/125000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 363, 12, 42, 308],⟨areaIndex (0,5,8),true,(141037/1000000)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 385, 374, 309],⟨areaIndex (1,5,7),true,(108371/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 365, 44, 369, 310],⟨areaIndex (4,5,8),true,(26613/250000)⟩⟩, .regular ⟨.polynomial 12,[28, 8, 373, 18, 58, 394, 33],⟨areaIndex (2,4,7),true,(7111/50000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(7111/50000)⟩, ⟨areaIndex (4,5,8),true,(26613/250000)⟩, ⟨areaIndex (1,5,7),true,(108371/500000)⟩,
   ⟨areaIndex (0,5,8),true,(141037/1000000)⟩, ⟨areaIndex (0,2,5),true,(23951/125000)⟩, ⟨areaIndex (4,8,9),true,(156567/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(37037/200000)⟩, ⟨areaIndex (2,3,7),true,(37987/250000)⟩, ⟨areaIndex (2,4,9),true,(27081/250000)⟩,
   ⟨areaIndex (0,2,9),true,(24257/250000)⟩, ⟨areaIndex (0,2,7),true,(113953/1000000)⟩, ⟨areaIndex (3,5,7),true,(376739/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[377, 60, 374, 388, 46, 387, 355],⟨areaIndex (5,7,8),true,(75689/500000)⟩⟩, .regular ⟨.polynomial 54,[56, 47, 386, 5, 400, 44, 350],⟨areaIndex (0,1,8),true,(421/2000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 379, 42, 45, 389, 19, 314],⟨areaIndex (1,4,7),true,(71289/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 49, 372, 46, 388, 21, 352],⟨areaIndex (1,3,8),true,(187339/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 371, 33, 22, 378, 375, 27],⟨areaIndex (2,4,8),true,(18321/125000)⟩⟩, .regular ⟨.polynomial 19,[417, 45, 25, 392, 60, 12, 359],⟨areaIndex (0,3,7),true,(2758/15625)⟩⟩,
   .regular ⟨.polynomial 20,[14, 38, 25, 380, 15, 35, 366],⟨areaIndex (7,8,9),true,(26333/250000)⟩⟩, .regular ⟨.polynomial 57,[419, 45, 21, 402, 62, 380, 367],⟨areaIndex (1,7,9),true,(13331/125000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 407, 393],⟨areaIndex (0,1,4),true,(793/2000)⟩⟩, .regular ⟨.polynomial 63,[369, 408, 4],⟨areaIndex (0,2,8),false,(642009/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 42, 384],⟨areaIndex (0,2,8),true,(361057/1000000)⟩⟩, .regular ⟨.polynomial 58,[412, 14, 378],⟨areaIndex (0,3,5),true,(327037/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(327037/1000000)⟩, ⟨areaIndex (0,2,8),true,(361057/1000000)⟩, ⟨areaIndex (0,2,8),false,(642009/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(793/2000)⟩, ⟨areaIndex (1,7,9),true,(13331/125000)⟩, ⟨areaIndex (7,8,9),true,(26333/250000)⟩,
   ⟨areaIndex (0,3,7),true,(2758/15625)⟩, ⟨areaIndex (2,4,8),true,(18321/125000)⟩, ⟨areaIndex (1,3,8),true,(187339/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(71289/500000)⟩, ⟨areaIndex (0,1,8),true,(421/2000)⟩, ⟨areaIndex (5,7,8),true,(75689/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 24,[6, 407, 51],⟨areaIndex (0,3,9),true,(423581/1000000)⟩⟩, .regular ⟨.polynomial 62,[45, 408, 6],⟨areaIndex (0,8,9),true,(88109/250000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 401, 21],⟨areaIndex (1,2,3),true,(46599/125000)⟩⟩, .regular ⟨.polynomial 59,[402, 7, 54],⟨areaIndex (1,3,9),true,(353717/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[365, 16, 393],⟨areaIndex (4,5,7),false,(646357/1000000)⟩⟩, .regular ⟨.polynomial 30,[394, 391, 16],⟨areaIndex (2,5,8),true,(168689/500000)⟩⟩,
   .regular ⟨.polynomial 31,[385, 46, 17],⟨areaIndex (3,5,7),true,(377101/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 48, 18],⟨areaIndex (4,5,7),true,(89791/250000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(46599/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[382, 406, 420, 19, 25, 0, 370],⟨areaIndex (2,5,8),false,(291429/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[383, 407, 421, 20, 9, 6, 390],⟨areaIndex (3,8,9),true,(168887/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 397, 55, 33, 426, 406, 392],⟨areaIndex (3,4,7),true,(25209/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(25209/200000)⟩, ⟨areaIndex (3,8,9),true,(168887/1000000)⟩, ⟨areaIndex (2,5,8),false,(291429/500000)⟩,
   ⟨areaIndex (1,2,5),true,(46599/125000)⟩, ⟨areaIndex (4,5,7),true,(89791/250000)⟩, ⟨areaIndex (3,5,7),true,(377101/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(168689/500000)⟩, ⟨areaIndex (4,5,7),false,(646357/1000000)⟩, ⟨areaIndex (1,3,9),true,(353717/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(46599/125000)⟩, ⟨areaIndex (0,8,9),true,(88109/250000)⟩, ⟨areaIndex (0,3,9),true,(423581/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 398, 56, 34, 11, 405, 1],⟨areaIndex (3,7,9),true,(38589/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 399, 57, 35, 44, 33, 30],⟨areaIndex (4,7,9),true,(204517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[384, 393, 29, 427, 50, 413, 28],⟨areaIndex (1,7,8),true,(54721/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[62, 56, 59, 426, 46, 1],⟨areaIndex (4,8,9),true,(78309/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[384, 2, 423, 59, 384],⟨areaIndex (0,4,7),false,(29131/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[385, 1, 15, 428, 385],⟨areaIndex (0,8,9),false,(630519/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 425, 62, 442, 43, 420],⟨areaIndex (1,2,7),true,(15997/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[386, 38, 418, 0, 29, 20, 432],⟨areaIndex (0,7,8),true,(154647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[384, 7, 24, 419, 23, 435, 51],⟨areaIndex (0,4,7),true,(45267/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[385, 8, 25, 420, 442, 21, 48],⟨areaIndex (0,5,7),true,(162099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[386, 9, 26, 421, 419, 403, 6],⟨areaIndex (4,7,8),true,(25351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[386, 36, 61, 420, 422, 11, 16],⟨areaIndex (3,7,8),true,(66421/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(66421/500000)⟩, ⟨areaIndex (4,7,8),true,(25351/250000)⟩, ⟨areaIndex (0,5,7),true,(162099/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(45267/125000)⟩, ⟨areaIndex (0,7,8),true,(154647/1000000)⟩, ⟨areaIndex (1,2,7),true,(15997/125000)⟩,
   ⟨areaIndex (0,8,9),false,(630519/1000000)⟩, ⟨areaIndex (0,4,7),false,(29131/50000)⟩, ⟨areaIndex (4,8,9),true,(78309/500000)⟩,
   ⟨areaIndex (1,7,8),true,(54721/500000)⟩, ⟨areaIndex (4,7,9),true,(204517/1000000)⟩, ⟨areaIndex (3,7,9),true,(38589/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[348, 403, 18, 57, 40, 24],⟨areaIndex (0,5,8),true,(28259/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[349, 404, 19, 58, 16, 425],⟨areaIndex (1,5,8),true,(263661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[350, 405, 20, 59, 55, 409],⟨areaIndex (4,5,8),true,(106489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[388, 19, 416, 39, 451, 30, 448],⟨areaIndex (0,1,7),true,(125017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[389, 20, 417, 40, 352, 411],⟨areaIndex (3,5,7),false,(327593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 40, 415, 418, 59, 62],⟨areaIndex (2,3,7),true,(152003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 41, 7, 3, 425, 60, 0],⟨areaIndex (2,3,8),true,(110153/500000)⟩⟩, .regular ⟨.polynomial 36,[417, 8],⟨areaIndex (0,2,4),true,(350627/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 37],⟨areaIndex (0,4,9),true,(356793/500000)⟩⟩, .regular ⟨.polynomial 38,[419, 9],⟨areaIndex (2,3,5),true,(183173/250000)⟩⟩,
   .regular ⟨.polynomial 39,[420, 11],⟨areaIndex (2,4,5),true,(350627/500000)⟩⟩, .regular ⟨.polynomial 41,[448, 10, 414],⟨areaIndex (0,3,5),true,(65459/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(65459/200000)⟩, ⟨areaIndex (2,4,5),true,(350627/500000)⟩, ⟨areaIndex (2,3,5),true,(183173/250000)⟩,
   ⟨areaIndex (0,4,9),true,(356793/500000)⟩, ⟨areaIndex (0,2,4),true,(350627/500000)⟩, ⟨areaIndex (2,3,8),true,(110153/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152003/1000000)⟩, ⟨areaIndex (3,5,7),false,(327593/500000)⟩, ⟨areaIndex (0,1,7),true,(125017/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(106489/1000000)⟩, ⟨areaIndex (1,5,8),true,(263661/1000000)⟩, ⟨areaIndex (0,5,8),true,(28259/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 42,[14, 443, 410],⟨areaIndex (0,5,9),true,(348099/1000000)⟩⟩, .regular ⟨.polynomial 43,[18, 46, 49],⟨areaIndex (1,2,4),true,(206387/500000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 23, 424],⟨areaIndex (1,2,8),true,(165209/500000)⟩⟩, .regular ⟨.polynomial 45,[48, 43, 25],⟨areaIndex (1,4,9),true,(453743/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[419, 16, 51],⟨areaIndex (3,5,7),true,(18861/50000)⟩⟩, .regular ⟨.polynomial 4,[9, 448, 62, 20, 409],⟨areaIndex (0,2,7),true,(5701/50000)⟩⟩,
   .regular ⟨.polynomial 5,[466, 62, 10, 444, 408],⟨areaIndex (0,2,9),true,(48519/500000)⟩⟩, .regular ⟨.polynomial 6,[438, 430, 436, 8, 367],⟨areaIndex (2,4,9),true,(108331/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 430, 13, 433, 34],⟨areaIndex (2,3,7),true,(152059/1000000)⟩⟩, .regular ⟨.polynomial 49,[48, 425, 460, 5, 413],⟨areaIndex (1,3,4),true,(185731/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[457, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(39211/250000)⟩⟩, .regular ⟨.polynomial 51,[468, 13, 11, 38, 412],⟨areaIndex (0,2,5),true,(192041/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(192041/1000000)⟩, ⟨areaIndex (4,8,9),true,(39211/250000)⟩, ⟨areaIndex (1,3,4),true,(185731/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(152059/1000000)⟩, ⟨areaIndex (2,4,9),true,(108331/1000000)⟩, ⟨areaIndex (0,2,9),true,(48519/500000)⟩,
   ⟨areaIndex (0,2,7),true,(5701/50000)⟩, ⟨areaIndex (3,5,7),true,(18861/50000)⟩, ⟨areaIndex (1,4,9),true,(453743/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(165209/500000)⟩, ⟨areaIndex (1,2,4),true,(206387/500000)⟩, ⟨areaIndex (0,5,9),true,(348099/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 52,[0, 427, 12, 42, 372],⟨areaIndex (0,5,8),true,(28287/200000)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 449, 438, 373],⟨areaIndex (1,5,7),true,(108593/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 429, 44, 433, 374],⟨areaIndex (4,5,8),true,(1664/15625)⟩⟩, .regular ⟨.polynomial 12,[28, 8, 437, 18, 58, 458, 33],⟨areaIndex (2,4,7),true,(35619/250000)⟩⟩,
   .regular ⟨.polynomial 14,[441, 60, 438, 452, 46, 451, 419],⟨areaIndex (5,7,8),true,(15153/100000)⟩⟩, .regular ⟨.polynomial 54,[56, 47, 450, 5, 464, 44, 414],⟨areaIndex (0,1,8),true,(8453/40000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 443, 42, 45, 453, 19, 378],⟨areaIndex (1,4,7),true,(71377/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 49, 436, 46, 452, 21, 416],⟨areaIndex (1,3,8),true,(187699/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[4, 435, 33, 22, 442, 439, 27],⟨areaIndex (2,4,8),true,(18353/125000)⟩⟩, .regular ⟨.polynomial 19,[481, 45, 25, 456, 60, 12, 423],⟨areaIndex (0,3,7),true,(176869/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 38, 25, 444, 15, 35, 430],⟨areaIndex (7,8,9),true,(105443/1000000)⟩⟩, .regular ⟨.polynomial 57,[483, 45, 21, 466, 62, 444, 431],⟨areaIndex (1,7,9),true,(106947/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(106947/1000000)⟩, ⟨areaIndex (7,8,9),true,(105443/1000000)⟩, ⟨areaIndex (0,3,7),true,(176869/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(18353/125000)⟩, ⟨areaIndex (1,3,8),true,(187699/1000000)⟩, ⟨areaIndex (1,4,7),true,(71377/500000)⟩,
   ⟨areaIndex (0,1,8),true,(8453/40000)⟩, ⟨areaIndex (5,7,8),true,(15153/100000)⟩, ⟨areaIndex (2,4,7),true,(35619/250000)⟩,
   ⟨areaIndex (4,5,8),true,(1664/15625)⟩, ⟨areaIndex (1,5,7),true,(108593/500000)⟩, ⟨areaIndex (0,5,8),true,(28287/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 22,[6, 471, 457],⟨areaIndex (0,1,4),true,(15893/40000)⟩⟩, .regular ⟨.polynomial 63,[433, 472, 4],⟨areaIndex (0,2,8),false,(641753/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 42, 448],⟨areaIndex (0,2,8),true,(361667/1000000)⟩⟩, .regular ⟨.polynomial 58,[476, 14, 442],⟨areaIndex (0,3,5),true,(65487/200000)⟩⟩,
   .regular ⟨.polynomial 24,[6, 471, 51],⟨areaIndex (0,3,9),true,(16969/40000)⟩⟩, .regular ⟨.polynomial 62,[45, 472, 6],⟨areaIndex (0,8,9),true,(35309/100000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 465, 21],⟨areaIndex (1,2,3),true,(74607/200000)⟩⟩, .regular ⟨.polynomial 59,[466, 7, 54],⟨areaIndex (1,3,9),true,(354303/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[429, 16, 457],⟨areaIndex (4,5,7),false,(646101/1000000)⟩⟩, .regular ⟨.polynomial 30,[458, 455, 16],⟨areaIndex (2,5,8),true,(33753/100000)⟩⟩,
   .regular ⟨.polynomial 31,[449, 46, 17],⟨areaIndex (3,5,7),true,(94343/250000)⟩⟩, .regular ⟨.polynomial 32,[20, 48, 18],⟨areaIndex (4,5,7),true,(35943/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(35943/100000)⟩, ⟨areaIndex (3,5,7),true,(94343/250000)⟩, ⟨areaIndex (2,5,8),true,(33753/100000)⟩,
   ⟨areaIndex (4,5,7),false,(646101/1000000)⟩, ⟨areaIndex (1,3,9),true,(354303/1000000)⟩, ⟨areaIndex (1,2,3),true,(74607/200000)⟩,
   ⟨areaIndex (0,8,9),true,(35309/100000)⟩, ⟨areaIndex (0,3,9),true,(16969/40000)⟩, ⟨areaIndex (0,3,5),true,(65487/200000)⟩,
   ⟨areaIndex (0,2,8),true,(361667/1000000)⟩, ⟨areaIndex (0,2,8),false,(641753/1000000)⟩, ⟨areaIndex (0,1,4),true,(15893/40000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(74607/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[446, 470, 484, 19, 25, 0, 434],⟨areaIndex (2,5,8),false,(582771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[447, 471, 485, 20, 9, 6, 454],⟨areaIndex (3,8,9),true,(33809/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 461, 55, 33, 490, 470, 456],⟨areaIndex (3,4,7),true,(394/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 462, 56, 34, 11, 469, 1],⟨areaIndex (3,7,9),true,(15451/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 463, 57, 35, 44, 33, 30],⟨areaIndex (4,7,9),true,(204661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[448, 457, 29, 491, 50, 477, 28],⟨areaIndex (1,7,8),true,(21901/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[62, 56, 59, 490, 46, 1],⟨areaIndex (4,8,9),true,(156867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[448, 2, 487, 59, 448],⟨areaIndex (0,4,7),false,(145619/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[449, 1, 15, 492, 449],⟨areaIndex (0,8,9),false,(63027/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 489, 62, 506, 43, 484],⟨areaIndex (1,2,7),true,(4001/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[450, 38, 482, 0, 29, 20, 496],⟨areaIndex (0,7,8),true,(9683/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(9683/62500)⟩, ⟨areaIndex (1,2,7),true,(4001/31250)⟩, ⟨areaIndex (0,8,9),false,(63027/100000)⟩,
   ⟨areaIndex (0,4,7),false,(145619/250000)⟩, ⟨areaIndex (4,8,9),true,(156867/1000000)⟩, ⟨areaIndex (1,7,8),true,(21901/200000)⟩,
   ⟨areaIndex (4,7,9),true,(204661/1000000)⟩, ⟨areaIndex (3,7,9),true,(15451/100000)⟩, ⟨areaIndex (3,4,7),true,(394/3125)⟩,
   ⟨areaIndex (3,8,9),true,(33809/200000)⟩, ⟨areaIndex (2,5,8),false,(582771/1000000)⟩, ⟨areaIndex (1,2,5),true,(74607/200000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[448, 7, 24, 483, 23, 499, 51],⟨areaIndex (0,4,7),true,(181193/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[449, 8, 25, 484, 506, 21, 48],⟨areaIndex (0,5,7),true,(81159/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[450, 9, 26, 485, 483, 467, 6],⟨areaIndex (4,7,8),true,(101437/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[450, 36, 61, 484, 486, 11, 16],⟨areaIndex (3,7,8),true,(33223/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[412, 467, 18, 57, 40, 24],⟨areaIndex (0,5,8),true,(70771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[413, 468, 19, 58, 16, 489],⟨areaIndex (1,5,8),true,(65947/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[414, 469, 20, 59, 55, 473],⟨areaIndex (4,5,8),true,(6657/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[452, 19, 480, 39, 515, 30, 512],⟨areaIndex (0,1,7),true,(7819/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[453, 20, 481, 40, 416, 475],⟨areaIndex (3,5,7),false,(654923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[19, 40, 479, 482, 59, 62],⟨areaIndex (2,3,7),true,(152081/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[25, 41, 7, 3, 489, 60, 0],⟨areaIndex (2,3,8),true,(220411/1000000)⟩⟩, .regular ⟨.polynomial 36,[481, 8],⟨areaIndex (0,2,4),true,(701287/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(701287/1000000)⟩, ⟨areaIndex (2,3,8),true,(220411/1000000)⟩, ⟨areaIndex (2,3,7),true,(152081/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(654923/1000000)⟩, ⟨areaIndex (0,1,7),true,(7819/62500)⟩, ⟨areaIndex (4,5,8),true,(6657/62500)⟩,
   ⟨areaIndex (1,5,8),true,(65947/250000)⟩, ⟨areaIndex (0,5,8),true,(70771/500000)⟩, ⟨areaIndex (3,7,8),true,(33223/250000)⟩,
   ⟨areaIndex (4,7,8),true,(101437/1000000)⟩, ⟨areaIndex (0,5,7),true,(81159/500000)⟩, ⟨areaIndex (0,4,7),true,(181193/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 37,[9, 37],⟨areaIndex (0,4,9),true,(71373/100000)⟩⟩, .regular ⟨.polynomial 38,[483, 9],⟨areaIndex (2,3,5),true,(366371/500000)⟩⟩,
   .regular ⟨.polynomial 39,[484, 11],⟨areaIndex (2,4,5),true,(701287/1000000)⟩⟩, .regular ⟨.polynomial 41,[512, 10, 478],⟨areaIndex (0,3,5),true,(163771/500000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 507, 474],⟨areaIndex (0,5,9),true,(174159/500000)⟩⟩, .regular ⟨.polynomial 43,[18, 46, 49],⟨areaIndex (1,2,4),true,(206631/500000)⟩⟩,
   .regular ⟨.polynomial 44,[19, 23, 488],⟨areaIndex (1,2,8),true,(330537/1000000)⟩⟩, .regular ⟨.polynomial 45,[48, 43, 25],⟨areaIndex (1,4,9),true,(227181/500000)⟩⟩,
   .regular ⟨.polynomial 46,[483, 16, 51],⟨areaIndex (3,5,7),true,(188711/500000)⟩⟩, .regular ⟨.polynomial 4,[9, 512, 62, 20, 473],⟨areaIndex (0,2,7),true,(22811/200000)⟩⟩,
   .regular ⟨.polynomial 5,[530, 62, 10, 508, 472],⟨areaIndex (0,2,9),true,(97043/1000000)⟩⟩, .regular ⟨.polynomial 6,[502, 494, 500, 8, 431],⟨areaIndex (2,4,9),true,(54167/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(54167/500000)⟩, ⟨areaIndex (0,2,9),true,(97043/1000000)⟩, ⟨areaIndex (0,2,7),true,(22811/200000)⟩,
   ⟨areaIndex (3,5,7),true,(188711/500000)⟩, ⟨areaIndex (1,4,9),true,(227181/500000)⟩, ⟨areaIndex (1,2,8),true,(330537/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(206631/500000)⟩, ⟨areaIndex (0,5,9),true,(174159/500000)⟩, ⟨areaIndex (0,3,5),true,(163771/500000)⟩,
   ⟨areaIndex (2,4,5),true,(701287/1000000)⟩, ⟨areaIndex (2,3,5),true,(366371/500000)⟩, ⟨areaIndex (0,4,9),true,(71373/100000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 48,[10, 494, 13, 497, 34],⟨areaIndex (2,3,7),true,(76053/500000)⟩⟩, .regular ⟨.polynomial 49,[48, 489, 524, 5, 477],⟨areaIndex (1,3,4),true,(93007/500000)⟩⟩,
   .regular ⟨.polynomial 50,[521, 32, 13, 23, 29],⟨areaIndex (4,8,9),true,(156971/1000000)⟩⟩, .regular ⟨.polynomial 51,[532, 13, 11, 38, 476],⟨areaIndex (0,2,5),true,(192219/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 491, 12, 42, 436],⟨areaIndex (0,5,8),true,(177/1250)⟩⟩, .regular ⟨.polynomial 53,[40, 8, 513, 502, 437],⟨areaIndex (1,5,7),true,(21737/100000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 493, 44, 497, 438],⟨areaIndex (4,5,8),true,(21303/200000)⟩⟩, .regular ⟨.polynomial 12,[28, 8, 501, 18, 58, 522, 33],⟨areaIndex (2,4,7),true,(71299/500000)⟩⟩,
   .regular ⟨.polynomial 14,[505, 60, 502, 516, 46, 515, 483],⟨areaIndex (5,7,8),true,(151599/1000000)⟩⟩, .regular ⟨.polynomial 54,[56, 47, 514, 5, 528, 44, 478],⟨areaIndex (0,1,8),true,(105877/500000)⟩⟩,
   .regular ⟨.polynomial 55,[8, 507, 42, 45, 517, 19, 442],⟨areaIndex (1,4,7),true,(71417/500000)⟩⟩, .regular ⟨.polynomial 56,[9, 49, 500, 46, 516, 21, 480],⟨areaIndex (1,3,8),true,(18787/100000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(18787/100000)⟩, ⟨areaIndex (1,4,7),true,(71417/500000)⟩, ⟨areaIndex (0,1,8),true,(105877/500000)⟩,
   ⟨areaIndex (5,7,8),true,(151599/1000000)⟩, ⟨areaIndex (2,4,7),true,(71299/500000)⟩, ⟨areaIndex (4,5,8),true,(21303/200000)⟩,
   ⟨areaIndex (1,5,7),true,(21737/100000)⟩, ⟨areaIndex (0,5,8),true,(177/1250)⟩, ⟨areaIndex (0,2,5),true,(192219/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(156971/1000000)⟩, ⟨areaIndex (1,3,4),true,(93007/500000)⟩, ⟨areaIndex (2,3,7),true,(76053/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 61,[4, 499, 33, 22, 506, 503, 27],⟨areaIndex (2,4,8),true,(29389/200000)⟩⟩, .regular ⟨.polynomial 19,[545, 45, 25, 520, 60, 12, 487],⟨areaIndex (0,3,7),true,(177063/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 38, 25, 508, 15, 35, 494],⟨areaIndex (7,8,9),true,(52749/500000)⟩⟩, .regular ⟨.polynomial 57,[547, 45, 21, 530, 62, 508, 495],⟨areaIndex (1,7,9),true,(107101/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 535, 521],⟨areaIndex (0,1,4),true,(198877/500000)⟩⟩, .regular ⟨.polynomial 63,[497, 536, 4],⟨areaIndex (0,2,8),false,(20051/31250)⟩⟩,
   .regular ⟨.polynomial 23,[20, 42, 512],⟨areaIndex (0,2,8),true,(361983/1000000)⟩⟩, .regular ⟨.polynomial 58,[540, 14, 506],⟨areaIndex (0,3,5),true,(819/2500)⟩⟩,
   .regular ⟨.polynomial 24,[6, 535, 51],⟨areaIndex (0,3,9),true,(424573/1000000)⟩⟩, .regular ⟨.polynomial 62,[45, 536, 6],⟨areaIndex (0,8,9),true,(176713/500000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 529, 21],⟨areaIndex (1,2,3),true,(186569/500000)⟩⟩, .regular ⟨.polynomial 59,[530, 7, 54],⟨areaIndex (1,3,9),true,(354611/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(354611/1000000)⟩, ⟨areaIndex (1,2,3),true,(186569/500000)⟩, ⟨areaIndex (0,8,9),true,(176713/500000)⟩,
   ⟨areaIndex (0,3,9),true,(424573/1000000)⟩, ⟨areaIndex (0,3,5),true,(819/2500)⟩, ⟨areaIndex (0,2,8),true,(361983/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(20051/31250)⟩, ⟨areaIndex (0,1,4),true,(198877/500000)⟩, ⟨areaIndex (1,7,9),true,(107101/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(52749/500000)⟩, ⟨areaIndex (0,3,7),true,(177063/1000000)⟩, ⟨areaIndex (2,4,8),true,(29389/200000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 29,[493, 16, 521],⟨areaIndex (4,5,7),false,(645979/1000000)⟩⟩, .regular ⟨.polynomial 30,[522, 519, 16],⟨areaIndex (2,5,8),true,(337599/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[513, 46, 17],⟨areaIndex (3,5,7),true,(377491/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 48, 18],⟨areaIndex (4,5,7),true,(359551/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(186569/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[510, 534, 548, 19, 25, 0, 498],⟨areaIndex (2,5,8),false,(116547/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[511, 535, 549, 20, 9, 6, 518],⟨areaIndex (3,8,9),true,(169129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 525, 55, 33, 554, 534, 520],⟨areaIndex (3,4,7),true,(126097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 526, 56, 34, 11, 533, 1],⟨areaIndex (3,7,9),true,(154591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 527, 57, 35, 44, 33, 30],⟨areaIndex (4,7,9),true,(204727/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[512, 521, 29, 555, 50, 541, 28],⟨areaIndex (1,7,8),true,(109533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[62, 56, 59, 554, 46, 1],⟨areaIndex (4,8,9),true,(156981/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(156981/1000000)⟩, ⟨areaIndex (1,7,8),true,(109533/1000000)⟩, ⟨areaIndex (4,7,9),true,(204727/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(154591/1000000)⟩, ⟨areaIndex (3,4,7),true,(126097/1000000)⟩, ⟨areaIndex (3,8,9),true,(169129/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(116547/200000)⟩, ⟨areaIndex (1,2,5),true,(186569/500000)⟩, ⟨areaIndex (4,5,7),true,(359551/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(377491/1000000)⟩, ⟨areaIndex (2,5,8),true,(337599/1000000)⟩, ⟨areaIndex (4,5,7),false,(645979/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[512, 2, 551, 59, 512],⟨areaIndex (0,4,7),false,(58241/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[513, 1, 15, 556, 513],⟨areaIndex (0,8,9),false,(157539/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 23, 553, 62, 570, 43, 548],⟨areaIndex (1,2,7),true,(16007/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[514, 38, 546, 0, 29, 20, 560],⟨areaIndex (0,7,8),true,(2423/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[512, 7, 24, 547, 23, 563, 51],⟨areaIndex (0,4,7),true,(362513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[513, 8, 25, 548, 570, 21, 48],⟨areaIndex (0,5,7),true,(20303/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[514, 9, 26, 549, 547, 531, 6],⟨areaIndex (4,7,8),true,(25363/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[514, 36, 61, 548, 550, 11, 16],⟨areaIndex (3,7,8),true,(26583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[476, 531, 18, 57, 40, 24],⟨areaIndex (0,5,8),true,(70823/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[477, 532, 19, 58, 16, 553],⟨areaIndex (1,5,8),true,(52769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[478, 533, 20, 59, 55, 537],⟨areaIndex (4,5,8),true,(106523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[516, 19, 544, 39, 479, 538],⟨areaIndex (3,5,7),false,(654797/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(654797/1000000)⟩, ⟨areaIndex (4,5,8),true,(106523/1000000)⟩, ⟨areaIndex (1,5,8),true,(52769/200000)⟩,
   ⟨areaIndex (0,5,8),true,(70823/500000)⟩, ⟨areaIndex (3,7,8),true,(26583/200000)⟩, ⟨areaIndex (4,7,8),true,(25363/250000)⟩,
   ⟨areaIndex (0,5,7),true,(20303/125000)⟩, ⟨areaIndex (0,4,7),true,(362513/1000000)⟩, ⟨areaIndex (0,7,8),true,(2423/15625)⟩,
   ⟨areaIndex (1,2,7),true,(16007/125000)⟩, ⟨areaIndex (0,8,9),false,(157539/250000)⟩, ⟨areaIndex (0,4,7),false,(58241/100000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[18, 39, 542, 545, 58, 61],⟨areaIndex (2,3,7),true,(30423/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[24, 40, 6, 2, 552, 59, 0],⟨areaIndex (2,3,8),true,(110229/500000)⟩⟩,
   .regular ⟨.polynomial 36,[544, 7],⟨areaIndex (0,2,4),true,(350651/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 36],⟨areaIndex (0,4,9),true,(3569/5000)⟩⟩,
   .regular ⟨.polynomial 38,[546, 8],⟨areaIndex (2,3,5),true,(146553/200000)⟩⟩, .regular ⟨.polynomial 39,[547, 10],⟨areaIndex (2,4,5),true,(350651/500000)⟩⟩,
   .regular ⟨.polynomial 41,[575, 9, 541],⟨areaIndex (0,3,5),true,(163823/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 570, 537],⟨areaIndex (0,5,9),true,(43553/125000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 45, 48],⟨areaIndex (1,2,4),true,(25843/62500)⟩⟩, .regular ⟨.polynomial 44,[18, 22, 551],⟨areaIndex (1,2,8),true,(330589/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[47, 42, 24],⟨areaIndex (1,4,9),true,(227331/500000)⟩⟩, .regular ⟨.polynomial 4,[8, 574, 60, 18, 535],⟨areaIndex (0,2,7),true,(114073/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(114073/1000000)⟩, ⟨areaIndex (1,4,9),true,(227331/500000)⟩, ⟨areaIndex (1,2,8),true,(330589/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(25843/62500)⟩, ⟨areaIndex (0,5,9),true,(43553/125000)⟩, ⟨areaIndex (0,3,5),true,(163823/500000)⟩,
   ⟨areaIndex (2,4,5),true,(350651/500000)⟩, ⟨areaIndex (2,3,5),true,(146553/200000)⟩, ⟨areaIndex (0,4,9),true,(3569/5000)⟩,
   ⟨areaIndex (0,2,4),true,(350651/500000)⟩, ⟨areaIndex (2,3,8),true,(110229/500000)⟩, ⟨areaIndex (2,3,7),true,(30423/200000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 5,[592, 60, 9, 570, 534],⟨areaIndex (0,2,9),true,(19409/200000)⟩⟩, .regular ⟨.polynomial 6,[564, 556, 562, 7, 493],⟨areaIndex (2,4,9),true,(6771/62500)⟩⟩,
   .regular ⟨.polynomial 48,[9, 556, 12, 559, 32],⟨areaIndex (2,3,7),true,(152127/1000000)⟩⟩, .regular ⟨.polynomial 49,[46, 551, 586, 4, 539],⟨areaIndex (1,3,4),true,(93077/500000)⟩⟩,
   .regular ⟨.polynomial 50,[583, 30, 12, 21, 27],⟨areaIndex (4,8,9),true,(15703/100000)⟩⟩, .regular ⟨.polynomial 51,[594, 12, 10, 36, 538],⟨areaIndex (0,2,5),true,(96147/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 553, 11, 40, 498],⟨areaIndex (0,5,8),true,(141671/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 554, 41, 558, 499],⟨areaIndex (4,5,8),true,(26631/250000)⟩⟩,
   .regular ⟨.polynomial 12,[25, 7, 562, 16, 55, 583, 30],⟨areaIndex (2,4,7),true,(71327/500000)⟩⟩, .regular ⟨.polynomial 14,[566, 57, 563, 577, 43, 576, 544],⟨areaIndex (5,7,8),true,(151631/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[53, 44, 575, 4, 589, 41, 539],⟨areaIndex (0,1,8),true,(3312/15625)⟩⟩, .regular ⟨.polynomial 55,[7, 568, 39, 42, 578, 17, 503],⟨areaIndex (1,4,7),true,(17859/125000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(17859/125000)⟩, ⟨areaIndex (0,1,8),true,(3312/15625)⟩, ⟨areaIndex (5,7,8),true,(151631/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(71327/500000)⟩, ⟨areaIndex (4,5,8),true,(26631/250000)⟩, ⟨areaIndex (0,5,8),true,(141671/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(96147/500000)⟩, ⟨areaIndex (4,8,9),true,(15703/100000)⟩, ⟨areaIndex (1,3,4),true,(93077/500000)⟩,
   ⟨areaIndex (2,3,7),true,(152127/1000000)⟩, ⟨areaIndex (2,4,9),true,(6771/62500)⟩, ⟨areaIndex (0,2,9),true,(19409/200000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 56,[8, 46, 561, 43, 577, 19, 541],⟨areaIndex (1,3,8),true,(11747/62500)⟩⟩, .regular ⟨.polynomial 61,[4, 560, 30, 20, 567, 564, 25],⟨areaIndex (2,4,8),true,(147001/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[606, 42, 23, 581, 57, 11, 548],⟨areaIndex (0,3,7),true,(88581/500000)⟩⟩, .regular ⟨.polynomial 20,[13, 35, 23, 569, 14, 32, 555],⟨areaIndex (7,8,9),true,(4221/40000)⟩⟩,
   .regular ⟨.polynomial 57,[608, 42, 19, 591, 59, 569, 556],⟨areaIndex (1,7,9),true,(107177/1000000)⟩⟩, .regular ⟨.polynomial 22,[6, 596, 582],⟨areaIndex (0,1,4),true,(24873/62500)⟩⟩,
   .regular ⟨.polynomial 63,[558, 597, 4],⟨areaIndex (0,2,8),false,(80197/125000)⟩⟩, .regular ⟨.polynomial 23,[19, 39, 573],⟨areaIndex (0,2,8),true,(72429/200000)⟩⟩,
   .regular ⟨.polynomial 58,[601, 13, 567],⟨areaIndex (0,3,5),true,(327671/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 596, 48],⟨areaIndex (0,3,9),true,(424753/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[42, 597, 6],⟨areaIndex (0,8,9),true,(353597/1000000)⟩⟩, .regular ⟨.polynomial 26,[44, 590, 20],⟨areaIndex (1,2,3),true,(373183/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(373183/1000000)⟩, ⟨areaIndex (0,8,9),true,(353597/1000000)⟩, ⟨areaIndex (0,3,9),true,(424753/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(327671/1000000)⟩, ⟨areaIndex (0,2,8),true,(72429/200000)⟩, ⟨areaIndex (0,2,8),false,(80197/125000)⟩,
   ⟨areaIndex (0,1,4),true,(24873/62500)⟩, ⟨areaIndex (1,7,9),true,(107177/1000000)⟩, ⟨areaIndex (7,8,9),true,(4221/40000)⟩,
   ⟨areaIndex (0,3,7),true,(88581/500000)⟩, ⟨areaIndex (2,4,8),true,(147001/1000000)⟩, ⟨areaIndex (1,3,8),true,(11747/62500)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 59,[591, 7, 51],⟨areaIndex (1,3,9),true,(22173/62500)⟩⟩, .regular ⟨.polynomial 29,[554, 16, 582],⟨areaIndex (4,5,7),false,(645923/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[583, 580, 16],⟨areaIndex (2,5,8),true,(337631/1000000)⟩⟩, .regular ⟨.polynomial 31,[574, 43, 17],⟨areaIndex (3,5,7),true,(188773/500000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 45, 18],⟨areaIndex (4,5,7),true,(359607/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(373183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[571, 595, 609, 19, 24, 0, 559],⟨areaIndex (2,5,8),false,(1821/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[572, 596, 610, 20, 9, 6, 579],⟨areaIndex (3,8,9),true,(42293/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[13, 586, 52, 32, 615, 595, 581],⟨areaIndex (3,4,7),true,(63053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[14, 587, 53, 33, 11, 594, 1],⟨areaIndex (3,7,9),true,(19329/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[15, 588, 54, 34, 42, 32, 29],⟨areaIndex (4,7,9),true,(204759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[58, 52, 55, 614, 43, 0],⟨areaIndex (4,8,9),true,(31407/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(31407/200000)⟩, ⟨areaIndex (4,7,9),true,(204759/1000000)⟩, ⟨areaIndex (3,7,9),true,(19329/125000)⟩,
   ⟨areaIndex (3,4,7),true,(63053/500000)⟩, ⟨areaIndex (3,8,9),true,(42293/250000)⟩, ⟨areaIndex (2,5,8),false,(1821/3125)⟩,
   ⟨areaIndex (1,2,5),true,(373183/1000000)⟩, ⟨areaIndex (4,5,7),true,(359607/1000000)⟩, ⟨areaIndex (3,5,7),true,(188773/500000)⟩,
   ⟨areaIndex (2,5,8),true,(337631/1000000)⟩, ⟨areaIndex (4,5,7),false,(645923/1000000)⟩, ⟨areaIndex (1,3,9),true,(22173/62500)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[572, 1, 611, 55, 572],⟨areaIndex (0,4,7),false,(291189/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,9, true⟩,[573, 1, 14, 616, 573],⟨areaIndex (0,8,9),false,(315051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[0, 22, 613, 58, 630, 40, 608],⟨areaIndex (1,2,7),true,(64033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[574, 36, 606, 0, 28, 19, 620],⟨areaIndex (0,7,8),true,(31029/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,4, true⟩,[572, 6, 23, 607, 22, 623, 48],⟨areaIndex (0,4,7),true,(22661/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[573, 7, 24, 608, 630, 20, 45],⟨areaIndex (0,5,7),true,(81237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[574, 8, 25, 609, 607, 591, 6],⟨areaIndex (4,7,8),true,(101459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[574, 35, 57, 608, 610, 10, 15],⟨areaIndex (3,7,8),true,(5317/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[536, 591, 17, 54, 38, 23],⟨areaIndex (0,5,8),true,(35423/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,5, false⟩,[537, 592, 18, 55, 51, 596],⟨areaIndex (4,5,8),true,(106527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[575, 17, 603, 37, 638, 28, 635],⟨areaIndex (0,1,7),true,(125171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[576, 18, 604, 38, 539, 598],⟨areaIndex (3,5,7),false,(32737/50000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(32737/50000)⟩, ⟨areaIndex (0,1,7),true,(125171/1000000)⟩, ⟨areaIndex (4,5,8),true,(106527/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(35423/250000)⟩, ⟨areaIndex (3,7,8),true,(5317/40000)⟩, ⟨areaIndex (4,7,8),true,(101459/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(81237/500000)⟩, ⟨areaIndex (0,4,7),true,(22661/62500)⟩, ⟨areaIndex (0,7,8),true,(31029/200000)⟩,
   ⟨areaIndex (1,2,7),true,(64033/500000)⟩, ⟨areaIndex (0,8,9),false,(315051/500000)⟩, ⟨areaIndex (0,4,7),false,(291189/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 38, 602, 605, 55, 58],⟨areaIndex (2,3,7),true,(15213/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[23, 39, 6, 3, 612, 56, 0],⟨areaIndex (2,3,8),true,(689/3125)⟩⟩,
   .regular ⟨.polynomial 36,[604, 7],⟨areaIndex (0,2,4),true,(701309/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 35],⟨areaIndex (0,4,9),true,(356917/500000)⟩⟩,
   .regular ⟨.polynomial 38,[606, 8],⟨areaIndex (2,3,5),true,(29311/40000)⟩⟩, .regular ⟨.polynomial 39,[607, 10],⟨areaIndex (2,4,5),true,(701309/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[635, 9, 601],⟨areaIndex (0,3,5),true,(81923/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 630, 597],⟨areaIndex (0,5,9),true,(174237/500000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 44, 47],⟨areaIndex (1,2,4),true,(51699/125000)⟩⟩, .regular ⟨.polynomial 46,[604, 13, 47],⟨areaIndex (3,5,7),true,(94389/250000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 633, 57, 17, 594],⟨areaIndex (0,2,7),true,(57041/500000)⟩⟩, .regular ⟨.polynomial 5,[651, 57, 8, 629, 593],⟨areaIndex (0,2,9),true,(48523/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(48523/500000)⟩, ⟨areaIndex (0,2,7),true,(57041/500000)⟩, ⟨areaIndex (3,5,7),true,(94389/250000)⟩,
   ⟨areaIndex (1,2,4),true,(51699/125000)⟩, ⟨areaIndex (0,5,9),true,(174237/500000)⟩, ⟨areaIndex (0,3,5),true,(81923/250000)⟩,
   ⟨areaIndex (2,4,5),true,(701309/1000000)⟩, ⟨areaIndex (2,3,5),true,(29311/40000)⟩, ⟨areaIndex (0,4,9),true,(356917/500000)⟩,
   ⟨areaIndex (0,2,4),true,(701309/1000000)⟩, ⟨areaIndex (2,3,8),true,(689/3125)⟩, ⟨areaIndex (2,3,7),true,(15213/100000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 6,[623, 615, 621, 6, 552],⟨areaIndex (2,4,9),true,(108337/1000000)⟩⟩, .regular ⟨.polynomial 48,[8, 615, 11, 618, 30],⟨areaIndex (2,3,7),true,(19017/125000)⟩⟩,
   .regular ⟨.polynomial 50,[641, 27, 10, 19, 25],⟨areaIndex (4,8,9),true,(78529/500000)⟩⟩, .regular ⟨.polynomial 51,[652, 10, 8, 33, 596],⟨areaIndex (0,2,5),true,(192327/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 611, 9, 37, 556],⟨areaIndex (0,5,8),true,(141703/1000000)⟩⟩, .regular ⟨.polynomial 53,[35, 7, 633, 622, 557],⟨areaIndex (1,5,7),true,(217487/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[23, 6, 620, 14, 52, 641, 28],⟨areaIndex (2,4,7),true,(142681/1000000)⟩⟩, .regular ⟨.polynomial 14,[624, 54, 621, 635, 40, 634, 602],⟨areaIndex (5,7,8),true,(75823/500000)⟩⟩,
   .regular ⟨.polynomial 54,[50, 41, 633, 4, 647, 38, 597],⟨areaIndex (0,1,8),true,(212073/1000000)⟩⟩, .regular ⟨.polynomial 61,[2, 616, 26, 16, 623, 620, 21],⟨areaIndex (2,4,8),true,(147027/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[662, 37, 19, 637, 52, 8, 604],⟨areaIndex (0,3,7),true,(177211/1000000)⟩⟩, .regular ⟨.polynomial 57,[663, 36, 14, 646, 53, 624, 611],⟨areaIndex (1,7,9),true,(53607/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(53607/500000)⟩, ⟨areaIndex (0,3,7),true,(177211/1000000)⟩, ⟨areaIndex (2,4,8),true,(147027/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(212073/1000000)⟩, ⟨areaIndex (5,7,8),true,(75823/500000)⟩, ⟨areaIndex (2,4,7),true,(142681/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(217487/1000000)⟩, ⟨areaIndex (0,5,8),true,(141703/1000000)⟩, ⟨areaIndex (0,2,5),true,(192327/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(78529/500000)⟩, ⟨areaIndex (2,3,7),true,(19017/125000)⟩, ⟨areaIndex (2,4,9),true,(108337/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 63,[612, 651, 2],⟨areaIndex (0,2,8),false,(12831/20000)⟩⟩, .regular ⟨.polynomial 24,[2, 648, 39],⟨areaIndex (0,3,9),true,(424843/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[35, 641, 12],⟨areaIndex (1,2,3),true,(186601/500000)⟩⟩, .regular ⟨.polynomial 59,[642, 3, 41],⟨areaIndex (1,3,9),true,(177423/500000)⟩⟩,
   .regular ⟨.polynomial 30,[633, 630, 8],⟨areaIndex (2,5,8),true,(168823/500000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (1,2,5),true,(186601/500000)⟩⟩,
   .regular ⟨.polynomial 64,[24],⟨areaIndex (2,3,4),false,(298691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[620, 644, 658, 10, 5, 3, 627],⟨areaIndex (3,8,9),true,(84597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[7, 634, 40, 21, 6, 641, 0],⟨areaIndex (3,7,9),true,(154653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,4,9, true⟩,[8, 635, 41, 22, 29, 20, 18],⟨areaIndex (4,7,9),true,(102387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[620, 629, 17, 663, 35, 649, 16],⟨areaIndex (1,7,8),true,(109553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,4,9, true⟩,[46, 40, 43, 662, 31, 1],⟨areaIndex (4,8,9),true,(7853/50000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(7853/50000)⟩, ⟨areaIndex (1,7,8),true,(109553/1000000)⟩, ⟨areaIndex (4,7,9),true,(102387/500000)⟩,
   ⟨areaIndex (3,7,9),true,(154653/1000000)⟩, ⟨areaIndex (3,8,9),true,(84597/500000)⟩, ⟨areaIndex (2,3,4),false,(298691/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(186601/500000)⟩, ⟨areaIndex (2,5,8),true,(168823/500000)⟩, ⟨areaIndex (1,3,9),true,(177423/500000)⟩,
   ⟨areaIndex (1,2,3),true,(186601/500000)⟩, ⟨areaIndex (0,3,9),true,(424843/1000000)⟩, ⟨areaIndex (0,2,8),false,(12831/20000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[616, 3, 12, 651, 649, 633, 0],⟨areaIndex (4,7,8),true,(101463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[577, 632, 8, 35, 7, 653],⟨areaIndex (1,5,8),true,(131941/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(131941/500000)⟩, ⟨areaIndex (4,7,8),true,(101463/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(356917/500000)⟩, ⟨areaIndex (0,5,9),true,(174237/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(131941/500000)⟩, ⟨areaIndex (1,7,8),true,(109553/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(298691/1000000)⟩, ⟨areaIndex (2,4,7),true,(142681/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(101463/1000000)⟩]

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
  have hsub : exported.all (state51.contains) = true := by decide +kernel
  intro e he
  exact hb52 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmppStage0
