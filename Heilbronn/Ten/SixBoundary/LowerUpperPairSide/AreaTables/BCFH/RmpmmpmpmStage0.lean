module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmpmStage0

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
   Bracket.fact (5,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(411279987123/500000000000)⟩, ⟨areaIndex (3,5,9),false,(405637761/500000000)⟩, ⟨areaIndex (2,5,8),false,(68890606503/100000000000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(236450551/250000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,4),false,(144927010091/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(5061973433/20000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,5),true,(2186062027/20000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(50400697607/125000000000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (411279987123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (405637761/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (68890606503/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (5061973433/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (2186062027/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (3,5,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (3,5,9) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,4,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,3,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 2 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 0 4 2 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 1 3 2 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 1 4 2 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 0 5 7 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 2 7 3 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 8 0 4 7 9

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 2 8 3 5 7 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 3 5 2 4 7 8

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .six 3 5 4 7 8 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 0 1 2 4

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 1 4 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 0 2 4 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 9 1 2 7 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 9 1 3 4 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 9 2 3 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 9 2 3 7 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 2 4 7 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 7 8 2 4 5 9

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 7 8 3 4 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 7 9 1 2 3 5

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,2,3,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,2,4,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,7,9)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (3,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,7,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (4,5,7,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (5,7,8,9)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms54 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms55 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause55 : Clause := [(terms55.index facts).getD []]

theorem clause55_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause55).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms55 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms55,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms56 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (1,2,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,3,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,5,8) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (5,8,9) 7

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,2,3,5,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨8,1,2,3,4⟩

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .six 2 8 4 5 7 9

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .six 4 7 3 5 8 9

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 7 8 2 3 5 9

def clause76 : Clause := [(relation76.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hbox hs,
   clause50_holds S hbox hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   clause54_holds S hs,
   clause55_holds S hs,
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 56, 35],⟨areaIndex (0,2,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 57, 18],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 23, 18],⟨areaIndex (3,5,7),false,(156319/250000)⟩⟩, .regular ⟨.polynomial 3,[4, 27, 18],⟨areaIndex (3,8,9),false,(109819/250000)⟩⟩,
   .regular ⟨.polynomial 3,[5, 28, 24],⟨areaIndex (5,8,9),false,(156319/250000)⟩⟩, .regular ⟨.polynomial 4,[74, 63, 72, 69, 18],⟨areaIndex (0,2,5),true,(101003/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[70, 58, 68, 63, 16],⟨areaIndex (0,2,7),true,(25703/250000)⟩⟩, .regular ⟨.polynomial 6,[76, 41, 71, 53, 15],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 7,[72, 40, 1, 43, 7],⟨areaIndex (2,4,7),true,(21307/200000)⟩⟩, .regular ⟨.polynomial 8,[73, 51, 65, 58, 22],⟨areaIndex (2,4,8),true,(999/8000)⟩⟩,
   .regular ⟨.polynomial 9,[67, 44, 65, 1, 22],⟨areaIndex (4,7,9),true,(113299/1000000)⟩⟩, .regular ⟨.polynomial 10,[78, 34, 71, 52, 18],⟨areaIndex (0,5,9),true,(68249/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(68249/500000)⟩, ⟨areaIndex (4,7,9),true,(113299/1000000)⟩, ⟨areaIndex (2,4,8),true,(999/8000)⟩,
   ⟨areaIndex (2,4,7),true,(21307/200000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,7),true,(25703/250000)⟩,
   ⟨areaIndex (0,2,5),true,(101003/1000000)⟩, ⟨areaIndex (5,8,9),false,(156319/250000)⟩, ⟨areaIndex (3,8,9),false,(109819/250000)⟩,
   ⟨areaIndex (3,5,7),false,(156319/250000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,2,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[56, 28, 53, 37, 13],⟨areaIndex (1,5,7),true,(39129/250000)⟩⟩, .regular ⟨.polynomial 12,[57, 28, 54, 37, 14],⟨areaIndex (1,5,8),true,(237439/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[43, 29, 38, 33, 15],⟨areaIndex (4,5,8),true,(111539/1000000)⟩⟩, .regular ⟨.polynomial 14,[74, 30, 66, 39, 11],⟨areaIndex (0,5,8),true,(23627/200000)⟩⟩,
   .regular ⟨.polynomial 15,[71, 32, 4, 5, 16],⟨areaIndex (0,7,9),true,(19453/200000)⟩⟩, .regular ⟨.polynomial 16,[63, 40, 58, 54, 23],⟨areaIndex (2,5,9),true,(31281/250000)⟩⟩,
   .regular ⟨.polynomial 17,[55, 37, 0, 44, 19],⟨areaIndex (2,4,9),true,(93899/1000000)⟩⟩, .regular ⟨.polynomial 18,[64, 82, 46, 88, 61, 84, 31],⟨areaIndex (1,3,8),true,(103927/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[36, 84, 51, 78, 2, 77, 30],⟨areaIndex (2,5,7),true,(61411/500000)⟩⟩, .regular ⟨.polynomial 20,[39, 13, 53, 76, 11, 4, 19],⟨areaIndex (2,4,7),true,(61559/500000)⟩⟩,
   .regular ⟨.polynomial 21,[1, 2, 54, 66, 55, 65, 31],⟨areaIndex (5,7,8),true,(27399/200000)⟩⟩, .regular ⟨.polynomial 22,[39, 73, 54, 67, 5, 66, 29],⟨areaIndex (2,5,7),true,(133459/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(133459/1000000)⟩, ⟨areaIndex (5,7,8),true,(27399/200000)⟩, ⟨areaIndex (2,4,7),true,(61559/500000)⟩,
   ⟨areaIndex (2,5,7),true,(61411/500000)⟩, ⟨areaIndex (1,3,8),true,(103927/1000000)⟩, ⟨areaIndex (2,4,9),true,(93899/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(31281/250000)⟩, ⟨areaIndex (0,7,9),true,(19453/200000)⟩, ⟨areaIndex (0,5,8),true,(23627/200000)⟩,
   ⟨areaIndex (4,5,8),true,(111539/1000000)⟩, ⟨areaIndex (1,5,8),true,(237439/1000000)⟩, ⟨areaIndex (1,5,7),true,(39129/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[62, 66, 48, 73, 57, 69, 29],⟨areaIndex (2,3,8),true,(6169/40000)⟩⟩, .regular ⟨.polynomial 24,[79, 6, 41, 89, 13, 3, 28],⟨areaIndex (0,7,9),true,(5109/50000)⟩⟩,
   .regular ⟨.polynomial 25,[55, 57, 49, 4, 52, 2, 26],⟨areaIndex (2,3,7),true,(129479/1000000)⟩⟩, .regular ⟨.polynomial 26,[84, 57, 1, 17, 82, 59, 26],⟨areaIndex (4,7,9),true,(37109/250000)⟩⟩,
   .regular ⟨.polynomial 27,[53, 58, 44, 3, 51, 60, 30],⟨areaIndex (3,7,9),true,(152171/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 53, 47, 67, 61, 58, 26],⟨areaIndex (2,4,8),true,(27073/200000)⟩⟩,
   .regular ⟨.polynomial 29,[48, 53, 44, 59, 2, 54, 27],⟨areaIndex (4,8,9),true,(139131/1000000)⟩⟩, .regular ⟨.polynomial 30,[100, 59, 95, 74, 99, 4, 39],⟨areaIndex (0,3,7),true,(35223/250000)⟩⟩,
   .regular ⟨.polynomial 31,[100, 47, 74, 20, 88, 73, 32],⟨areaIndex (0,1,8),true,(138681/1000000)⟩⟩, .regular ⟨.polynomial 32,[97, 49, 11, 21, 90, 15, 33],⟨areaIndex (0,2,7),true,(28267/200000)⟩⟩,
   .regular ⟨.polynomial 33,[66, 75, 74, 16, 81, 50, 29],⟨areaIndex (1,2,7),true,(97751/1000000)⟩⟩, .regular ⟨.polynomial 34,[80, 51, 63, 76, 78, 54, 36],⟨areaIndex (1,4,7),true,(127253/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(127253/1000000)⟩, ⟨areaIndex (1,2,7),true,(97751/1000000)⟩, ⟨areaIndex (0,2,7),true,(28267/200000)⟩,
   ⟨areaIndex (0,1,8),true,(138681/1000000)⟩, ⟨areaIndex (0,3,7),true,(35223/250000)⟩, ⟨areaIndex (4,8,9),true,(139131/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(27073/200000)⟩, ⟨areaIndex (3,7,9),true,(152171/1000000)⟩, ⟨areaIndex (4,7,9),true,(37109/250000)⟩,
   ⟨areaIndex (2,3,7),true,(129479/1000000)⟩, ⟨areaIndex (0,7,9),true,(5109/50000)⟩, ⟨areaIndex (2,3,8),true,(6169/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[75, 51, 63, 18, 6, 59, 36],⟨areaIndex (2,3,8),true,(84261/500000)⟩⟩, .regular ⟨.polynomial 36,[59, 19, 69, 60, 0, 53, 32],⟨areaIndex (2,3,7),true,(9181/62500)⟩⟩,
   .regular ⟨.polynomial 37,[56, 20, 70, 57, 8, 54, 33],⟨areaIndex (2,4,7),true,(28393/200000)⟩⟩, .regular ⟨.polynomial 38,[58, 71, 21, 57, 20, 16, 42],⟨areaIndex (7,8,9),true,(101003/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[69, 0, 63, 58, 66, 17, 40],⟨areaIndex (3,7,8),true,(105373/1000000)⟩⟩, .regular ⟨.polynomial 40,[91, 57, 85, 72, 89, 12, 45],⟨areaIndex (1,7,9),true,(104613/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 16, 13],⟨areaIndex (0,3,9),true,(395243/1000000)⟩⟩, .regular ⟨.polynomial 42,[8, 86, 5],⟨areaIndex (1,2,3),true,(337647/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 8, 5],⟨areaIndex (1,2,4),true,(366969/1000000)⟩⟩, .regular ⟨.polynomial 44,[88, 3, 16],⟨areaIndex (1,3,9),true,(43723/125000)⟩⟩,
   .regular ⟨.polynomial 45,[70, 5, 23],⟨areaIndex (3,5,7),true,(41921/125000)⟩⟩, .regular ⟨.polynomial 46,[48, 18, 63],⟨areaIndex (3,5,7),false,(113221/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(113221/200000)⟩, ⟨areaIndex (3,5,7),true,(41921/125000)⟩, ⟨areaIndex (1,3,9),true,(43723/125000)⟩,
   ⟨areaIndex (1,2,4),true,(366969/1000000)⟩, ⟨areaIndex (1,2,3),true,(337647/1000000)⟩, ⟨areaIndex (0,3,9),true,(395243/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(104613/1000000)⟩, ⟨areaIndex (3,7,8),true,(105373/1000000)⟩, ⟨areaIndex (7,8,9),true,(101003/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(28393/200000)⟩, ⟨areaIndex (2,3,7),true,(9181/62500)⟩, ⟨areaIndex (2,3,8),true,(84261/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[33, 66, 25],⟨areaIndex (4,5,7),true,(170767/500000)⟩⟩, .regular ⟨.polynomial 48,[26, 65, 9],⟨areaIndex (5,8,9),true,(165499/500000)⟩⟩,
   .regular ⟨.polynomial 49,[69],⟨areaIndex (3,4,9),false,(186137/1000000)⟩⟩, .regular ⟨.polynomial 49,[77],⟨areaIndex (4,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[81],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 50,[76],⟨areaIndex (3,4,5),false,(186137/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[10],⟨areaIndex (1,2,5),true,(337647/1000000)⟩⟩, .regular ⟨.polynomial 52,[84],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[69, 98, 112, 23, 125, 68],⟨areaIndex (0,2,8),false,(321679/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[70, 99, 113, 24, 51, 2, 60],⟨areaIndex (2,5,8),false,(598997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[71, 100, 114, 25, 15, 12, 84],⟨areaIndex (3,8,9),true,(32949/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[2, 91, 112, 25, 120, 98, 86],⟨areaIndex (3,4,7),true,(61781/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(61781/500000)⟩, ⟨areaIndex (3,8,9),true,(32949/200000)⟩, ⟨areaIndex (2,5,8),false,(598997/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(321679/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(337647/1000000)⟩,
   ⟨areaIndex (3,4,5),false,(186137/1000000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(186137/1000000)⟩, ⟨areaIndex (5,8,9),true,(165499/500000)⟩, ⟨areaIndex (4,5,7),true,(170767/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[3, 92, 113, 26, 17, 97, 1],⟨areaIndex (3,7,9),true,(152451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[72, 85, 45, 120, 127, 104, 48],⟨areaIndex (1,7,8),true,(99711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[68, 1, 20, 105, 104, 89, 31],⟨areaIndex (4,7,8),true,(49547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[68, 48, 49, 105, 19, 102, 101],⟨areaIndex (2,3,8),true,(103439/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[69, 49, 50, 106, 107, 4, 17],⟨areaIndex (3,7,8),true,(126799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[70, 50, 51, 107, 19, 91, 88],⟨areaIndex (3,8,9),true,(18889/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 43, 98, 42, 104, 2],⟨areaIndex (2,3,7),true,(153843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 44, 99, 43, 104, 90, 1],⟨areaIndex (3,7,9),true,(8307/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 45, 100, 44, 49, 87, 37],⟨areaIndex (4,7,9),true,(49287/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[21, 46, 4, 93, 106, 51, 100],⟨areaIndex (2,8,9),true,(20039/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,9, true⟩,[22, 47, 5, 94, 93, 2],⟨areaIndex (3,8,9),true,(94781/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,4,5, true⟩,[18, 87, 3, 24, 17, 19],⟨areaIndex (4,5,7),false,(101691/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(101691/200000)⟩, ⟨areaIndex (3,8,9),true,(94781/500000)⟩, ⟨areaIndex (2,8,9),true,(20039/200000)⟩,
   ⟨areaIndex (4,7,9),true,(49287/250000)⟩, ⟨areaIndex (3,7,9),true,(8307/40000)⟩, ⟨areaIndex (2,3,7),true,(153843/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(18889/100000)⟩, ⟨areaIndex (3,7,8),true,(126799/1000000)⟩, ⟨areaIndex (2,3,8),true,(103439/500000)⟩,
   ⟨areaIndex (4,7,8),true,(49547/500000)⟩, ⟨areaIndex (1,7,8),true,(99711/1000000)⟩, ⟨areaIndex (3,7,9),true,(152451/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[19, 22, 1, 96, 16, 109],⟨areaIndex (2,3,8),false,(407449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[20, 23, 2, 97, 19, 22],⟨areaIndex (3,4,8),false,(21573/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, false⟩,[21, 24, 3, 98, 103, 93],⟨areaIndex (4,5,8),true,(121103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 52, 12, 0, 114, 113, 8],⟨areaIndex (2,3,8),true,(119517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, false⟩,[4, 53, 13, 1, 112, 37],⟨areaIndex (2,4,8),true,(42267/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[5, 54, 14, 2, 103, 100, 9],⟨areaIndex (3,8,9),true,(237443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[26, 94, 9, 29, 33, 23, 124],⟨areaIndex (1,2,7),true,(46661/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[27, 95, 10, 30, 115, 61],⟨areaIndex (2,5,7),true,(68143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[28, 96, 11, 31, 28],⟨areaIndex (4,5,7),false,(496989/1000000)⟩⟩, .regular ⟨.polynomial 53,[113, 16],⟨areaIndex (2,3,5),true,(726649/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[114, 19],⟨areaIndex (2,4,5),true,(10921/15625)⟩⟩, .regular ⟨.polynomial 55,[18, 43],⟨areaIndex (3,5,9),true,(183663/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(183663/250000)⟩, ⟨areaIndex (2,4,5),true,(10921/15625)⟩, ⟨areaIndex (2,3,5),true,(726649/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(496989/1000000)⟩, ⟨areaIndex (2,5,7),true,(68143/500000)⟩, ⟨areaIndex (1,2,7),true,(46661/250000)⟩,
   ⟨areaIndex (3,8,9),true,(237443/1000000)⟩, ⟨areaIndex (2,4,8),true,(42267/250000)⟩, ⟨areaIndex (2,3,8),true,(119517/500000)⟩,
   ⟨areaIndex (4,5,8),true,(121103/1000000)⟩, ⟨areaIndex (3,4,8),false,(21573/200000)⟩, ⟨areaIndex (2,3,8),false,(407449/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[21, 44],⟨areaIndex (4,5,9),true,(706947/1000000)⟩⟩, .regular ⟨.polynomial 57,[6, 23, 117],⟨areaIndex (1,2,8),true,(75871/200000)⟩⟩,
   .regular ⟨.polynomial 58,[30, 10, 110],⟨areaIndex (2,5,8),false,(287483/500000)⟩⟩, .regular ⟨.polynomial 59,[7, 119, 64],⟨areaIndex (2,5,8),true,(366281/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[112, 23, 65],⟨areaIndex (3,5,7),true,(178397/500000)⟩⟩, .regular ⟨.polynomial 2,[36, 0, 105],⟨areaIndex (3,7,9),false,(337343/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 114, 12],⟨areaIndex (5,8,9),false,(228347/500000)⟩⟩, .regular ⟨.polynomial 61,[16, 28, 68],⟨areaIndex (4,5,7),true,(44649/125000)⟩⟩,
   .regular ⟨.polynomial 62,[1, 108, 52],⟨areaIndex (5,7,8),false,(262691/1000000)⟩⟩, .regular ⟨.polynomial 63,[38, 130, 139, 11, 102],⟨areaIndex (2,5,9),true,(142621/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[11, 126, 17, 14, 7],⟨areaIndex (2,4,7),true,(153127/1000000)⟩⟩, .regular ⟨.polynomial 65,[107, 21, 151, 134, 156],⟨areaIndex (2,4,8),false,(60271/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(60271/200000)⟩, ⟨areaIndex (2,4,7),true,(153127/1000000)⟩, ⟨areaIndex (2,5,9),true,(142621/1000000)⟩,
   ⟨areaIndex (5,7,8),false,(262691/1000000)⟩, ⟨areaIndex (4,5,7),true,(44649/125000)⟩, ⟨areaIndex (5,8,9),false,(228347/500000)⟩,
   ⟨areaIndex (3,7,9),false,(337343/1000000)⟩, ⟨areaIndex (3,5,7),true,(178397/500000)⟩, ⟨areaIndex (2,5,8),true,(366281/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(287483/500000)⟩, ⟨areaIndex (1,2,8),true,(75871/200000)⟩, ⟨areaIndex (4,5,9),true,(706947/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 66,[13, 33, 1, 21, 15],⟨areaIndex (2,4,8),true,(88337/500000)⟩⟩, .regular ⟨.polynomial 67,[42, 13, 141, 3, 41],⟨areaIndex (1,5,9),true,(368787/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 114, 4, 9, 45],⟨areaIndex (2,5,7),true,(301/2000)⟩⟩, .regular ⟨.polynomial 69,[0, 34, 131, 10, 6],⟨areaIndex (2,3,7),true,(2487/12500)⟩⟩,
   .regular ⟨.polynomial 70,[0, 116, 131, 11, 10],⟨areaIndex (2,5,7),true,(38303/250000)⟩⟩, .regular ⟨.polynomial 71,[15, 128, 143, 25, 5],⟨areaIndex (1,3,8),true,(95419/500000)⟩⟩,
   .regular ⟨.polynomial 72,[5, 126, 14, 129, 29],⟨areaIndex (4,5,8),true,(123929/1000000)⟩⟩, .regular ⟨.polynomial 73,[15, 40, 135, 0, 10],⟨areaIndex (2,4,8),true,(36409/200000)⟩⟩,
   .regular ⟨.polynomial 16,[150, 20, 6, 141, 110],⟨areaIndex (2,5,9),true,(145779/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 3, 137, 149, 17, 148, 114],⟨areaIndex (5,7,8),true,(17243/100000)⟩⟩,
   .regular ⟨.polynomial 74,[14, 36, 122, 2, 21, 138, 19],⟨areaIndex (4,7,9),true,(103019/500000)⟩⟩, .regular ⟨.polynomial 75,[131, 0, 57, 47, 23, 44, 26],⟨areaIndex (3,8,9),true,(267329/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(267329/1000000)⟩, ⟨areaIndex (4,7,9),true,(103019/500000)⟩, ⟨areaIndex (5,7,8),true,(17243/100000)⟩,
   ⟨areaIndex (2,5,9),true,(145779/1000000)⟩, ⟨areaIndex (2,4,8),true,(36409/200000)⟩, ⟨areaIndex (4,5,8),true,(123929/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(95419/500000)⟩, ⟨areaIndex (2,5,7),true,(38303/250000)⟩, ⟨areaIndex (2,3,7),true,(2487/12500)⟩,
   ⟨areaIndex (2,5,7),true,(301/2000)⟩, ⟨areaIndex (1,5,9),true,(368787/1000000)⟩, ⟨areaIndex (2,4,8),true,(88337/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 76,[24, 140, 3, 43, 145, 2, 52],⟨areaIndex (7,8,9),true,(28347/250000)⟩⟩, .regular ⟨.polynomial 48,[3, 125, 0],⟨areaIndex (5,8,9),true,(189409/500000)⟩⟩,
   .regular ⟨.polynomial 49,[25],⟨areaIndex (3,4,9),false,(17319/100000)⟩⟩, .regular ⟨.polynomial 50,[27],⟨areaIndex (3,4,5),false,(29097/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[59, 2, 4, 136, 0, 1],⟨areaIndex (3,4,8),false,(5027/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(5027/62500)⟩, ⟨areaIndex (3,4,5),false,(29097/200000)⟩, ⟨areaIndex (3,4,9),false,(17319/100000)⟩,
   ⟨areaIndex (5,8,9),true,(189409/500000)⟩, ⟨areaIndex (7,8,9),true,(28347/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  exact false_of_endpoints (l := 140) (u := 0)
    (index := areaIndex (3,4,8)) (low := (93/1000))
    (high := (5027/62500)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmpmpmStage0
