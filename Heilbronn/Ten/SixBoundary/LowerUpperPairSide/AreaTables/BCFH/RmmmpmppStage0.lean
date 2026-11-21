module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rmmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(7689/10000)), ((21139/200000),(201211/500000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(907/1000)), ((596763/1000000),(881577/1000000)), ((658597/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((169177/500000),(73757/100000)), ((131971/1000000),(268427/500000)), ((340423/1000000),(184393/250000)), ((185849/500000),(777767/1000000)), ((188147/250000),(1)), ((119863/1000000),(586871/1000000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(753459898573/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(604951568221/1000000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(944501041/1000000000)⟩, ⟨areaIndex (2,3,4),false,(403237/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,9),false,(227671322611/500000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(660271827873/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(8906457837/10000000000)⟩, ⟨areaIndex (0,1,4),false,(1541688559/2000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (0,1,2),false,(2982878349/5000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(658597/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩,
   ⟨areaIndex (1,2,8),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(127992399577/1000000000000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(1093542163/10000000000)⟩, ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (753459898573/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (604951568221/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (944501041/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (403237/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (227671322611/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (787137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (660271827873/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8906457837/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1541688559/2000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (658597/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (127992399577/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (1093542163/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 1 2 4 5 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 2 1 3 4 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 2 1 3 7 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 3 1 2 4 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 3 2 5 7 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 4 0 2 3 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 1 7 0 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 7 0 2 4 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 8 0 2 3 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 9 0 2 7 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 5 0 1 4 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 0 3 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 2 5 1 3 4 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 3 8 0 2 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 7 9 1 2 3 5

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,1,3,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,2,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (1,2,3,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,9)

def clause33 : Clause := [(relation33.index facts true).getD []]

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

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

def relation40 : Relation := .fan (0,1,3) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,3,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,2,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 0 1 2 3 5 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 1 3 0 2 7 8

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 1 8 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 9 2 5 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 0 1 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 5 1 3 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 2 5 1 3 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 5 1 3 7 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,2,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .affine (1,2,7,9)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (3,5,7,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def terms62 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (1,2,9) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,4,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (2,5,9) 7

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .fan (3,5,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,2,3,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,1,2,3,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 3 1 2 5 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 1 7 2 3 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 1 7 2 3 4 9

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 2 5 1 3 8 9

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 4 8 0 2 3 9

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .six 4 8 1 2 3 5

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (0,1,2,3)

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .affine (0,1,4,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (0,4,8,9)

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .affine (2,4,5,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (0,3,7) 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .fan (1,3,5) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (2,3,5) 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (2,5,8) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (4,5,7) 8

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨1,0,2,3,7⟩

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨1,2,3,7,9⟩

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .plucker ⟨1,2,7,8,9⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨3,1,2,4,8⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨7,0,1,3,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .plucker ⟨7,1,2,4,9⟩

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .plucker ⟨7,1,2,5,8⟩

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨7,1,3,5,8⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,1,3,8,9⟩

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .plucker ⟨7,2,5,8,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨7,3,4,5,9⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨7,3,5,8,9⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .plucker ⟨8,1,3,4,7⟩

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause110 : Clause := [(relation110.index facts false).getD []]

def relation111 : Relation := .plucker ⟨9,0,2,3,7⟩

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .plucker ⟨9,2,3,4,7⟩

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .plucker ⟨9,3,4,7,8⟩

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .six 0 1 3 5 7 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .six 0 3 1 2 7 9

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .six 0 3 1 4 7 8

def clause116 : Clause := [(relation116.index facts false).getD []]

def relation117 : Relation := .six 0 9 3 4 7 8

def clause117 : Clause := [(relation117.index facts false).getD []]

def relation118 : Relation := .six 1 2 3 5 7 8

def clause118 : Clause := [(relation118.index facts true).getD []]

def relation119 : Relation := .six 1 4 3 5 7 8

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .six 1 5 0 2 4 9

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 3 8 1 2 5 9

def clause121 : Clause := [(relation121.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   clause62_holds S hs,
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[57, 45, 54, 51, 14],⟨areaIndex (0,2,5),true,(94949/1000000)⟩⟩, .regular ⟨.polynomial 1,[52, 48, 50, 49, 14],⟨areaIndex (0,4,8),true,(53361/500000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 37, 58, 40, 11],⟨areaIndex (0,1,9),true,(997/8000)⟩⟩, .regular ⟨.polynomial 3,[60, 33, 55, 41, 12],⟨areaIndex (0,2,9),true,(145731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 31, 55, 42, 15],⟨areaIndex (1,2,4),true,(306351/1000000)⟩⟩, .regular ⟨.polynomial 5,[57, 33, 54, 37, 17],⟨areaIndex (2,3,8),true,(11069/100000)⟩⟩,
   .regular ⟨.polynomial 6,[57, 36, 2, 38, 19],⟨areaIndex (2,4,9),true,(5561/50000)⟩⟩, .regular ⟨.polynomial 7,[38, 31, 1, 33, 8],⟨areaIndex (2,3,7),true,(61853/500000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 28, 38, 30, 12],⟨areaIndex (3,5,9),true,(45377/250000)⟩⟩, .regular ⟨.polynomial 9,[60, 43, 7, 4, 23],⟨areaIndex (2,4,8),true,(63071/500000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 0, 8, 39, 22],⟨areaIndex (4,5,8),true,(97321/1000000)⟩⟩, .regular ⟨.polynomial 11,[52, 30, 47, 36, 14],⟨areaIndex (1,5,8),true,(51787/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(51787/250000)⟩, ⟨areaIndex (4,5,8),true,(97321/1000000)⟩, ⟨areaIndex (2,4,8),true,(63071/500000)⟩,
   ⟨areaIndex (3,5,9),true,(45377/250000)⟩, ⟨areaIndex (2,3,7),true,(61853/500000)⟩, ⟨areaIndex (2,4,9),true,(5561/50000)⟩,
   ⟨areaIndex (2,3,8),true,(11069/100000)⟩, ⟨areaIndex (1,2,4),true,(306351/1000000)⟩, ⟨areaIndex (0,2,9),true,(145731/500000)⟩,
   ⟨areaIndex (0,1,9),true,(997/8000)⟩, ⟨areaIndex (0,4,8),true,(53361/500000)⟩, ⟨areaIndex (0,2,5),true,(94949/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[9, 42, 58, 50, 23],⟨areaIndex (1,3,9),true,(27089/200000)⟩⟩, .regular ⟨.polynomial 13,[2, 70, 38, 68, 3, 67, 15],⟨areaIndex (0,1,8),true,(111871/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[51, 63, 35, 71, 48, 66, 26],⟨areaIndex (1,3,8),true,(134603/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 72, 48, 67, 2, 65, 26],⟨areaIndex (1,3,7),true,(129927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[11, 63, 50, 68, 55, 64, 31],⟨areaIndex (2,4,8),true,(149843/1000000)⟩⟩, .regular ⟨.polynomial 17,[49, 60, 39, 66, 46, 64, 20],⟨areaIndex (0,4,8),true,(53733/500000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 3, 42, 54, 43, 2, 27],⟨areaIndex (5,7,8),true,(79263/500000)⟩⟩, .regular ⟨.polynomial 19,[71, 53, 66, 14, 68, 56, 33],⟨areaIndex (2,3,8),true,(179679/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[72, 53, 50, 73, 66, 60, 31],⟨areaIndex (1,3,7),true,(150147/1000000)⟩⟩, .regular ⟨.polynomial 21,[72, 54, 14, 74, 65, 61, 32],⟨areaIndex (1,4,7),true,(152713/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[52, 8, 68, 61, 18, 7, 35],⟨areaIndex (1,8,9),true,(17891/125000)⟩⟩, .regular ⟨.polynomial 23,[73, 0, 47, 20, 72, 56, 30],⟨areaIndex (0,7,8),true,(111669/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(111669/1000000)⟩, ⟨areaIndex (1,8,9),true,(17891/125000)⟩, ⟨areaIndex (1,4,7),true,(152713/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(150147/1000000)⟩, ⟨areaIndex (2,3,8),true,(179679/1000000)⟩, ⟨areaIndex (5,7,8),true,(79263/500000)⟩,
   ⟨areaIndex (0,4,8),true,(53733/500000)⟩, ⟨areaIndex (2,4,8),true,(149843/1000000)⟩, ⟨areaIndex (1,3,7),true,(129927/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(134603/1000000)⟩, ⟨areaIndex (0,1,8),true,(111871/1000000)⟩, ⟨areaIndex (1,3,9),true,(27089/200000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[79, 49, 58, 23, 6, 65, 26],⟨areaIndex (0,1,8),true,(28479/250000)⟩⟩, .regular ⟨.polynomial 25,[73, 50, 46, 24, 72, 54, 28],⟨areaIndex (0,4,8),true,(54993/500000)⟩⟩,
   .regular ⟨.polynomial 26,[63, 51, 47, 67, 60, 57, 28],⟨areaIndex (1,3,8),true,(27659/200000)⟩⟩, .regular ⟨.polynomial 27,[56, 74, 72, 7, 26, 48, 39],⟨areaIndex (3,5,8),true,(102183/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[59, 61, 64, 51, 69, 46, 37],⟨areaIndex (5,7,9),true,(198407/1000000)⟩⟩, .regular ⟨.polynomial 29,[4, 76, 2],⟨areaIndex (0,1,3),true,(345211/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[80, 6, 54],⟨areaIndex (0,2,8),true,(297669/1000000)⟩⟩, .regular ⟨.polynomial 31,[71, 10, 23],⟨areaIndex (1,2,3),true,(366853/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[58, 56, 13],⟨areaIndex (2,5,8),true,(172263/500000)⟩⟩, .regular ⟨.polynomial 33,[59, 56, 4],⟨areaIndex (2,5,9),true,(384407/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (1,2,5),true,(366853/1000000)⟩⟩, .regular ⟨.polynomial 35,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(366853/1000000)⟩, ⟨areaIndex (2,5,9),true,(384407/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(172263/500000)⟩, ⟨areaIndex (1,2,3),true,(366853/1000000)⟩, ⟨areaIndex (0,2,8),true,(297669/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(345211/1000000)⟩, ⟨areaIndex (5,7,9),true,(198407/1000000)⟩, ⟨areaIndex (3,5,8),true,(102183/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27659/200000)⟩, ⟨areaIndex (0,4,8),true,(54993/500000)⟩, ⟨areaIndex (0,1,8),true,(28479/250000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[65],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[51, 71, 11, 12, 89, 5, 69],⟨areaIndex (2,3,8),true,(223311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,0,1, false⟩,[51, 0, 85, 7, 95, 8],⟨areaIndex (0,1,8),true,(62543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[52, 1, 86, 8, 52],⟨areaIndex (0,2,8),false,(114867/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[53, 2, 87, 9, 39, 4],⟨areaIndex (2,5,8),false,(22443/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[54, 3, 88, 10, 86, 70, 63],⟨areaIndex (4,5,8),true,(31151/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,0,4, false⟩,[54, 25, 16, 11, 54],⟨areaIndex (0,4,8),false,(86813/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[55, 26, 17, 12, 89, 73, 63],⟨areaIndex (3,8,9),true,(62307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, false⟩,[4, 68, 20, 94, 56, 1],⟨areaIndex (0,4,7),false,(666363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[5, 69, 21, 95, 97, 7],⟨areaIndex (2,3,7),true,(18567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[6, 70, 22, 96, 92, 76, 2],⟨areaIndex (3,7,9),true,(128237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,7, false⟩,[57, 3, 89, 94, 100, 26, 80],⟨areaIndex (1,7,8),true,(99751/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(99751/1000000)⟩, ⟨areaIndex (3,7,9),true,(128237/1000000)⟩, ⟨areaIndex (2,3,7),true,(18567/125000)⟩,
   ⟨areaIndex (0,4,7),false,(666363/1000000)⟩, ⟨areaIndex (3,8,9),true,(62307/500000)⟩, ⟨areaIndex (0,4,8),false,(86813/200000)⟩,
   ⟨areaIndex (4,5,8),true,(31151/200000)⟩, ⟨areaIndex (2,5,8),false,(22443/40000)⟩, ⟨areaIndex (0,2,8),false,(114867/200000)⟩,
   ⟨areaIndex (0,1,8),true,(62543/500000)⟩, ⟨areaIndex (2,3,8),true,(223311/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[3, 65, 24, 22, 94, 68, 1],⟨areaIndex (3,8,9),true,(62387/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[58, 3, 28, 89, 83, 32, 70],⟨areaIndex (4,7,8),true,(105297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[57, 73, 83, 90, 11, 19, 92],⟨areaIndex (0,7,8),true,(28271/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[58, 74, 84, 91, 88, 83, 71],⟨areaIndex (3,4,7),true,(56243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,5, false⟩,[59, 75, 85, 92, 88, 83, 43],⟨areaIndex (3,5,7),true,(383621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[58, 11, 41, 87, 32, 1, 0],⟨areaIndex (3,7,8),true,(73871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[18, 1, 80, 8, 111, 24, 108],⟨areaIndex (0,1,7),true,(5943/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 27, 22, 17, 112, 25, 109],⟨areaIndex (0,1,8),true,(94401/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[20, 28, 23, 18, 21, 92],⟨areaIndex (1,5,8),true,(291499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[59, 15, 24, 40, 69, 102],⟨areaIndex (0,4,8),false,(371401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[17, 39, 82, 84, 70, 103, 0],⟨areaIndex (0,4,7),false,(25419/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[18, 40, 83, 85, 24, 98],⟨areaIndex (1,2,7),true,(26763/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(26763/250000)⟩, ⟨areaIndex (0,4,7),false,(25419/40000)⟩, ⟨areaIndex (0,4,8),false,(371401/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(291499/1000000)⟩, ⟨areaIndex (0,1,8),true,(94401/500000)⟩, ⟨areaIndex (0,1,7),true,(5943/50000)⟩,
   ⟨areaIndex (3,7,8),true,(73871/500000)⟩, ⟨areaIndex (3,5,7),true,(383621/1000000)⟩, ⟨areaIndex (3,4,7),true,(56243/500000)⟩,
   ⟨areaIndex (0,7,8),true,(28271/200000)⟩, ⟨areaIndex (4,7,8),true,(105297/1000000)⟩, ⟨areaIndex (3,8,9),true,(62387/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[19, 41, 84, 86, 69, 96, 33],⟨areaIndex (1,3,7),false,(41481/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[20, 42, 85, 87, 92, 23],⟨areaIndex (2,3,7),true,(152047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[21, 43, 86, 88, 91, 45],⟨areaIndex (2,4,7),true,(139869/1000000)⟩⟩, .regular ⟨.polynomial 37,[87, 9],⟨areaIndex (0,2,3),true,(93449/125000)⟩⟩,
   .regular ⟨.polynomial 38,[88, 10],⟨areaIndex (2,3,5),true,(93449/125000)⟩⟩, .regular ⟨.polynomial 39,[89, 15],⟨areaIndex (2,4,5),true,(705147/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 113, 39],⟨areaIndex (0,1,3),true,(420097/1000000)⟩⟩, .regular ⟨.polynomial 41,[117, 16, 91],⟨areaIndex (0,2,8),true,(65471/200000)⟩⟩,
   .regular ⟨.polynomial 42,[115, 110, 19],⟨areaIndex (0,3,9),true,(155387/500000)⟩⟩, .regular ⟨.polynomial 43,[9, 48, 7],⟨areaIndex (1,2,3),true,(204623/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 48, 7],⟨areaIndex (1,2,4),true,(199817/500000)⟩⟩, .regular ⟨.polynomial 45,[11, 23, 95],⟨areaIndex (1,2,8),true,(299803/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(299803/1000000)⟩, ⟨areaIndex (1,2,4),true,(199817/500000)⟩, ⟨areaIndex (1,2,3),true,(204623/500000)⟩,
   ⟨areaIndex (0,3,9),true,(155387/500000)⟩, ⟨areaIndex (0,2,8),true,(65471/200000)⟩, ⟨areaIndex (0,1,3),true,(420097/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(705147/1000000)⟩, ⟨areaIndex (2,3,5),true,(93449/125000)⟩, ⟨areaIndex (0,2,3),true,(93449/125000)⟩,
   ⟨areaIndex (2,4,7),true,(139869/1000000)⟩, ⟨areaIndex (2,3,7),true,(152047/1000000)⟩, ⟨areaIndex (1,3,7),false,(41481/125000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[37, 96, 0, 98, 31],⟨areaIndex (1,2,7),true,(221/2000)⟩⟩, .regular ⟨.polynomial 47,[105, 39, 103, 7, 37],⟨areaIndex (2,4,9),true,(122493/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 98, 36, 100, 33],⟨areaIndex (2,3,7),true,(16093/100000)⟩⟩, .regular ⟨.polynomial 48,[8, 105, 6, 5, 88],⟨areaIndex (1,3,9),true,(23333/125000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 96, 106, 98, 39],⟨areaIndex (3,5,9),true,(127737/500000)⟩⟩, .regular ⟨.polynomial 49,[131, 11, 122, 42, 82],⟨areaIndex (0,2,5),true,(1767/15625)⟩⟩,
   .regular ⟨.polynomial 50,[43, 1, 114, 44, 42],⟨areaIndex (1,5,9),true,(382459/1000000)⟩⟩, .regular ⟨.polynomial 51,[51, 136, 46, 12, 41, 133, 43],⟨areaIndex (0,1,8),true,(192949/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[117, 12, 101, 137, 114, 16, 92],⟨areaIndex (1,3,8),true,(149197/1000000)⟩⟩, .regular ⟨.polynomial 16,[10, 128, 115, 17, 9, 129, 96],⟨areaIndex (2,4,8),true,(16917/100000)⟩⟩,
   .regular ⟨.polynomial 52,[132, 1, 106, 15, 14, 61, 91],⟨areaIndex (0,7,8),true,(147111/1000000)⟩⟩, .regular ⟨.polynomial 20,[19, 116, 113, 28, 14, 10, 22],⟨areaIndex (0,2,9),true,(5411/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(5411/15625)⟩, ⟨areaIndex (0,7,8),true,(147111/1000000)⟩, ⟨areaIndex (2,4,8),true,(16917/100000)⟩,
   ⟨areaIndex (1,3,8),true,(149197/1000000)⟩, ⟨areaIndex (0,1,8),true,(192949/1000000)⟩, ⟨areaIndex (1,5,9),true,(382459/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1767/15625)⟩, ⟨areaIndex (3,5,9),true,(127737/500000)⟩, ⟨areaIndex (1,3,9),true,(23333/125000)⟩,
   ⟨areaIndex (2,3,7),true,(16093/100000)⟩, ⟨areaIndex (2,4,9),true,(122493/1000000)⟩, ⟨areaIndex (1,2,7),true,(221/2000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[20, 117, 114, 29, 15, 11, 95],⟨areaIndex (1,3,7),true,(3481/20000)⟩⟩, .regular ⟨.polynomial 22,[115, 5, 16, 13, 1, 4, 98],⟨areaIndex (1,8,9),true,(182769/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[118, 29, 108, 14, 21, 120, 88],⟨areaIndex (1,3,8),true,(149649/1000000)⟩⟩, .regular ⟨.polynomial 54,[113, 1, 111, 8, 54, 120, 94],⟨areaIndex (5,7,8),true,(185809/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[21, 55, 1, 10, 135, 53, 52],⟨areaIndex (0,1,8),true,(215849/1000000)⟩⟩, .regular ⟨.polynomial 25,[137, 56, 110, 11, 136, 23, 53],⟨areaIndex (0,4,8),true,(31359/250000)⟩⟩,
   .regular ⟨.polynomial 56,[127, 116, 38, 55, 5, 24, 54],⟨areaIndex (1,4,7),true,(197523/1000000)⟩⟩, .regular ⟨.polynomial 26,[128, 58, 112, 56, 125, 26, 93],⟨areaIndex (1,3,8),true,(181261/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[7, 59, 38, 57, 0, 118, 56],⟨areaIndex (1,7,8),true,(18057/125000)⟩⟩, .regular ⟨.polynomial 58,[46, 58, 126, 28, 17, 119, 93],⟨areaIndex (1,3,7),true,(177753/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 141, 139, 56, 16, 115, 106],⟨areaIndex (3,5,8),true,(879/8000)⟩⟩, .regular ⟨.polynomial 28,[30, 128, 131, 118, 60, 48, 104],⟨areaIndex (5,7,9),true,(8007/31250)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(8007/31250)⟩, ⟨areaIndex (3,5,8),true,(879/8000)⟩, ⟨areaIndex (1,3,7),true,(177753/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(18057/125000)⟩, ⟨areaIndex (1,3,8),true,(181261/1000000)⟩, ⟨areaIndex (1,4,7),true,(197523/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(31359/250000)⟩, ⟨areaIndex (0,1,8),true,(215849/1000000)⟩, ⟨areaIndex (5,7,8),true,(185809/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(149649/1000000)⟩, ⟨areaIndex (1,8,9),true,(182769/1000000)⟩, ⟨areaIndex (1,3,7),true,(3481/20000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[7, 143, 4],⟨areaIndex (0,1,3),true,(49011/100000)⟩⟩, .regular ⟨.polynomial 30,[147, 14, 121],⟨areaIndex (0,2,8),true,(333111/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[25, 4, 23],⟨areaIndex (1,2,3),true,(449183/1000000)⟩⟩, .regular ⟨.polynomial 59,[26, 6, 123],⟨areaIndex (1,2,8),true,(86989/250000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 133, 123],⟨areaIndex (1,2,9),true,(593/2000)⟩⟩, .regular ⟨.polynomial 32,[127, 125, 13],⟨areaIndex (2,5,8),true,(371809/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[128, 125, 6],⟨areaIndex (2,5,9),true,(27639/62500)⟩⟩, .regular ⟨.polynomial 61,[8, 49, 15],⟨areaIndex (3,5,7),true,(221713/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(449183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[119, 139, 15, 16, 159, 110],⟨areaIndex (1,5,8),false,(620543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[120, 140, 16, 17, 42, 7, 138],⟨areaIndex (2,3,8),true,(248153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[120, 0, 154, 9, 120],⟨areaIndex (0,2,8),false,(549493/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(549493/1000000)⟩, ⟨areaIndex (2,3,8),true,(248153/1000000)⟩, ⟨areaIndex (1,5,8),false,(620543/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(449183/1000000)⟩, ⟨areaIndex (3,5,7),true,(221713/500000)⟩, ⟨areaIndex (2,5,9),true,(27639/62500)⟩,
   ⟨areaIndex (2,5,8),true,(371809/1000000)⟩, ⟨areaIndex (1,2,9),true,(593/2000)⟩, ⟨areaIndex (1,2,8),true,(86989/250000)⟩,
   ⟨areaIndex (1,2,3),true,(449183/1000000)⟩, ⟨areaIndex (0,2,8),true,(333111/1000000)⟩, ⟨areaIndex (0,1,3),true,(49011/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 8,2,5, false⟩,[121, 1, 155, 10, 30, 72],⟨areaIndex (2,5,8),false,(264037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[122, 2, 156, 11, 154, 43, 131],⟨areaIndex (4,5,8),true,(156919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[122, 28, 20, 12, 41, 140, 130],⟨areaIndex (3,8,9),true,(134789/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,2,3, false⟩,[3, 135, 28, 161, 47, 4],⟨areaIndex (2,3,7),true,(84263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 136, 29, 162, 43, 142, 1],⟨areaIndex (3,7,9),true,(13693/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[54, 63, 30, 23, 44, 133, 0],⟨areaIndex (3,8,9),true,(34439/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[123, 2, 20, 41, 148, 32, 135],⟨areaIndex (4,7,8),true,(112509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[122, 138, 148, 42, 26, 17, 157],⟨areaIndex (0,7,8),true,(167131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[123, 139, 149, 43, 24, 9, 2],⟨areaIndex (3,7,8),true,(169189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[122, 7, 60, 151, 16, 43, 14],⟨areaIndex (2,8,9),true,(37439/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[82, 14, 144, 6, 175, 21, 172],⟨areaIndex (0,1,7),true,(66859/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[83, 15, 145, 7, 55, 41],⟨areaIndex (0,2,7),true,(97667/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(97667/1000000)⟩, ⟨areaIndex (0,1,7),true,(66859/500000)⟩, ⟨areaIndex (2,8,9),true,(37439/200000)⟩,
   ⟨areaIndex (3,7,8),true,(169189/1000000)⟩, ⟨areaIndex (0,7,8),true,(167131/1000000)⟩, ⟨areaIndex (4,7,8),true,(112509/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(34439/250000)⟩, ⟨areaIndex (3,7,9),true,(13693/100000)⟩, ⟨areaIndex (2,3,7),true,(84263/500000)⟩,
   ⟨areaIndex (3,8,9),true,(134789/1000000)⟩, ⟨areaIndex (4,5,8),true,(156919/1000000)⟩, ⟨areaIndex (2,5,8),false,(264037/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[84, 25, 18, 13, 177, 23, 174],⟨areaIndex (0,1,8),true,(63947/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[85, 26, 19, 14, 16, 157],⟨areaIndex (1,5,8),true,(64879/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[124, 12, 20, 40, 134, 167],⟨areaIndex (0,4,8),false,(5043/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,4, false⟩,[14, 35, 147, 149, 135, 168, 0],⟨areaIndex (0,4,7),false,(611527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[15, 36, 148, 150, 19, 24],⟨areaIndex (1,2,7),true,(28077/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[16, 37, 149, 151, 134, 161, 33],⟨areaIndex (1,3,7),false,(301649/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[17, 38, 150, 152, 61, 19],⟨areaIndex (2,3,7),true,(87681/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[18, 39, 151, 153, 61, 45],⟨areaIndex (2,4,7),true,(153977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[19, 40, 152, 154, 25, 10],⟨areaIndex (2,7,9),true,(1732/15625)⟩⟩, .regular ⟨.polynomial 37,[153, 12],⟨areaIndex (0,2,3),true,(769039/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[154, 15],⟨areaIndex (0,2,4),true,(712359/1000000)⟩⟩, .regular ⟨.polynomial 38,[155, 14],⟨areaIndex (2,3,5),true,(769039/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(769039/1000000)⟩, ⟨areaIndex (0,2,4),true,(712359/1000000)⟩, ⟨areaIndex (0,2,3),true,(769039/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(1732/15625)⟩, ⟨areaIndex (2,4,7),true,(153977/1000000)⟩, ⟨areaIndex (2,3,7),true,(87681/500000)⟩,
   ⟨areaIndex (1,3,7),false,(301649/1000000)⟩, ⟨areaIndex (1,2,7),true,(28077/200000)⟩, ⟨areaIndex (0,4,7),false,(611527/1000000)⟩,
   ⟨areaIndex (0,4,8),false,(5043/15625)⟩, ⟨areaIndex (1,5,8),true,(64879/200000)⟩, ⟨areaIndex (0,1,8),true,(63947/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[156, 17],⟨areaIndex (2,4,5),true,(712359/1000000)⟩⟩, .regular ⟨.polynomial 40,[12, 180, 41],⟨areaIndex (0,1,3),true,(530049/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 18, 158],⟨areaIndex (0,2,8),true,(178899/500000)⟩⟩, .regular ⟨.polynomial 42,[182, 177, 21],⟨areaIndex (0,3,9),true,(80939/250000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 42, 9],⟨areaIndex (1,2,3),true,(987/2000)⟩⟩, .regular ⟨.polynomial 44,[12, 46, 9],⟨areaIndex (1,2,4),true,(98377/200000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 45, 162],⟨areaIndex (1,2,8),true,(377841/1000000)⟩⟩, .regular ⟨.polynomial 63,[14, 172, 10],⟨areaIndex (1,2,9),true,(344233/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[174, 18, 30],⟨areaIndex (1,4,5),true,(287157/500000)⟩⟩, .regular ⟨.polynomial 65,[167, 12, 45],⟨areaIndex (2,5,9),true,(57509/125000)⟩⟩,
   .regular ⟨.polynomial 66,[47, 25, 54],⟨areaIndex (3,5,7),true,(464873/1000000)⟩⟩, .regular ⟨.polynomial 67,[13, 188, 65, 191, 155],⟨areaIndex (0,3,5),true,(19031/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(19031/200000)⟩, ⟨areaIndex (3,5,7),true,(464873/1000000)⟩, ⟨areaIndex (2,5,9),true,(57509/125000)⟩,
   ⟨areaIndex (1,4,5),true,(287157/500000)⟩, ⟨areaIndex (1,2,9),true,(344233/1000000)⟩, ⟨areaIndex (1,2,8),true,(377841/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(98377/200000)⟩, ⟨areaIndex (1,2,3),true,(987/2000)⟩, ⟨areaIndex (0,3,9),true,(80939/250000)⟩,
   ⟨areaIndex (0,2,8),true,(178899/500000)⟩, ⟨areaIndex (0,1,3),true,(530049/1000000)⟩, ⟨areaIndex (2,4,5),true,(712359/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 68,[14, 170, 66, 17, 108],⟨areaIndex (0,2,7),true,(50359/500000)⟩⟩, .regular ⟨.polynomial 46,[40, 169, 6, 171, 36],⟨areaIndex (1,2,7),true,(9103/62500)⟩⟩,
   .regular ⟨.polynomial 7,[14, 170, 39, 172, 37],⟨areaIndex (2,3,7),true,(179139/1000000)⟩⟩, .regular ⟨.polynomial 48,[13, 177, 11, 10, 160],⟨areaIndex (1,3,9),true,(234737/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[202, 46, 191, 43, 42],⟨areaIndex (0,2,5),true,(123041/1000000)⟩⟩, .regular ⟨.polynomial 70,[44, 6, 185, 175, 113],⟨areaIndex (1,5,7),true,(297753/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[4, 37, 183, 3, 24],⟨areaIndex (2,7,9),true,(1896/15625)⟩⟩, .regular ⟨.polynomial 16,[13, 198, 185, 21, 12, 199, 166],⟨areaIndex (2,4,8),true,(96173/500000)⟩⟩,
   .regular ⟨.polynomial 72,[47, 16, 10, 18, 12, 8, 165],⟨areaIndex (1,5,9),true,(23693/50000)⟩⟩, .regular ⟨.polynomial 52,[8, 61, 177, 19, 18, 59, 162],⟨areaIndex (0,7,8),true,(188977/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[24, 187, 184, 35, 18, 8, 28],⟨areaIndex (0,2,9),true,(217323/500000)⟩⟩, .regular ⟨.polynomial 20,[25, 188, 185, 36, 19, 9, 166],⟨areaIndex (1,3,7),true,(19857/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(19857/100000)⟩, ⟨areaIndex (0,2,9),true,(217323/500000)⟩, ⟨areaIndex (0,7,8),true,(188977/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(23693/50000)⟩, ⟨areaIndex (2,4,8),true,(96173/500000)⟩, ⟨areaIndex (2,7,9),true,(1896/15625)⟩,
   ⟨areaIndex (1,5,7),true,(297753/1000000)⟩, ⟨areaIndex (0,2,5),true,(123041/1000000)⟩, ⟨areaIndex (1,3,9),true,(234737/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(179139/1000000)⟩, ⟨areaIndex (1,2,7),true,(9103/62500)⟩, ⟨areaIndex (0,2,7),true,(50359/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 73,[188, 6, 178, 10, 23, 0, 120],⟨areaIndex (1,4,7),true,(209767/1000000)⟩⟩, .regular ⟨.polynomial 74,[189, 190, 177, 11, 187, 0, 31],⟨areaIndex (2,4,9),true,(73043/500000)⟩⟩,
   .regular ⟨.polynomial 22,[188, 37, 22, 19, 3, 66, 171],⟨areaIndex (1,8,9),true,(126257/500000)⟩⟩, .regular ⟨.polynomial 54,[185, 0, 183, 6, 57, 192, 166],⟨areaIndex (5,7,8),true,(112147/500000)⟩⟩,
   .regular ⟨.polynomial 55,[26, 58, 68, 11, 207, 55, 124],⟨areaIndex (0,1,8),true,(287931/1000000)⟩⟩, .regular ⟨.polynomial 25,[209, 59, 182, 12, 208, 28, 125],⟨areaIndex (0,4,8),true,(65243/500000)⟩⟩,
   .regular ⟨.polynomial 56,[199, 188, 110, 57, 6, 29, 126],⟨areaIndex (1,4,7),true,(28547/125000)⟩⟩, .regular ⟨.polynomial 26,[200, 61, 184, 58, 197, 31, 165],⟨areaIndex (1,3,8),true,(197253/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 62, 47, 59, 0, 190, 128],⟨areaIndex (1,7,8),true,(37083/200000)⟩⟩, .regular ⟨.polynomial 58,[52, 60, 198, 33, 17, 191, 165],⟨areaIndex (1,3,7),true,(25691/125000)⟩⟩,
   .regular ⟨.polynomial 58,[53, 61, 199, 34, 18, 192, 40],⟨areaIndex (2,5,9),true,(51337/100000)⟩⟩, .regular ⟨.polynomial 75,[3, 0, 53, 62, 19, 65, 131],⟨areaIndex (1,8,9),true,(55219/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(55219/200000)⟩, ⟨areaIndex (2,5,9),true,(51337/100000)⟩, ⟨areaIndex (1,3,7),true,(25691/125000)⟩,
   ⟨areaIndex (1,7,8),true,(37083/200000)⟩, ⟨areaIndex (1,3,8),true,(197253/1000000)⟩, ⟨areaIndex (1,4,7),true,(28547/125000)⟩,
   ⟨areaIndex (0,4,8),true,(65243/500000)⟩, ⟨areaIndex (0,1,8),true,(287931/1000000)⟩, ⟨areaIndex (5,7,8),true,(112147/500000)⟩,
   ⟨areaIndex (1,8,9),true,(126257/500000)⟩, ⟨areaIndex (2,4,9),true,(73043/500000)⟩, ⟨areaIndex (1,4,7),true,(209767/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 27,[35, 215, 213, 61, 19, 189, 180],⟨areaIndex (3,5,8),true,(114307/1000000)⟩⟩, .regular ⟨.polynomial 76,[199, 7, 33, 17, 14, 190, 182],⟨areaIndex (4,8,9),true,(128929/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[33, 60, 38, 204, 65, 191, 176],⟨areaIndex (2,4,8),true,(192627/1000000)⟩⟩, .regular ⟨.polynomial 28,[39, 204, 207, 20, 66, 58, 180],⟨areaIndex (5,7,9),true,(61367/200000)⟩⟩,
   .regular ⟨.polynomial 78,[38, 185, 35],⟨areaIndex (0,1,2),true,(132903/1000000)⟩⟩, .regular ⟨.polynomial 29,[12, 220, 9],⟨areaIndex (0,1,3),true,(72273/125000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 12, 208],⟨areaIndex (0,1,4),true,(511417/1000000)⟩⟩, .regular ⟨.polynomial 30,[30, 21, 199],⟨areaIndex (0,2,8),true,(76539/200000)⟩⟩,
   .regular ⟨.polynomial 80,[14, 218, 6],⟨areaIndex (0,4,9),true,(70483/200000)⟩⟩, .regular ⟨.polynomial 31,[31, 11, 30],⟨areaIndex (1,2,3),true,(106063/200000)⟩⟩,
   .regular ⟨.polynomial 59,[32, 13, 202],⟨areaIndex (1,2,8),true,(424063/1000000)⟩⟩, .regular ⟨.polynomial 60,[33, 212, 28],⟨areaIndex (1,2,9),true,(44999/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(44999/125000)⟩, ⟨areaIndex (1,2,8),true,(424063/1000000)⟩, ⟨areaIndex (1,2,3),true,(106063/200000)⟩,
   ⟨areaIndex (0,4,9),true,(70483/200000)⟩, ⟨areaIndex (0,2,8),true,(76539/200000)⟩, ⟨areaIndex (0,1,4),true,(511417/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(72273/125000)⟩, ⟨areaIndex (0,1,2),true,(132903/1000000)⟩, ⟨areaIndex (5,7,9),true,(61367/200000)⟩,
   ⟨areaIndex (2,4,8),true,(192627/1000000)⟩, ⟨areaIndex (4,8,9),true,(128929/1000000)⟩, ⟨areaIndex (3,5,8),true,(114307/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 81,[9, 78, 70],⟨areaIndex (2,4,5),true,(144271/200000)⟩⟩, .regular ⟨.polynomial 32,[207, 205, 21],⟨areaIndex (2,5,8),true,(205147/500000)⟩⟩,
   .regular ⟨.polynomial 33,[208, 31, 10],⟨areaIndex (2,5,9),true,(521179/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (1,2,5),true,(106063/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[199, 20, 231, 23, 35, 0, 148],⟨areaIndex (2,5,8),false,(249219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[199, 219, 23, 24, 55, 7, 217],⟨areaIndex (2,3,8),true,(266641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[200, 220, 24, 25, 50, 38, 206],⟨areaIndex (3,8,9),true,(2263/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,0,2, true⟩,[200, 1, 234, 11, 200],⟨areaIndex (0,2,8),false,(106201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, true⟩,[201, 2, 235, 12, 204, 197],⟨areaIndex (1,2,8),false,(592367/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[202, 3, 236, 13, 234, 8, 211],⟨areaIndex (4,5,8),true,(158611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[2, 214, 36, 45, 54, 220, 3],⟨areaIndex (3,7,9),true,(28649/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[67, 76, 37, 29, 55, 211, 0],⟨areaIndex (3,8,9),true,(5847/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(5847/40000)⟩, ⟨areaIndex (3,7,9),true,(28649/200000)⟩, ⟨areaIndex (4,5,8),true,(158611/1000000)⟩,
   ⟨areaIndex (1,2,8),false,(592367/1000000)⟩, ⟨areaIndex (0,2,8),false,(106201/200000)⟩, ⟨areaIndex (3,8,9),true,(2263/15625)⟩,
   ⟨areaIndex (2,3,8),true,(266641/1000000)⟩, ⟨areaIndex (2,5,8),false,(249219/500000)⟩, ⟨areaIndex (1,2,5),true,(106063/200000)⟩,
   ⟨areaIndex (2,5,9),true,(521179/1000000)⟩, ⟨areaIndex (2,5,8),true,(205147/500000)⟩, ⟨areaIndex (2,4,5),true,(144271/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[3, 216, 27, 46, 246, 43, 235],⟨areaIndex (0,5,7),true,(102403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,2,5, false⟩,[4, 217, 28, 47, 9, 8],⟨areaIndex (2,5,7),false,(180913/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[201, 43, 227, 48, 20, 64, 58],⟨areaIndex (0,3,7),true,(482503/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,4, true⟩,[202, 44, 228, 49, 20, 64, 18],⟨areaIndex (0,4,7),true,(234151/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[203, 45, 229, 50, 32, 10, 4],⟨areaIndex (3,7,8),true,(18439/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[204, 46, 230, 51, 231, 26, 27],⟨areaIndex (4,7,8),true,(3121/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,9, false⟩,[203, 8, 76, 232, 18, 40, 15],⟨areaIndex (2,8,9),true,(224141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[163, 30, 17, 13, 26, 25, 253],⟨areaIndex (0,1,8),true,(79377/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,3, false⟩,[164, 31, 18, 14, 213, 56],⟨areaIndex (0,3,8),false,(197943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[165, 32, 19, 15, 17, 237],⟨areaIndex (1,5,8),true,(364759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[166, 33, 20, 16, 166],⟨areaIndex (2,3,8),false,(382399/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,5, true⟩,[167, 34, 21, 17, 167],⟨areaIndex (3,5,8),false,(46013/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(46013/200000)⟩, ⟨areaIndex (2,3,8),false,(382399/1000000)⟩, ⟨areaIndex (1,5,8),true,(364759/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(197943/1000000)⟩, ⟨areaIndex (0,1,8),true,(79377/250000)⟩, ⟨areaIndex (2,8,9),true,(224141/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3121/25000)⟩, ⟨areaIndex (3,7,8),true,(18439/100000)⟩, ⟨areaIndex (0,4,7),true,(234151/500000)⟩,
   ⟨areaIndex (0,3,7),true,(482503/1000000)⟩, ⟨areaIndex (2,5,7),false,(180913/1000000)⟩, ⟨areaIndex (0,5,7),true,(102403/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[206, 14, 22, 33, 206],⟨areaIndex (2,4,8),false,(9771/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[207, 15, 23, 34, 207],⟨areaIndex (4,5,8),false,(4354/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,3, false⟩,[21, 46, 230, 232, 219, 62, 5],⟨areaIndex (0,3,7),false,(288733/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[22, 47, 231, 233, 23, 28],⟨areaIndex (1,2,7),true,(17807/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,3, false⟩,[23, 48, 232, 234, 217, 244, 44],⟨areaIndex (1,3,7),false,(34417/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,4, false⟩,[24, 49, 233, 235, 217, 68, 243],⟨areaIndex (1,4,7),false,(361841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[25, 50, 234, 236, 78, 24],⟨areaIndex (2,3,7),true,(4831/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[26, 51, 235, 237, 30, 40],⟨areaIndex (2,4,7),true,(170533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,9, false⟩,[27, 52, 236, 238, 29, 13],⟨areaIndex (2,7,9),true,(139063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[28, 53, 237, 239, 177, 9],⟨areaIndex (3,5,7),false,(122293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,8, true⟩,[29, 54, 238, 240, 11, 45],⟨areaIndex (3,7,8),false,(109187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[30, 55, 239, 241, 217, 9],⟨areaIndex (4,5,7),false,(151149/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(151149/250000)⟩, ⟨areaIndex (3,7,8),false,(109187/500000)⟩, ⟨areaIndex (3,5,7),false,(122293/200000)⟩,
   ⟨areaIndex (2,7,9),true,(139063/1000000)⟩, ⟨areaIndex (2,4,7),true,(170533/1000000)⟩, ⟨areaIndex (2,3,7),true,(4831/25000)⟩,
   ⟨areaIndex (1,4,7),false,(361841/1000000)⟩, ⟨areaIndex (1,3,7),false,(34417/125000)⟩, ⟨areaIndex (1,2,7),true,(17807/100000)⟩,
   ⟨areaIndex (0,3,7),false,(288733/500000)⟩, ⟨areaIndex (4,5,8),false,(4354/15625)⟩, ⟨areaIndex (2,4,8),false,(9771/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,8, true⟩,[31, 56, 240, 242, 11, 26],⟨areaIndex (4,7,8),false,(104/625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,7, false⟩,[3, 57, 20, 48, 22, 24],⟨areaIndex (0,7,8),true,(51967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, false⟩,[4, 58, 21, 49, 182, 24],⟨areaIndex (2,5,8),false,(124439/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[3, 59, 21, 29, 251, 87, 8],⟨areaIndex (2,3,8),true,(272393/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[244, 23],⟨areaIndex (0,2,3),true,(9803/12500)⟩⟩, .regular ⟨.polynomial 40,[21, 268, 57],⟨areaIndex (0,1,3),true,(607761/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[269, 4, 25],⟨areaIndex (0,3,7),true,(242629/500000)⟩⟩, .regular ⟨.polynomial 82,[16, 270, 26],⟨areaIndex (0,7,8),false,(75019/250000)⟩⟩,
   .regular ⟨.polynomial 42,[271, 266, 32],⟨areaIndex (0,3,9),true,(13287/40000)⟩⟩, .regular ⟨.polynomial 43,[17, 59, 14],⟨areaIndex (1,2,3),true,(288419/500000)⟩⟩,
   .regular ⟨.polynomial 44,[18, 63, 14],⟨areaIndex (1,2,4),true,(576979/1000000)⟩⟩, .regular ⟨.polynomial 45,[19, 62, 251],⟨areaIndex (1,2,8),true,(91297/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(91297/200000)⟩, ⟨areaIndex (1,2,4),true,(576979/1000000)⟩, ⟨areaIndex (1,2,3),true,(288419/500000)⟩,
   ⟨areaIndex (0,3,9),true,(13287/40000)⟩, ⟨areaIndex (0,7,8),false,(75019/250000)⟩, ⟨areaIndex (0,3,7),true,(242629/500000)⟩,
   ⟨areaIndex (0,1,3),true,(607761/1000000)⟩, ⟨areaIndex (0,2,3),true,(9803/12500)⟩, ⟨areaIndex (2,3,8),true,(272393/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(124439/250000)⟩, ⟨areaIndex (0,7,8),true,(51967/250000)⟩, ⟨areaIndex (4,7,8),false,(104/625)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 63,[235, 261, 15],⟨areaIndex (1,2,7),false,(2791/12500)⟩⟩, .regular ⟨.polynomial 63,[236, 21, 262],⟨areaIndex (2,7,9),false,(184273/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[66, 28, 61],⟨areaIndex (1,3,5),true,(676319/1000000)⟩⟩, .regular ⟨.polynomial 84,[11, 49, 62],⟨areaIndex (2,3,5),true,(398497/500000)⟩⟩,
   .regular ⟨.polynomial 85,[13, 258, 256],⟨areaIndex (5,7,8),false,(77939/250000)⟩⟩, .regular ⟨.polynomial 66,[64, 36, 73],⟨areaIndex (3,5,7),true,(522991/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[44, 36, 74],⟨areaIndex (4,5,7),true,(101549/200000)⟩⟩, .regular ⟨.polynomial 87,[62, 69, 13, 27, 244],⟨areaIndex (0,1,7),true,(195301/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[243, 27, 10, 269, 28],⟨areaIndex (1,3,9),false,(402799/1000000)⟩⟩, .regular ⟨.polynomial 89,[29, 69, 9, 270, 244],⟨areaIndex (1,7,8),true,(40241/200000)⟩⟩,
   .regular ⟨.polynomial 46,[54, 262, 10, 264, 19],⟨areaIndex (1,2,7),true,(46093/250000)⟩⟩, .regular ⟨.polynomial 46,[55, 263, 11, 265, 10],⟨areaIndex (2,5,8),true,(411019/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(411019/1000000)⟩, ⟨areaIndex (1,2,7),true,(46093/250000)⟩, ⟨areaIndex (1,7,8),true,(40241/200000)⟩,
   ⟨areaIndex (1,3,9),false,(402799/1000000)⟩, ⟨areaIndex (0,1,7),true,(195301/1000000)⟩, ⟨areaIndex (4,5,7),true,(101549/200000)⟩,
   ⟨areaIndex (3,5,7),true,(522991/1000000)⟩, ⟨areaIndex (5,7,8),false,(77939/250000)⟩, ⟨areaIndex (2,3,5),true,(398497/500000)⟩,
   ⟨areaIndex (1,3,5),true,(676319/1000000)⟩, ⟨areaIndex (2,7,9),false,(184273/1000000)⟩, ⟨areaIndex (1,2,7),false,(2791/12500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 7,[8, 264, 20, 266, 21],⟨areaIndex (2,3,7),true,(99901/500000)⟩⟩, .regular ⟨.polynomial 48,[19, 271, 16, 15, 254],⟨areaIndex (1,3,9),true,(139299/500000)⟩⟩,
   .regular ⟨.polynomial 48,[255, 5, 20, 272, 16],⟨areaIndex (0,3,9),false,(261971/500000)⟩⟩, .regular ⟨.polynomial 90,[22, 263, 291, 273, 0],⟨areaIndex (2,3,4),true,(158613/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[18, 265, 80, 0, 41],⟨areaIndex (1,3,4),true,(44421/200000)⟩⟩, .regular ⟨.polynomial 92,[19, 265, 0, 275, 8],⟨areaIndex (2,3,4),true,(184463/1000000)⟩⟩,
   .regular ⟨.polynomial 93,[0, 49, 5, 267, 43],⟨areaIndex (3,4,7),true,(68769/500000)⟩⟩, .regular ⟨.polynomial 94,[20, 268, 281, 1, 42],⟨areaIndex (1,3,4),true,(2831/12500)⟩⟩,
   .regular ⟨.polynomial 70,[64, 14, 17, 274, 212],⟨areaIndex (1,5,7),true,(75027/200000)⟩⟩, .regular ⟨.polynomial 95,[13, 58, 26, 282, 40],⟨areaIndex (0,7,9),true,(265511/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[27, 276, 57, 9, 36],⟨areaIndex (0,2,7),true,(21453/200000)⟩⟩, .regular ⟨.polynomial 97,[0, 54, 28, 275, 27],⟨areaIndex (2,3,7),true,(216303/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(216303/1000000)⟩, ⟨areaIndex (0,2,7),true,(21453/200000)⟩, ⟨areaIndex (0,7,9),true,(265511/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(75027/200000)⟩, ⟨areaIndex (1,3,4),true,(2831/12500)⟩, ⟨areaIndex (3,4,7),true,(68769/500000)⟩,
   ⟨areaIndex (2,3,4),true,(184463/1000000)⟩, ⟨areaIndex (1,3,4),true,(44421/200000)⟩, ⟨areaIndex (2,3,4),true,(158613/1000000)⟩,
   ⟨areaIndex (0,3,9),false,(261971/500000)⟩, ⟨areaIndex (1,3,9),true,(139299/500000)⟩, ⟨areaIndex (2,3,7),true,(99901/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 98,[1, 54, 56, 276, 28],⟨areaIndex (2,4,7),true,(94881/500000)⟩⟩, .regular ⟨.polynomial 71,[14, 62, 286, 1, 23],⟨areaIndex (1,3,7),true,(252487/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 63, 287, 2, 45],⟨areaIndex (2,7,9),true,(8449/50000)⟩⟩, .regular ⟨.polynomial 71,[46, 25, 288, 3, 64],⟨areaIndex (1,2,7),false,(106883/500000)⟩⟩,
   .regular ⟨.polynomial 71,[47, 26, 289, 4, 17],⟨areaIndex (3,7,9),false,(83041/500000)⟩⟩, .regular ⟨.polynomial 99,[47, 27, 290, 4, 18],⟨areaIndex (4,7,9),false,(33241/125000)⟩⟩,
   .regular ⟨.polynomial 100,[9, 282, 20, 284, 2],⟨areaIndex (5,7,8),true,(250739/1000000)⟩⟩, .regular ⟨.polynomial 101,[5, 24, 10, 12, 45],⟨areaIndex (1,4,7),true,(147019/500000)⟩⟩,
   .regular ⟨.polynomial 102,[6, 1, 11, 63, 46],⟨areaIndex (1,7,8),true,(216659/1000000)⟩⟩, .regular ⟨.polynomial 103,[12, 70, 294, 27, 52],⟨areaIndex (5,7,9),true,(46477/125000)⟩⟩,
   .regular ⟨.polynomial 104,[1, 71, 295, 65, 53],⟨areaIndex (7,8,9),true,(174999/1000000)⟩⟩, .regular ⟨.polynomial 105,[289, 0, 287, 1, 33],⟨areaIndex (5,7,8),true,(275969/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(275969/1000000)⟩, ⟨areaIndex (7,8,9),true,(174999/1000000)⟩, ⟨areaIndex (5,7,9),true,(46477/125000)⟩,
   ⟨areaIndex (1,7,8),true,(216659/1000000)⟩, ⟨areaIndex (1,4,7),true,(147019/500000)⟩, ⟨areaIndex (5,7,8),true,(250739/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(33241/125000)⟩, ⟨areaIndex (3,7,9),false,(83041/500000)⟩, ⟨areaIndex (1,2,7),false,(106883/500000)⟩,
   ⟨areaIndex (2,7,9),true,(8449/50000)⟩, ⟨areaIndex (1,3,7),true,(252487/1000000)⟩, ⟨areaIndex (2,4,7),true,(94881/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 106,[17, 2, 73, 29, 50],⟨areaIndex (4,7,9),true,(10129/50000)⟩⟩, .regular ⟨.polynomial 107,[68, 3, 74, 1, 51],⟨areaIndex (7,8,9),true,(44193/250000)⟩⟩,
   .regular ⟨.polynomial 108,[313, 2, 309, 69, 42],⟨areaIndex (3,5,8),true,(5707/40000)⟩⟩, .regular ⟨.polynomial 109,[301, 70, 6, 288, 50],⟨areaIndex (1,3,8),true,(224143/1000000)⟩⟩,
   .regular ⟨.polynomial 110,[289, 2, 76, 70, 53],⟨areaIndex (4,8,9),true,(2482/15625)⟩⟩, .regular ⟨.polynomial 111,[44, 14, 19, 299, 12],⟨areaIndex (0,2,9),true,(486647/1000000)⟩⟩,
   .regular ⟨.polynomial 112,[300, 5, 15, 290, 13],⟨areaIndex (2,4,9),true,(10403/50000)⟩⟩, .regular ⟨.polynomial 113,[291, 5, 80, 2, 13],⟨areaIndex (3,8,9),true,(29477/200000)⟩⟩,
   .regular ⟨.polynomial 114,[8, 50, 75, 326, 5, 36, 58],⟨areaIndex (0,1,8),true,(43489/125000)⟩⟩, .regular ⟨.polynomial 115,[280, 66, 34, 48, 306, 52, 18],⟨areaIndex (0,1,3),false,(95253/125000)⟩⟩,
   .regular ⟨.polynomial 115,[35, 49, 19, 52, 307, 53, 281],⟨areaIndex (0,3,7),true,(260109/500000)⟩⟩, .regular ⟨.polynomial 116,[15, 322, 14, 323, 309, 0, 1],⟨areaIndex (4,7,8),true,(65233/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(65233/500000)⟩, ⟨areaIndex (0,3,7),true,(260109/500000)⟩, ⟨areaIndex (0,1,3),false,(95253/125000)⟩,
   ⟨areaIndex (0,1,8),true,(43489/125000)⟩, ⟨areaIndex (3,8,9),true,(29477/200000)⟩, ⟨areaIndex (2,4,9),true,(10403/50000)⟩,
   ⟨areaIndex (0,2,9),true,(486647/1000000)⟩, ⟨areaIndex (4,8,9),true,(2482/15625)⟩, ⟨areaIndex (1,3,8),true,(224143/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(5707/40000)⟩, ⟨areaIndex (7,8,9),true,(44193/250000)⟩, ⟨areaIndex (4,7,9),true,(10129/50000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 117,[29, 318, 0, 51, 297, 26, 61],⟨areaIndex (0,4,9),true,(46263/125000)⟩⟩, .regular ⟨.polynomial 118,[13, 51, 80, 93, 10, 38, 63],⟨areaIndex (1,2,8),true,(463279/1000000)⟩⟩,
   .regular ⟨.polynomial 119,[44, 312, 14, 30, 11, 18, 63],⟨areaIndex (1,4,5),true,(701051/1000000)⟩⟩, .regular ⟨.polynomial 120,[8, 333, 2, 95, 9, 0, 291],⟨areaIndex (1,5,9),true,(631579/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[59, 313, 310, 44, 55, 41, 71],⟨areaIndex (0,2,9),true,(553291/1000000)⟩⟩, .regular ⟨.polynomial 22,[311, 8, 56, 3, 0, 13, 294],⟨areaIndex (1,8,9),true,(87089/250000)⟩⟩,
   .regular ⟨.polynomial 54,[308, 0, 306, 2, 42, 315, 49],⟨areaIndex (1,2,9),true,(82987/200000)⟩⟩, .regular ⟨.polynomial 54,[50, 290, 309, 1, 43, 316, 307],⟨areaIndex (1,5,9),false,(95879/125000)⟩⟩,
   .regular ⟨.polynomial 26,[36, 44, 305, 100, 318, 52, 286],⟨areaIndex (1,3,8),true,(245613/1000000)⟩⟩, .regular ⟨.polynomial 58,[94, 101, 318, 53, 43, 311, 76],⟨areaIndex (2,5,9),true,(799/1250)⟩⟩,
   .regular ⟨.polynomial 121,[2, 83, 0, 1, 3, 19, 14],⟨areaIndex (1,2,5),false,(261613/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),false,(261613/500000)⟩, ⟨areaIndex (2,5,9),true,(799/1250)⟩, ⟨areaIndex (1,3,8),true,(245613/1000000)⟩,
   ⟨areaIndex (1,5,9),false,(95879/125000)⟩, ⟨areaIndex (1,2,9),true,(82987/200000)⟩, ⟨areaIndex (1,8,9),true,(87089/250000)⟩,
   ⟨areaIndex (0,2,9),true,(553291/1000000)⟩, ⟨areaIndex (1,5,9),true,(631579/1000000)⟩, ⟨areaIndex (1,4,5),true,(701051/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(463279/1000000)⟩, ⟨areaIndex (0,4,9),true,(46263/125000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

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
  exact false_of_endpoints (l := 103) (u := 0)
    (index := areaIndex (1,2,5)) (low := (106063/200000))
    (high := (261613/500000)) hb24
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmppStage0
