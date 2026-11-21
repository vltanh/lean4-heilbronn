module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((679461/2000000),(143449/250000)), ((89497/200000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(276621/500000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (1,6,7) false, Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406069467/500000000)⟩, ⟨areaIndex (2,4,8),false,(1083693/2000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (1,8,9),false,(1543821559607/2000000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,6),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩,
   ⟨areaIndex (0,2,8),true,(335795228687/2000000000000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406069467/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (1083693/2000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (1543821559607/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (295789305763/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (335795228687/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (8079835297/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (17125169761/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 1 3 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 5 1 3 4 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 7 8 1 2 3 5

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .affine (0,3,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (2,4,5,7)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (3,5,8,9)

def clause12 : Clause := [(relation12.index facts false).getD []]

def terms13 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation15 : Relation := .fan (1,2,3) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,4,5) 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .fan (2,4,8) 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (3,5,9) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (4,5,7) 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 9 2 3 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,2,4,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 3 4 6 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,6,7)

def clause24 : Clause := [(relation24.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   clause13_holds S hs,
   clause14_holds S hs,
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 45, 57, 49, 10],⟨areaIndex (1,2,5),true,(139137/1000000)⟩⟩, .regular ⟨.polynomial 1,[56, 29, 55, 35, 2],⟨areaIndex (0,2,7),true,(25401/200000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 32, 38, 37, 5],⟨areaIndex (2,4,9),true,(20613/200000)⟩⟩, .regular ⟨.polynomial 3,[38, 31, 37, 34, 4],⟨areaIndex (2,5,7),true,(135077/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[43, 16, 34, 24, 4],⟨areaIndex (2,5,8),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 5,[60, 49, 39, 64, 3, 51, 11],⟨areaIndex (0,4,7),true,(32359/250000)⟩⟩,
   .regular ⟨.polynomial 6,[65, 40, 50, 61, 62, 46, 11],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩, .regular ⟨.polynomial 7,[27, 4, 19, 47, 26, 40, 9],⟨areaIndex (3,8,9),true,(55831/500000)⟩⟩,
   .regular ⟨.polynomial 8,[54, 4, 31, 7, 52, 43, 11],⟨areaIndex (1,4,7),true,(1642/15625)⟩⟩, .regular ⟨.polynomial 9,[58, 23, 54, 37, 8, 26, 12],⟨areaIndex (1,7,8),true,(50301/500000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 60, 26],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩, .regular ⟨.polynomial 11,[13, 45, 7],⟨areaIndex (4,5,7),false,(1307/2000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(1307/2000)⟩, ⟨areaIndex (0,3,9),true,(72323/250000)⟩, ⟨areaIndex (1,7,8),true,(50301/500000)⟩,
   ⟨areaIndex (1,4,7),true,(1642/15625)⟩, ⟨areaIndex (3,8,9),true,(55831/500000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩,
   ⟨areaIndex (0,4,7),true,(32359/250000)⟩, ⟨areaIndex (2,5,8),true,(5571/50000)⟩, ⟨areaIndex (2,5,7),true,(135077/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20613/200000)⟩, ⟨areaIndex (0,2,7),true,(25401/200000)⟩, ⟨areaIndex (1,2,5),true,(139137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[32, 4, 24],⟨areaIndex (3,5,9),true,(148831/500000)⟩⟩, .regular ⟨.polynomial 13,[62],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 14,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[24, 49, 9, 13, 4, 51, 36],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[24, 0, 66, 9, 76, 65, 63],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[23, 54, 61, 0, 75, 72, 70],⟨areaIndex (0,4,7),true,(42429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[24, 55, 62, 1, 60, 51, 40],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[24, 53, 10, 2, 62, 55, 40],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[24, 31, 61, 10, 66, 42, 41],⟨areaIndex (3,4,7),true,(101431/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[23, 36, 16, 54, 57, 42, 8],⟨areaIndex (3,8,9),true,(157771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[23, 3, 50, 56, 57, 17],⟨areaIndex (2,5,7),true,(69119/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[11, 37, 4, 38, 58, 0],⟨areaIndex (2,5,8),true,(29609/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(29609/250000)⟩, ⟨areaIndex (2,5,7),true,(69119/500000)⟩, ⟨areaIndex (3,8,9),true,(157771/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(101431/1000000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(42429/200000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(113707/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(148831/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 15,[7, 68, 61],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 16,[27, 59, 2],⟨areaIndex (4,5,7),false,(650339/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[60, 54, 7],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 18,[47, 5, 39],⟨areaIndex (3,5,9),true,(343771/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[43, 9, 42],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 3,[64, 57, 63, 5, 30],⟨areaIndex (2,5,7),true,(69721/500000)⟩⟩,
   .regular ⟨.polynomial 20,[65, 44, 0, 45, 4],⟨areaIndex (2,5,8),true,(7449/62500)⟩⟩, .regular ⟨.polynomial 8,[77, 1, 10, 17, 75, 66, 16],⟨areaIndex (1,4,7),true,(127417/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[72, 45, 57, 59, 67, 12, 17],⟨areaIndex (4,7,9),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 22,[16, 1, 67],⟨areaIndex (1,2,4),true,(10481/31250)⟩⟩,
   .regular ⟨.polynomial 11,[36, 68, 4],⟨areaIndex (4,5,7),false,(129827/200000)⟩⟩, .regular ⟨.polynomial 13,[10],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,7),false,(129827/200000)⟩, ⟨areaIndex (1,2,4),true,(10481/31250)⟩,
   ⟨areaIndex (4,7,9),true,(13737/125000)⟩, ⟨areaIndex (1,4,7),true,(127417/1000000)⟩, ⟨areaIndex (2,5,8),true,(7449/62500)⟩,
   ⟨areaIndex (2,5,7),true,(69721/500000)⟩, ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,9),true,(343771/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (4,5,7),false,(650339/1000000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[43, 3, 86, 18, 96, 2, 83],⟨areaIndex (1,2,7),true,(29653/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 74, 81, 0, 79, 10, 59],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[40, 9, 8, 72, 74, 59, 10],⟨areaIndex (3,7,9),true,(59727/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[41, 54, 8, 12, 75, 60, 11],⟨areaIndex (3,8,9),true,(179453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[41, 2, 68, 74, 75, 9],⟨areaIndex (2,5,7),true,(139571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 55, 3, 56, 76, 0],⟨areaIndex (2,5,8),true,(119423/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 86, 79],⟨areaIndex (1,2,3),true,(76153/250000)⟩⟩, .regular ⟨.polynomial 16,[45, 77, 2],⟨areaIndex (4,5,7),false,(324503/500000)⟩⟩,
   .regular ⟨.polynomial 17,[78, 72, 6],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 18,[65, 5, 57],⟨areaIndex (3,5,9),true,(365453/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 8, 60],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 3,[82, 75, 81, 5, 48],⟨areaIndex (2,5,7),true,(34903/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(34903/250000)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,9),true,(365453/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (4,5,7),false,(324503/500000)⟩, ⟨areaIndex (1,2,3),true,(76153/250000)⟩,
   ⟨areaIndex (2,5,8),true,(119423/1000000)⟩, ⟨areaIndex (2,5,7),true,(139571/1000000)⟩, ⟨areaIndex (3,8,9),true,(179453/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(59727/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩, ⟨areaIndex (1,2,7),true,(29653/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 20,[83, 62, 0, 63, 4],⟨areaIndex (2,5,8),true,(119453/1000000)⟩⟩, .regular ⟨.polynomial 8,[95, 1, 28, 13, 93, 84, 34],⟨areaIndex (1,4,7),true,(64953/500000)⟩⟩,
   .regular ⟨.polynomial 21,[90, 63, 75, 77, 85, 11, 35],⟨areaIndex (4,7,9),true,(113079/1000000)⟩⟩, .regular ⟨.polynomial 22,[14, 1, 85],⟨areaIndex (1,2,4),true,(170759/500000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 86, 4],⟨areaIndex (4,5,7),false,(129793/200000)⟩⟩, .regular ⟨.polynomial 13,[10],⟨areaIndex (1,2,5),true,(76153/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[61, 3, 104, 36, 114, 2, 101],⟨areaIndex (1,2,7),true,(119259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[61, 92, 99, 0, 97, 10, 77],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[58, 9, 8, 90, 92, 77, 10],⟨areaIndex (3,7,9),true,(121741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[59, 72, 8, 12, 93, 78, 11],⟨areaIndex (3,8,9),true,(4699/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[59, 2, 86, 92, 93, 9],⟨areaIndex (2,5,7),true,(139617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 73, 3, 74, 94, 0],⟨areaIndex (2,5,8),true,(119461/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(119461/1000000)⟩, ⟨areaIndex (2,5,7),true,(139617/1000000)⟩, ⟨areaIndex (3,8,9),true,(4699/25000)⟩,
   ⟨areaIndex (3,7,9),true,(121741/1000000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩, ⟨areaIndex (1,2,7),true,(119259/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(76153/250000)⟩, ⟨areaIndex (4,5,7),false,(129793/200000)⟩, ⟨areaIndex (1,2,4),true,(170759/500000)⟩,
   ⟨areaIndex (4,7,9),true,(113079/1000000)⟩, ⟨areaIndex (1,4,7),true,(64953/500000)⟩, ⟨areaIndex (2,5,8),true,(119453/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[5, 104, 97],⟨areaIndex (1,2,3),true,(305259/1000000)⟩⟩, .regular ⟨.polynomial 16,[63, 95, 2],⟨areaIndex (4,5,7),false,(2028/3125)⟩⟩,
   .regular ⟨.polynomial 17,[96, 90, 6],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 18,[83, 5, 75],⟨areaIndex (3,5,9),true,(9349/25000)⟩⟩,
   .regular ⟨.polynomial 19,[79, 8, 78],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 3,[100, 93, 99, 5, 66],⟨areaIndex (2,5,7),true,(69809/500000)⟩⟩,
   .regular ⟨.polynomial 20,[101, 80, 0, 81, 4],⟨areaIndex (2,5,8),true,(59731/500000)⟩⟩, .regular ⟨.polynomial 8,[113, 1, 46, 13, 111, 102, 52],⟨areaIndex (1,4,7),true,(130313/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[92, 2, 86, 103, 47, 100, 53],⟨areaIndex (4,6,7),true,(23969/250000)⟩⟩, .regular ⟨.polynomial 21,[109, 82, 94, 96, 104, 12, 54],⟨areaIndex (4,7,9),true,(114829/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 2, 104],⟨areaIndex (1,2,4),true,(85643/250000)⟩⟩, .regular ⟨.polynomial 24,[105, 100, 2],⟨areaIndex (2,4,6),true,(70469/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(70469/250000)⟩, ⟨areaIndex (1,2,4),true,(85643/250000)⟩, ⟨areaIndex (4,7,9),true,(114829/1000000)⟩,
   ⟨areaIndex (4,6,7),true,(23969/250000)⟩, ⟨areaIndex (1,4,7),true,(130313/1000000)⟩, ⟨areaIndex (2,5,8),true,(59731/500000)⟩,
   ⟨areaIndex (2,5,7),true,(69809/500000)⟩, ⟨areaIndex (4,5,7),true,(4808/15625)⟩, ⟨areaIndex (3,5,9),true,(9349/25000)⟩,
   ⟨areaIndex (2,4,8),true,(4808/15625)⟩, ⟨areaIndex (4,5,7),false,(2028/3125)⟩, ⟨areaIndex (1,2,3),true,(305259/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 13,[11],⟨areaIndex (1,2,5),true,(305259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[80, 3, 123, 55, 133, 2, 120],⟨areaIndex (1,2,7),true,(119371/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[80, 111, 118, 0, 116, 11, 96],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[77, 10, 9, 109, 111, 96, 11],⟨areaIndex (3,7,9),true,(122639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[78, 91, 9, 13, 112, 97, 12],⟨areaIndex (3,8,9),true,(47767/250000)⟩⟩, .regular ⟨.polynomial 15,[3, 121, 114],⟨areaIndex (1,2,3),true,(305371/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[112, 106, 3],⟨areaIndex (2,4,8),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 18,[99, 2, 91],⟨areaIndex (3,5,9),true,(94267/250000)⟩⟩,
   .regular ⟨.polynomial 19,[95, 5, 94],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 8,[127, 15, 60, 8, 125, 116, 66],⟨areaIndex (1,4,7),true,(65193/500000)⟩⟩,
   .regular ⟨.polynomial 21,[122, 95, 107, 109, 117, 6, 67],⟨areaIndex (4,7,9),true,(28879/250000)⟩⟩, .regular ⟨.polynomial 22,[9, 1, 117],⟨areaIndex (1,2,4),true,(342757/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(342757/1000000)⟩, ⟨areaIndex (4,7,9),true,(28879/250000)⟩, ⟨areaIndex (1,4,7),true,(65193/500000)⟩,
   ⟨areaIndex (4,5,7),true,(76943/250000)⟩, ⟨areaIndex (3,5,9),true,(94267/250000)⟩, ⟨areaIndex (2,4,8),true,(76943/250000)⟩,
   ⟨areaIndex (1,2,3),true,(305371/1000000)⟩, ⟨areaIndex (3,8,9),true,(47767/250000)⟩, ⟨areaIndex (3,7,9),true,(122639/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(119371/1000000)⟩, ⟨areaIndex (1,2,5),true,(305259/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 13,[6],⟨areaIndex (1,2,5),true,(305371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[92, 2, 135, 67, 145, 1, 132],⟨areaIndex (1,2,7),true,(11939/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[92, 123, 130, 0, 128, 7, 108],⟨areaIndex (4,7,8),true,(6089/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[89, 6, 21, 121, 123, 108, 7],⟨areaIndex (3,7,9),true,(122967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[90, 103, 21, 9, 124, 109, 8],⟨areaIndex (3,8,9),true,(48043/250000)⟩⟩, .regular ⟨.polynomial 17,[123, 117, 2],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 18,[110, 1, 102],⟨areaIndex (3,5,9),true,(94543/250000)⟩⟩, .regular ⟨.polynomial 8,[137, 25, 70, 6, 135, 126, 76],⟨areaIndex (1,4,7),true,(65199/500000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 105, 117, 119, 127, 4, 77],⟨areaIndex (4,7,9),true,(115767/1000000)⟩⟩, .regular ⟨.polynomial 22,[7, 1, 127],⟨areaIndex (1,2,4),true,(85697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[101, 1, 144, 76, 154, 0, 141],⟨areaIndex (1,2,7),true,(119393/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[101, 132, 139, 0, 137, 5, 117],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(121781/1000000)⟩, ⟨areaIndex (1,2,7),true,(119393/1000000)⟩, ⟨areaIndex (1,2,4),true,(85697/250000)⟩,
   ⟨areaIndex (4,7,9),true,(115767/1000000)⟩, ⟨areaIndex (1,4,7),true,(65199/500000)⟩, ⟨areaIndex (3,5,9),true,(94543/250000)⟩,
   ⟨areaIndex (2,4,8),true,(15389/50000)⟩, ⟨areaIndex (3,8,9),true,(48043/250000)⟩, ⟨areaIndex (3,7,9),true,(122967/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(6089/50000)⟩, ⟨areaIndex (1,2,7),true,(11939/100000)⟩, ⟨areaIndex (1,2,5),true,(305371/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[98, 111, 29, 6, 132, 117, 5],⟨areaIndex (3,8,9),true,(2407/12500)⟩⟩, .regular ⟨.polynomial 17,[131, 125, 1],⟨areaIndex (2,4,8),true,(307781/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[118, 1, 110],⟨areaIndex (3,5,9),true,(1183/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[101, 114, 32, 1, 135, 120, 0],⟨areaIndex (3,8,9),true,(24087/125000)⟩⟩,
   .regular ⟨.polynomial 18,[120, 0, 112],⟨areaIndex (3,5,9),true,(47337/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[103, 116, 34, 3, 137, 122, 0],⟨areaIndex (3,8,9),true,(192743/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[122, 0, 114],⟨areaIndex (3,5,9),true,(378743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[105, 118, 36, 5, 139, 124, 0],⟨areaIndex (3,8,9),true,(4819/25000)⟩⟩,
   .regular ⟨.polynomial 18,[124, 0, 116],⟨areaIndex (3,5,9),true,(9469/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9469/25000)⟩, ⟨areaIndex (3,8,9),true,(4819/25000)⟩, ⟨areaIndex (3,5,9),true,(378743/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(192743/1000000)⟩, ⟨areaIndex (3,5,9),true,(47337/125000)⟩, ⟨areaIndex (3,8,9),true,(24087/125000)⟩,
   ⟨areaIndex (3,5,9),true,(1183/3125)⟩, ⟨areaIndex (2,4,8),true,(307781/1000000)⟩, ⟨areaIndex (3,8,9),true,(2407/12500)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (2,3,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(70469/250000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(9469/25000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state8.contains) = true := by decide +kernel
  intro e he
  exact hb9 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmlhStage0
