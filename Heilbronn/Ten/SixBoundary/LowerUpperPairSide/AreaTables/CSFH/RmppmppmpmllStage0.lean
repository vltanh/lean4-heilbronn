module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmppmppmpmLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(379167/1000000)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(788577/1000000)), ((212863/1000000),(117717/200000)), ((21133/200000),(679461/2000000)), ((89497/200000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(276621/500000))]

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
  [⟨areaIndex (3,5,9),false,(406069467/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (1,8,9),false,(3999897871/5000000000)⟩, ⟨areaIndex (1,5,8),false,(16429026153/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,8),false,(1447260664173/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(295789305763/500000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,6,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(664609917279/2000000000000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(7516714977/40000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(155507567359/1000000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (3999897871/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false false
      [((1),[1, 11]), ((1),[5, 10]), ((-1),[1, 5])] (16429026153/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1447260664173/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (664609917279/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,8) true true
      [((-1),[11]), ((1),[1, 11]), ((1),[3, 10]), ((-1),[1, 3])] (7516714977/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (155507567359/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨8,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 2 4 0 1 3 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 8 1 2 3 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,3,7,9)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (2,5,7,9)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (3,5,8,9)

def clause11 : Clause := [(relation11.index facts false).getD []]

def terms12 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation14 : Relation := .fan (1,2,3) 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .fan (2,4,8) 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .fan (2,5,9) 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .fan (3,5,9) 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .fan (4,5,7) 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 3 4 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (1,2,4,7)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 6 0 2 4 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 6 7 2 3 4 5

def clause23 : Clause := [(relation23.index facts false).getD []]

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
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   clause12_holds S hs,
   clause13_holds S hs,
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 33, 18],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 50, 63, 54, 13],⟨areaIndex (1,2,5),true,(139137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 34, 40, 39, 4],⟨areaIndex (2,4,9),true,(20613/200000)⟩⟩, .regular ⟨.polynomial 3,[40, 33, 39, 36, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 18, 36, 27, 4],⟨areaIndex (2,5,8),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 5,[52, 19, 49, 28, 9],⟨areaIndex (3,8,9),true,(66077/500000)⟩⟩,
   .regular ⟨.polynomial 6,[66, 54, 42, 70, 65, 56, 12],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 7,[71, 43, 55, 67, 68, 50, 12],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 24, 57, 38, 6, 29, 10],⟨areaIndex (1,7,8),true,(50301/500000)⟩⟩, .regular ⟨.polynomial 9,[1, 63, 29],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩,
   .regular ⟨.polynomial 10,[6, 39, 25],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 11,[34, 5, 25],⟨areaIndex (3,5,9),true,(159077/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(159077/500000)⟩, ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (0,3,9),true,(72323/250000)⟩,
   ⟨areaIndex (1,7,8),true,(50301/500000)⟩, ⟨areaIndex (0,3,7),true,(25823/250000)⟩, ⟨areaIndex (0,4,7),true,(2429/20000)⟩,
   ⟨areaIndex (3,8,9),true,(66077/500000)⟩, ⟨areaIndex (2,5,8),true,(5571/50000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20613/200000)⟩, ⟨areaIndex (1,2,5),true,(139137/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[65],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 13,[41],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[25, 50, 7, 73, 4, 52, 39],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[24, 0, 69, 7, 80, 68, 66],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[24, 34, 71, 73, 8, 43, 40],⟨areaIndex (3,7,8),true,(116527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[23, 57, 65, 1, 80, 77, 75],⟨areaIndex (0,4,7),true,(42429/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[24, 58, 66, 2, 64, 53, 44],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[22, 32, 64, 10, 69, 45, 44],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[6, 43, 15, 59, 6],⟨areaIndex (2,3,8),false,(35129/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[7, 44, 16, 60, 64, 22],⟨areaIndex (2,4,8),false,(33417/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[1, 5, 52, 62, 64, 17],⟨areaIndex (2,5,7),true,(26653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[24, 42, 0, 59, 61, 48, 11],⟨areaIndex (3,7,9),true,(7297/62500)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(7297/62500)⟩, ⟨areaIndex (2,5,7),true,(26653/250000)⟩, ⟨areaIndex (2,4,8),false,(33417/50000)⟩,
   ⟨areaIndex (2,3,8),false,(35129/50000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (4,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(42429/200000)⟩, ⟨areaIndex (3,7,8),true,(116527/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,9),true,(113707/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[25, 42, 19, 59, 62, 49, 12],⟨areaIndex (3,8,9),true,(5133/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[3, 6, 55, 61, 62, 20],⟨areaIndex (2,5,7),true,(56037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[26, 40, 1, 49, 69, 27, 23],⟨areaIndex (2,4,8),false,(654311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[27, 41, 2, 50, 69, 16],⟨areaIndex (2,5,8),true,(5641/50000)⟩⟩,
   .regular ⟨.polynomial 14,[12, 76, 68],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 15,[65, 59, 10],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 59, 45],⟨areaIndex (2,5,9),true,(149037/500000)⟩⟩, .regular ⟨.polynomial 17,[54, 6, 45],⟨areaIndex (3,5,9),true,(21891/62500)⟩⟩,
   .regular ⟨.polynomial 18,[50, 13, 48],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩, .regular ⟨.polynomial 2,[76, 2, 71, 70, 19],⟨areaIndex (2,4,9),true,(55039/500000)⟩⟩,
   .regular ⟨.polynomial 3,[71, 64, 70, 6, 7],⟨areaIndex (2,5,7),true,(28669/250000)⟩⟩, .regular ⟨.polynomial 4,[77, 49, 4, 58, 35],⟨areaIndex (2,5,8),true,(28401/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(28401/250000)⟩, ⟨areaIndex (2,5,7),true,(28669/250000)⟩, ⟨areaIndex (2,4,9),true,(55039/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,9),true,(21891/62500)⟩, ⟨areaIndex (2,5,9),true,(149037/500000)⟩,
   ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (2,5,8),true,(5641/50000)⟩,
   ⟨areaIndex (2,4,8),false,(654311/1000000)⟩, ⟨areaIndex (2,5,7),true,(56037/500000)⟩, ⟨areaIndex (3,8,9),true,(5133/31250)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[86, 1, 16, 23, 84, 73, 22],⟨areaIndex (1,4,7),true,(30719/250000)⟩⟩, .regular ⟨.polynomial 20,[80, 52, 65, 66, 74, 13, 23],⟨areaIndex (4,7,9),true,(27753/250000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 1, 74],⟨areaIndex (1,2,4),true,(330851/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 68, 54],⟨areaIndex (2,5,9),true,(75169/250000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[48, 3, 95, 23, 106, 2, 92],⟨areaIndex (1,2,7),true,(29533/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[48, 82, 90, 0, 88, 12, 68],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[44, 10, 8, 79, 81, 68, 11],⟨areaIndex (3,7,9),true,(60069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[45, 62, 8, 14, 82, 69, 12],⟨areaIndex (3,8,9),true,(181689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 2, 75, 81, 82, 9],⟨areaIndex (2,5,7),true,(28697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[46, 60, 1, 69, 89, 47, 12],⟨areaIndex (2,4,8),false,(163377/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[47, 61, 2, 70, 89, 7],⟨areaIndex (2,5,8),true,(56951/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(56951/500000)⟩, ⟨areaIndex (2,4,8),false,(163377/250000)⟩, ⟨areaIndex (2,5,7),true,(28697/250000)⟩,
   ⟨areaIndex (3,8,9),true,(181689/1000000)⟩, ⟨areaIndex (3,7,9),true,(60069/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩,
   ⟨areaIndex (1,2,7),true,(29533/250000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (2,5,9),true,(75169/250000)⟩,
   ⟨areaIndex (1,2,4),true,(330851/1000000)⟩, ⟨areaIndex (4,7,9),true,(27753/250000)⟩, ⟨areaIndex (1,4,7),true,(30719/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 14,[6, 96, 88],⟨areaIndex (1,2,3),true,(76033/250000)⟩⟩, .regular ⟨.polynomial 15,[85, 79, 6],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 16,[4, 79, 65],⟨areaIndex (2,5,9),true,(75197/250000)⟩⟩, .regular ⟨.polynomial 17,[74, 6, 65],⟨areaIndex (3,5,9),true,(367689/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 9, 68],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩, .regular ⟨.polynomial 2,[96, 2, 91, 90, 39],⟨areaIndex (2,4,9),true,(3451/31250)⟩⟩,
   .regular ⟨.polynomial 3,[91, 84, 90, 6, 7],⟨areaIndex (2,5,7),true,(114971/1000000)⟩⟩, .regular ⟨.polynomial 4,[97, 69, 4, 78, 55],⟨areaIndex (2,5,8),true,(22783/200000)⟩⟩,
   .regular ⟨.polynomial 19,[106, 1, 36, 15, 104, 93, 42],⟨areaIndex (1,4,7),true,(125379/1000000)⟩⟩, .regular ⟨.polynomial 20,[100, 72, 85, 86, 94, 13, 43],⟨areaIndex (4,7,9),true,(113603/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 1, 94],⟨areaIndex (1,2,4),true,(336511/1000000)⟩⟩, .regular ⟨.polynomial 10,[4, 88, 74],⟨areaIndex (2,5,9),true,(300971/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(300971/1000000)⟩, ⟨areaIndex (1,2,4),true,(336511/1000000)⟩, ⟨areaIndex (4,7,9),true,(113603/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(125379/1000000)⟩, ⟨areaIndex (2,5,8),true,(22783/200000)⟩, ⟨areaIndex (2,5,7),true,(114971/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(3451/31250)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩, ⟨areaIndex (3,5,9),true,(367689/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(75197/250000)⟩, ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (1,2,3),true,(76033/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 12,[11],⟨areaIndex (1,2,5),true,(76033/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[68, 3, 115, 43, 126, 2, 112],⟨areaIndex (1,2,7),true,(11873/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[68, 102, 110, 0, 108, 12, 88],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[64, 10, 8, 99, 101, 88, 11],⟨areaIndex (3,7,9),true,(121977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[65, 82, 8, 14, 102, 89, 12],⟨areaIndex (3,8,9),true,(9437/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[18, 2, 95, 101, 102, 9],⟨areaIndex (2,5,7),true,(114973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[66, 80, 1, 89, 109, 67, 12],⟨areaIndex (2,4,8),false,(163367/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[67, 81, 2, 90, 109, 7],⟨areaIndex (2,5,8),true,(7121/62500)⟩⟩,
   .regular ⟨.polynomial 14,[6, 116, 108],⟨areaIndex (1,2,3),true,(30473/100000)⟩⟩, .regular ⟨.polynomial 15,[105, 99, 6],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 16,[4, 99, 85],⟨areaIndex (2,5,9),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 17,[94, 6, 85],⟨areaIndex (3,5,9),true,(18737/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(18737/50000)⟩, ⟨areaIndex (2,5,9),true,(300973/1000000)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩,
   ⟨areaIndex (1,2,3),true,(30473/100000)⟩, ⟨areaIndex (2,5,8),true,(7121/62500)⟩, ⟨areaIndex (2,4,8),false,(163367/250000)⟩,
   ⟨areaIndex (2,5,7),true,(114973/1000000)⟩, ⟨areaIndex (3,8,9),true,(9437/50000)⟩, ⟨areaIndex (3,7,9),true,(121977/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(7607/62500)⟩, ⟨areaIndex (1,2,7),true,(11873/100000)⟩, ⟨areaIndex (1,2,5),true,(76033/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[90, 9, 88],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩, .regular ⟨.polynomial 2,[116, 2, 111, 110, 59],⟨areaIndex (2,4,9),true,(13807/125000)⟩⟩,
   .regular ⟨.polynomial 3,[111, 104, 110, 6, 7],⟨areaIndex (2,5,7),true,(114983/1000000)⟩⟩, .regular ⟨.polynomial 19,[125, 0, 55, 14, 123, 112, 61],⟨areaIndex (1,4,7),true,(62867/500000)⟩⟩,
   .regular ⟨.polynomial 22,[136, 93, 6, 132, 133, 110, 86],⟨areaIndex (4,5,6),true,(125021/1000000)⟩⟩, .regular ⟨.polynomial 20,[120, 92, 105, 106, 114, 13, 63],⟨areaIndex (4,7,9),true,(11501/100000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 2, 114],⟨areaIndex (1,2,4),true,(42183/125000)⟩⟩, .regular ⟨.polynomial 10,[4, 108, 94],⟨areaIndex (2,5,9),true,(300983/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[11],⟨areaIndex (1,2,5),true,(30473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[88, 3, 135, 63, 146, 2, 132],⟨areaIndex (1,2,7),true,(118831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[88, 122, 130, 0, 128, 12, 108],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[84, 10, 8, 119, 121, 108, 11],⟨areaIndex (3,7,9),true,(122721/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(122721/1000000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩, ⟨areaIndex (1,2,7),true,(118831/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(30473/100000)⟩, ⟨areaIndex (2,5,9),true,(300983/1000000)⟩, ⟨areaIndex (1,2,4),true,(42183/125000)⟩,
   ⟨areaIndex (4,7,9),true,(11501/100000)⟩, ⟨areaIndex (4,5,6),true,(125021/1000000)⟩, ⟨areaIndex (1,4,7),true,(62867/500000)⟩,
   ⟨areaIndex (2,5,7),true,(114983/1000000)⟩, ⟨areaIndex (2,4,9),true,(13807/125000)⟩, ⟨areaIndex (4,5,7),true,(4808/15625)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[85, 102, 16, 14, 122, 109, 12],⟨areaIndex (3,8,9),true,(9567/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,5,6, false⟩,[18, 2, 115, 121, 119, 8, 102],⟨areaIndex (5,6,7),true,(97557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[86, 100, 1, 109, 129, 87, 12],⟨areaIndex (2,4,8),false,(130693/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[87, 101, 2, 110, 129, 7],⟨areaIndex (2,5,8),true,(113937/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 136, 128],⟨areaIndex (1,2,3),true,(304831/1000000)⟩⟩, .regular ⟨.polynomial 15,[125, 119, 6],⟨areaIndex (2,4,8),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 17,[113, 5, 104],⟨areaIndex (3,5,9),true,(18867/50000)⟩⟩, .regular ⟨.polynomial 18,[109, 8, 107],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 3,[129, 122, 128, 4, 5],⟨areaIndex (2,5,7),true,(14373/125000)⟩⟩, .regular ⟨.polynomial 19,[143, 0, 73, 12, 141, 130, 79],⟨areaIndex (1,4,7),true,(629/5000)⟩⟩,
   .regular ⟨.polynomial 23,[137, 8, 122, 125, 131, 116, 80],⟨areaIndex (4,6,7),true,(93433/1000000)⟩⟩, .regular ⟨.polynomial 20,[138, 110, 123, 124, 132, 11, 81],⟨areaIndex (4,7,9),true,(115579/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(115579/1000000)⟩, ⟨areaIndex (4,6,7),true,(93433/1000000)⟩, ⟨areaIndex (1,4,7),true,(629/5000)⟩,
   ⟨areaIndex (2,5,7),true,(14373/125000)⟩, ⟨areaIndex (4,5,7),true,(76943/250000)⟩, ⟨areaIndex (3,5,9),true,(18867/50000)⟩,
   ⟨areaIndex (2,4,8),true,(76943/250000)⟩, ⟨areaIndex (1,2,3),true,(304831/1000000)⟩, ⟨areaIndex (2,5,8),true,(113937/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(130693/200000)⟩, ⟨areaIndex (5,6,7),true,(97557/1000000)⟩, ⟨areaIndex (3,8,9),true,(9567/50000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[14, 2, 132],⟨areaIndex (1,2,4),true,(337631/1000000)⟩⟩, .regular ⟨.polynomial 24,[133, 128, 2],⟨areaIndex (2,4,6),true,(279433/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 127, 113],⟨areaIndex (2,5,9),true,(37623/125000)⟩⟩, .regular ⟨.polynomial 12,[10],⟨areaIndex (1,2,5),true,(304831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[107, 4, 154, 82, 165, 3, 151],⟨areaIndex (1,2,7),true,(118849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[107, 141, 149, 0, 147, 11, 127],⟨areaIndex (4,7,8),true,(6089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[103, 10, 9, 138, 140, 127, 11],⟨areaIndex (3,7,9),true,(24599/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[104, 121, 15, 13, 141, 128, 12],⟨areaIndex (3,8,9),true,(192267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[104, 118, 0, 127, 146, 5],⟨areaIndex (2,5,8),true,(56969/500000)⟩⟩, .regular ⟨.polynomial 15,[141, 135, 3],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 17,[129, 2, 120],⟨areaIndex (3,5,9),true,(378267/1000000)⟩⟩, .regular ⟨.polynomial 19,[157, 14, 87, 7, 155, 144, 93],⟨areaIndex (1,4,7),true,(31453/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(31453/250000)⟩, ⟨areaIndex (3,5,9),true,(378267/1000000)⟩, ⟨areaIndex (2,4,8),true,(15389/50000)⟩,
   ⟨areaIndex (2,5,8),true,(56969/500000)⟩, ⟨areaIndex (3,8,9),true,(192267/1000000)⟩, ⟨areaIndex (3,7,9),true,(24599/200000)⟩,
   ⟨areaIndex (4,7,8),true,(6089/50000)⟩, ⟨areaIndex (1,2,7),true,(118849/1000000)⟩, ⟨areaIndex (1,2,5),true,(304831/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(37623/125000)⟩, ⟨areaIndex (2,4,6),true,(279433/1000000)⟩, ⟨areaIndex (1,2,4),true,(337631/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[151, 123, 136, 137, 145, 5, 94],⟨areaIndex (4,7,9),true,(115789/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 1, 145],⟨areaIndex (1,2,4),true,(337661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 1, 164, 92, 175, 0, 161],⟨areaIndex (1,2,7),true,(29713/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[117, 151, 159, 0, 157, 5, 137],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[113, 130, 7, 6, 150, 137, 5],⟨areaIndex (3,8,9),true,(192593/1000000)⟩⟩, .regular ⟨.polynomial 15,[149, 143, 1],⟨areaIndex (2,4,8),true,(307781/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[137, 1, 128],⟨areaIndex (3,5,9),true,(378593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[116, 133, 10, 1, 153, 140, 0],⟨areaIndex (3,8,9),true,(192707/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[139, 0, 130],⟨areaIndex (3,5,9),true,(378707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[118, 135, 12, 3, 155, 142, 0],⟨areaIndex (3,8,9),true,(192747/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[141, 0, 132],⟨areaIndex (3,5,9),true,(378747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[120, 137, 14, 5, 157, 144, 0],⟨areaIndex (3,8,9),true,(192761/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(192761/1000000)⟩, ⟨areaIndex (3,5,9),true,(378747/1000000)⟩, ⟨areaIndex (3,8,9),true,(192747/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(378707/1000000)⟩, ⟨areaIndex (3,8,9),true,(192707/1000000)⟩, ⟨areaIndex (3,5,9),true,(378593/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(307781/1000000)⟩, ⟨areaIndex (3,8,9),true,(192593/1000000)⟩, ⟨areaIndex (4,7,8),true,(121781/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(29713/250000)⟩, ⟨areaIndex (1,2,4),true,(337661/1000000)⟩, ⟨areaIndex (4,7,9),true,(115789/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[143, 0, 134],⟨areaIndex (3,5,9),true,(378761/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378761/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (2,3,6),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,6),true,(279433/1000000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(378761/1000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hsub : exported.all (state10.contains) = true := by decide +kernel
  intro e he
  exact hb11 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmllStage0
