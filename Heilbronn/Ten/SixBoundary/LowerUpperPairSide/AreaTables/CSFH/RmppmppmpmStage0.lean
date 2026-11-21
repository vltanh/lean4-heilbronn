module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(20467/31250)), ((21139/200000),(201211/500000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(907/1000)), ((22883/40000),(881577/1000000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((513/1250),(788577/1000000)), ((2563/12500),(117717/200000)), ((21133/200000),(143449/250000)), ((220693/500000),(223627/250000)), ((365581/500000),(1)), ((119863/1000000),(566703/1000000))]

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(406069467/500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩,
   ⟨areaIndex (1,8,9),false,(79997997803/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,3),false,(47273554977/62500000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(15356153461/125000000000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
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
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (79997997803/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (47273554977/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15356153461/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation5 : Relation := .six 0 9 1 3 5 7

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 0 2 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 5 7 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 4 0 1 3 7

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 2 4 3 5 8 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 2 5 1 3 4 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 3 5 2 4 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .affine (0,3,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (3,5,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (4,5,8,9)

def clause16 : Clause := [(relation16.index facts false).getD []]

def terms17 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,5,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (1,2,3) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (1,3,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .fan (2,4,8) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (2,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (3,5,7) 8

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (3,5,9) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (4,5,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 2 5 0 3 4 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 4 8 2 3 5 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 2 4 5

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,7,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (1,2,4,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,8,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,3,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 30, 16],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 1,[61, 44, 58, 47, 12],⟨areaIndex (1,2,5),true,(54411/500000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 31, 36, 35, 4],⟨areaIndex (2,4,9),true,(20613/200000)⟩⟩, .regular ⟨.polynomial 3,[36, 31, 35, 33, 2],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[41, 17, 33, 24, 4],⟨areaIndex (2,5,8),true,(5571/50000)⟩⟩, .regular ⟨.polynomial 5,[48, 52, 26, 60, 47, 53, 14],⟨areaIndex (1,5,7),true,(137533/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 48, 38, 65, 59, 50, 12],⟨areaIndex (0,4,7),true,(2429/20000)⟩⟩, .regular ⟨.polynomial 7,[21, 66, 54, 50, 55, 49, 11],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[67, 40, 50, 62, 64, 46, 13],⟨areaIndex (0,3,7),true,(25823/250000)⟩⟩, .regular ⟨.polynomial 9,[29, 6, 22, 47, 28, 40, 10],⟨areaIndex (3,8,9),true,(55831/500000)⟩⟩,
   .regular ⟨.polynomial 10,[54, 6, 34, 8, 52, 43, 12],⟨areaIndex (1,4,7),true,(96971/1000000)⟩⟩, .regular ⟨.polynomial 11,[42, 30, 37, 36, 8, 31, 13],⟨areaIndex (4,8,9),true,(119743/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(119743/1000000)⟩, ⟨areaIndex (1,4,7),true,(96971/1000000)⟩, ⟨areaIndex (3,8,9),true,(55831/500000)⟩,
   ⟨areaIndex (0,3,7),true,(25823/250000)⟩, ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (0,4,7),true,(2429/20000)⟩,
   ⟨areaIndex (1,5,7),true,(137533/1000000)⟩, ⟨areaIndex (2,5,8),true,(5571/50000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(20613/200000)⟩, ⟨areaIndex (1,2,5),true,(54411/500000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[3, 59, 30],⟨areaIndex (0,3,9),true,(72323/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 60, 27],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[10, 41, 28],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 5, 28],⟨areaIndex (3,5,9),true,(148831/500000)⟩⟩,
   .regular ⟨.polynomial 16,[32, 4, 29],⟨areaIndex (4,5,9),true,(305743/1000000)⟩⟩, .regular ⟨.polynomial 17,[50],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 18,[1],⟨areaIndex (2,5,9),false,(694257/1000000)⟩⟩, .regular ⟨.polynomial 18,[4],⟨areaIndex (4,5,9),false,(708777/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[45],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .regular ⟨.polynomial 20,[67],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 21,[73],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 22,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(708777/1000000)⟩, ⟨areaIndex (2,5,9),false,(694257/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (4,5,9),true,(305743/1000000)⟩, ⟨areaIndex (3,5,9),true,(148831/500000)⟩,
   ⟨areaIndex (2,5,9),true,(291223/1000000)⟩, ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,9),true,(72323/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[34, 56, 17, 77, 11, 58, 46],⟨areaIndex (3,7,9),true,(113707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[34, 0, 72, 16, 85, 71, 70],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[34, 42, 75, 76, 82, 15, 20],⟨areaIndex (1,7,8),true,(98813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[35, 43, 76, 77, 18, 51, 48],⟨areaIndex (3,7,8),true,(116527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[34, 64, 70, 2, 86, 82, 80],⟨areaIndex (0,4,7),true,(2353/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[35, 65, 71, 3, 69, 60, 52],⟨areaIndex (4,7,8),true,(4717/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[35, 62, 19, 4, 71, 64, 52],⟨areaIndex (3,7,9),true,(57647/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[34, 43, 70, 4, 75, 54, 53],⟨areaIndex (3,4,7),true,(20227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 52, 27, 67, 92, 91, 89],⟨areaIndex (0,1,8),true,(25653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 53, 28, 68, 9],⟨areaIndex (2,3,8),false,(35129/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 54, 29, 69, 72, 35],⟨areaIndex (2,4,8),false,(33417/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 7, 63, 71, 95, 94, 2],⟨areaIndex (0,1,7),true,(10463/100000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(10463/100000)⟩, ⟨areaIndex (2,4,8),false,(33417/50000)⟩, ⟨areaIndex (2,3,8),false,(35129/50000)⟩,
   ⟨areaIndex (0,1,8),true,(25653/250000)⟩, ⟨areaIndex (3,4,7),true,(20227/200000)⟩, ⟨areaIndex (3,7,9),true,(57647/500000)⟩,
   ⟨areaIndex (4,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,4,7),true,(2353/12500)⟩, ⟨areaIndex (3,7,8),true,(116527/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(98813/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(113707/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 8, 64, 72, 73, 31],⟨areaIndex (2,5,7),true,(26653/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[38, 54, 0, 69, 13, 62],⟨areaIndex (3,5,7),false,(138077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[39, 54, 33, 69, 20, 19],⟨areaIndex (2,8,9),false,(142987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[40, 55, 34, 70, 73, 61, 23],⟨areaIndex (3,8,9),true,(157771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 10, 68, 72, 73, 35],⟨areaIndex (2,5,7),true,(56037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 53, 68, 69, 18, 90, 27],⟨areaIndex (0,5,7),true,(161057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 57, 14, 62, 101, 99, 6],⟨areaIndex (0,1,8),true,(105107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[22, 56, 3, 63, 19, 77],⟨areaIndex (2,3,8),false,(681689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[24, 57, 32, 60, 45, 41],⟨areaIndex (2,4,8),false,(636707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[25, 58, 33, 61, 78, 30],⟨areaIndex (2,5,8),true,(129273/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 93, 60],⟨areaIndex (0,5,9),true,(347057/1000000)⟩⟩, .regular ⟨.polynomial 24,[21, 89, 83],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,5,9),true,(347057/1000000)⟩, ⟨areaIndex (2,5,8),true,(129273/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(636707/1000000)⟩, ⟨areaIndex (2,3,8),false,(681689/1000000)⟩, ⟨areaIndex (0,1,8),true,(105107/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(161057/1000000)⟩, ⟨areaIndex (2,5,7),true,(56037/500000)⟩, ⟨areaIndex (3,8,9),true,(157771/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(142987/250000)⟩, ⟨areaIndex (3,5,7),false,(138077/200000)⟩, ⟨areaIndex (2,5,7),true,(26653/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[90, 87, 17],⟨areaIndex (1,3,9),true,(150647/500000)⟩⟩, .regular ⟨.polynomial 26,[81, 77, 19],⟨areaIndex (2,4,8),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 77, 64],⟨areaIndex (2,5,9),true,(149037/500000)⟩⟩, .regular ⟨.polynomial 28,[71, 23, 66],⟨areaIndex (3,5,7),true,(302527/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[72, 12, 65],⟨areaIndex (3,5,9),true,(343771/1000000)⟩⟩, .regular ⟨.polynomial 30,[69, 23, 68],⟨areaIndex (4,5,7),true,(12157/40000)⟩⟩,
   .regular ⟨.polynomial 2,[92, 3, 88, 87, 30],⟨areaIndex (2,4,9),true,(55039/500000)⟩⟩, .regular ⟨.polynomial 3,[88, 83, 87, 9, 10],⟨areaIndex (2,5,7),true,(481/4000)⟩⟩,
   .regular ⟨.polynomial 31,[89, 69, 5, 72, 36],⟨areaIndex (2,5,8),true,(130171/1000000)⟩⟩, .regular ⟨.polynomial 8,[116, 89, 99, 111, 21, 95, 62],⟨areaIndex (0,3,7),true,(105067/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[110, 1, 81, 35, 108, 95, 59],⟨areaIndex (0,3,8),true,(7549/62500)⟩⟩, .regular ⟨.polynomial 10,[103, 3, 27, 37, 101, 92, 35],⟨areaIndex (1,4,7),true,(61939/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(61939/500000)⟩, ⟨areaIndex (0,3,8),true,(7549/62500)⟩, ⟨areaIndex (0,3,7),true,(105067/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(130171/1000000)⟩, ⟨areaIndex (2,5,7),true,(481/4000)⟩, ⟨areaIndex (2,4,9),true,(55039/500000)⟩,
   ⟨areaIndex (4,5,7),true,(12157/40000)⟩, ⟨areaIndex (3,5,9),true,(343771/1000000)⟩, ⟨areaIndex (3,5,7),true,(302527/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(149037/500000)⟩, ⟨areaIndex (2,4,8),true,(12157/40000)⟩, ⟨areaIndex (1,3,9),true,(150647/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[7, 10, 9, 83, 94, 76, 36],⟨areaIndex (4,8,9),true,(38823/250000)⟩⟩, .regular ⟨.polynomial 34,[115, 76, 112, 89, 38, 31, 62],⟨areaIndex (0,7,8),true,(63551/500000)⟩⟩,
   .regular ⟨.polynomial 35,[100, 76, 87, 89, 95, 31, 38],⟨areaIndex (4,7,9),true,(13737/125000)⟩⟩, .regular ⟨.polynomial 36,[1, 110, 75],⟨areaIndex (0,8,9),true,(156551/500000)⟩⟩,
   .regular ⟨.polynomial 37,[38, 4, 96],⟨areaIndex (1,2,4),true,(331853/1000000)⟩⟩, .regular ⟨.polynomial 14,[9, 92, 79],⟨areaIndex (2,5,9),true,(49/160)⟩⟩,
   .regular ⟨.polynomial 16,[82, 5, 79],⟨areaIndex (4,5,9),true,(85323/250000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(164677/250000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(111/160)⟩⟩, .regular ⟨.polynomial 20,[21],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[78, 86, 119, 120, 12, 38, 18],⟨areaIndex (3,7,8),true,(25149/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 8, 118, 42, 131, 6, 116],⟨areaIndex (1,2,7),true,(59119/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(59119/500000)⟩, ⟨areaIndex (3,7,8),true,(25149/200000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩,
   ⟨areaIndex (4,5,9),false,(111/160)⟩, ⟨areaIndex (2,5,9),false,(164677/250000)⟩, ⟨areaIndex (4,5,9),true,(85323/250000)⟩,
   ⟨areaIndex (2,5,9),true,(49/160)⟩, ⟨areaIndex (1,2,4),true,(331853/1000000)⟩, ⟨areaIndex (0,8,9),true,(156551/500000)⟩,
   ⟨areaIndex (4,7,9),true,(13737/125000)⟩, ⟨areaIndex (0,7,8),true,(63551/500000)⟩, ⟨areaIndex (4,8,9),true,(38823/250000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[78, 108, 114, 0, 112, 22, 95],⟨areaIndex (4,7,8),true,(24253/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[78, 105, 13, 1, 24, 107, 95],⟨areaIndex (3,7,9),true,(58983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[78, 0, 113, 116, 31, 15, 10],⟨areaIndex (0,7,8),true,(134657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[31, 4, 103, 111, 135, 134, 32],⟨areaIndex (0,1,7),true,(105327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[77, 22, 20, 108, 52, 101],⟨areaIndex (3,5,7),false,(134983/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[78, 23, 21, 109, 111, 99, 24],⟨areaIndex (3,7,9),true,(59727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[79, 94, 21, 28, 60, 10],⟨areaIndex (2,8,9),false,(26857/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 95, 22, 29, 113, 101, 26],⟨areaIndex (3,8,9),true,(179453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[35, 7, 108, 112, 113, 23],⟨areaIndex (2,5,7),true,(120381/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[2, 93, 108, 109, 58, 130, 34],⟨areaIndex (0,5,7),true,(169191/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 97, 11, 102, 141, 139, 6],⟨areaIndex (0,1,8),true,(105481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 96, 22, 99, 84, 28],⟨areaIndex (2,4,8),false,(630463/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(630463/1000000)⟩, ⟨areaIndex (0,1,8),true,(105481/1000000)⟩, ⟨areaIndex (0,5,7),true,(169191/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(120381/1000000)⟩, ⟨areaIndex (3,8,9),true,(179453/1000000)⟩, ⟨areaIndex (2,8,9),false,(26857/50000)⟩,
   ⟨areaIndex (3,7,9),true,(59727/500000)⟩, ⟨areaIndex (3,5,7),false,(134983/200000)⟩, ⟨areaIndex (0,1,7),true,(105327/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134657/1000000)⟩, ⟨areaIndex (3,7,9),true,(58983/500000)⟩, ⟨areaIndex (4,7,8),true,(24253/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 97, 23, 100, 117, 18],⟨areaIndex (2,5,8),true,(134087/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 98, 24, 101, 67, 17],⟨areaIndex (2,8,9),false,(130781/250000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 133, 100],⟨areaIndex (0,5,9),true,(355191/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 134, 99],⟨areaIndex (0,8,9),true,(320657/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16, 130, 124],⟨areaIndex (1,2,3),true,(152119/500000)⟩⟩, .regular ⟨.polynomial 26,[121, 117, 16],⟨areaIndex (2,4,8),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 117, 104],⟨areaIndex (2,5,9),true,(306381/1000000)⟩⟩, .regular ⟨.polynomial 28,[111, 20, 106],⟨areaIndex (3,5,7),true,(62349/200000)⟩⟩,
   .regular ⟨.polynomial 29,[112, 12, 105],⟨areaIndex (3,5,9),true,(365453/1000000)⟩⟩, .regular ⟨.polynomial 30,[109, 20, 108],⟨areaIndex (4,5,7),true,(61453/200000)⟩⟩,
   .regular ⟨.polynomial 2,[132, 3, 128, 127, 70],⟨areaIndex (2,4,9),true,(55581/500000)⟩⟩, .regular ⟨.polynomial 3,[128, 123, 127, 10, 11],⟨areaIndex (2,5,7),true,(122151/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(122151/1000000)⟩, ⟨areaIndex (2,4,9),true,(55581/500000)⟩, ⟨areaIndex (4,5,7),true,(61453/200000)⟩,
   ⟨areaIndex (3,5,9),true,(365453/1000000)⟩, ⟨areaIndex (3,5,7),true,(62349/200000)⟩, ⟨areaIndex (2,5,9),true,(306381/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61453/200000)⟩, ⟨areaIndex (1,2,3),true,(152119/500000)⟩, ⟨areaIndex (0,8,9),true,(320657/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(355191/1000000)⟩, ⟨areaIndex (2,8,9),false,(130781/250000)⟩, ⟨areaIndex (2,5,8),true,(134087/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[129, 109, 5, 112, 27],⟨areaIndex (2,5,8),true,(26821/200000)⟩⟩, .regular ⟨.polynomial 8,[156, 129, 139, 151, 21, 135, 102],⟨areaIndex (0,3,7),true,(105173/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[150, 1, 121, 75, 148, 135, 99],⟨areaIndex (0,3,8),true,(30333/250000)⟩⟩, .regular ⟨.polynomial 10,[143, 3, 67, 29, 141, 132, 75],⟨areaIndex (1,4,7),true,(12667/100000)⟩⟩,
   .regular ⟨.polynomial 33,[7, 10, 9, 123, 134, 116, 76],⟨areaIndex (4,8,9),true,(32951/200000)⟩⟩, .regular ⟨.polynomial 35,[139, 115, 126, 128, 134, 23, 77],⟨areaIndex (4,7,9),true,(113079/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[30, 2, 134],⟨areaIndex (1,2,4),true,(84477/250000)⟩⟩, .regular ⟨.polynomial 39,[79, 6, 123],⟨areaIndex (2,3,8),false,(135979/200000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 131, 118],⟨areaIndex (2,5,9),true,(308151/1000000)⟩⟩, .regular ⟨.polynomial 16,[121, 4, 118],⟨areaIndex (4,5,9),true,(70151/200000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(129849/200000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(691849/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(691849/1000000)⟩, ⟨areaIndex (2,5,9),false,(129849/200000)⟩, ⟨areaIndex (4,5,9),true,(70151/200000)⟩,
   ⟨areaIndex (2,5,9),true,(308151/1000000)⟩, ⟨areaIndex (2,3,8),false,(135979/200000)⟩, ⟨areaIndex (1,2,4),true,(84477/250000)⟩,
   ⟨areaIndex (4,7,9),true,(113079/1000000)⟩, ⟨areaIndex (4,8,9),true,(32951/200000)⟩, ⟨areaIndex (1,4,7),true,(12667/100000)⟩,
   ⟨areaIndex (0,3,8),true,(30333/250000)⟩, ⟨areaIndex (0,3,7),true,(105173/1000000)⟩, ⟨areaIndex (2,5,8),true,(26821/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[19],⟨areaIndex (1,2,5),true,(152119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[117, 125, 158, 159, 11, 77, 17],⟨areaIndex (3,7,8),true,(63431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[117, 8, 157, 81, 170, 7, 155],⟨areaIndex (1,2,7),true,(59439/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[117, 147, 153, 0, 151, 21, 134],⟨areaIndex (4,7,8),true,(7607/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[116, 34, 151, 154, 29, 13, 24],⟨areaIndex (0,7,8),true,(68001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[9, 3, 141, 149, 173, 172, 30],⟨areaIndex (0,1,7),true,(10541/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[115, 20, 18, 146, 90, 139],⟨areaIndex (3,5,7),false,(672759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[116, 21, 19, 147, 149, 137, 22],⟨areaIndex (3,7,9),true,(121741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[117, 132, 19, 26, 150, 138, 23],⟨areaIndex (3,8,9),true,(4699/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[33, 5, 145, 149, 150, 20],⟨areaIndex (2,5,7),true,(61077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[32, 130, 145, 146, 95, 167, 31],⟨areaIndex (0,5,7),true,(86339/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 134, 9, 139, 178, 176, 5],⟨areaIndex (0,1,8),true,(26383/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(26383/250000)⟩, ⟨areaIndex (0,5,7),true,(86339/500000)⟩, ⟨areaIndex (2,5,7),true,(61077/500000)⟩,
   ⟨areaIndex (3,8,9),true,(4699/25000)⟩, ⟨areaIndex (3,7,9),true,(121741/1000000)⟩, ⟨areaIndex (3,5,7),false,(672759/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10541/100000)⟩, ⟨areaIndex (0,7,8),true,(68001/500000)⟩, ⟨areaIndex (4,7,8),true,(7607/62500)⟩,
   ⟨areaIndex (1,2,7),true,(59439/500000)⟩, ⟨areaIndex (3,7,8),true,(63431/500000)⟩, ⟨areaIndex (1,2,5),true,(152119/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 133, 19, 136, 121, 25],⟨areaIndex (2,4,8),false,(629627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[13, 134, 20, 137, 154, 16],⟨areaIndex (2,5,8),true,(134711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[14, 135, 21, 138, 104, 15],⟨areaIndex (2,8,9),false,(515833/1000000)⟩⟩, .regular ⟨.polynomial 23,[4, 170, 137],⟨areaIndex (0,5,9),true,(179339/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 171, 136],⟨areaIndex (0,8,9),true,(161001/500000)⟩⟩, .regular ⟨.polynomial 24,[14, 167, 161],⟨areaIndex (1,2,3),true,(152439/500000)⟩⟩,
   .regular ⟨.polynomial 40,[102, 4, 146],⟨areaIndex (2,3,8),false,(679289/1000000)⟩⟩, .regular ⟨.polynomial 26,[159, 155, 15],⟨areaIndex (2,4,8),true,(4808/15625)⟩⟩,
   .regular ⟨.polynomial 27,[10, 155, 142],⟨areaIndex (2,5,9),true,(154077/500000)⟩⟩, .regular ⟨.polynomial 28,[149, 19, 144],⟨areaIndex (3,5,7),true,(156431/500000)⟩⟩,
   .regular ⟨.polynomial 29,[150, 13, 143],⟨areaIndex (3,5,9),true,(9349/25000)⟩⟩, .regular ⟨.polynomial 30,[147, 19, 146],⟨areaIndex (4,5,7),true,(4808/15625)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(4808/15625)⟩, ⟨areaIndex (3,5,9),true,(9349/25000)⟩, ⟨areaIndex (3,5,7),true,(156431/500000)⟩,
   ⟨areaIndex (2,5,9),true,(154077/500000)⟩, ⟨areaIndex (2,4,8),true,(4808/15625)⟩, ⟨areaIndex (2,3,8),false,(679289/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(152439/500000)⟩, ⟨areaIndex (0,8,9),true,(161001/500000)⟩, ⟨areaIndex (0,5,9),true,(179339/500000)⟩,
   ⟨areaIndex (2,8,9),false,(515833/1000000)⟩, ⟨areaIndex (2,5,8),true,(134711/1000000)⟩, ⟨areaIndex (2,4,8),false,(629627/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 2,[170, 3, 166, 165, 108],⟨areaIndex (2,4,9),true,(55697/500000)⟩⟩, .regular ⟨.polynomial 3,[166, 161, 165, 11, 12],⟨areaIndex (2,5,7),true,(61203/500000)⟩⟩,
   .regular ⟨.polynomial 8,[193, 166, 176, 188, 20, 172, 139],⟨areaIndex (0,3,7),true,(52593/500000)⟩⟩, .regular ⟨.polynomial 32,[187, 13, 158, 112, 185, 172, 136],⟨areaIndex (0,3,8),true,(15177/125000)⟩⟩,
   .regular ⟨.polynomial 10,[180, 2, 104, 27, 178, 169, 112],⟨areaIndex (1,4,7),true,(127079/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 9, 8, 160, 171, 153, 113],⟨areaIndex (4,8,9),true,(168003/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[176, 152, 163, 165, 171, 22, 114],⟨areaIndex (4,7,9),true,(114829/1000000)⟩⟩, .regular ⟨.polynomial 37,[28, 2, 171],⟨areaIndex (1,2,4),true,(338957/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 167, 154],⟨areaIndex (2,5,9),true,(154203/500000)⟩⟩, .regular ⟨.polynomial 16,[157, 3, 154],⟨areaIndex (4,5,9),true,(354003/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(645997/1000000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(345797/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(345797/500000)⟩, ⟨areaIndex (2,5,9),false,(645997/1000000)⟩, ⟨areaIndex (4,5,9),true,(354003/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(154203/500000)⟩, ⟨areaIndex (1,2,4),true,(338957/1000000)⟩, ⟨areaIndex (4,7,9),true,(114829/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(168003/1000000)⟩, ⟨areaIndex (1,4,7),true,(127079/1000000)⟩, ⟨areaIndex (0,3,8),true,(15177/125000)⟩,
   ⟨areaIndex (0,3,7),true,(52593/500000)⟩, ⟨areaIndex (2,5,7),true,(61203/500000)⟩, ⟨areaIndex (2,4,9),true,(55697/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 20,[18],⟨areaIndex (1,2,5),true,(152439/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[153, 161, 194, 195, 10, 113, 15],⟨areaIndex (3,7,8),true,(63499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[153, 7, 193, 117, 206, 6, 191],⟨areaIndex (1,2,7),true,(118989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[153, 183, 189, 0, 187, 19, 170],⟨areaIndex (4,7,8),true,(30443/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[152, 32, 187, 190, 28, 12, 23],⟨areaIndex (0,7,8),true,(136229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[22, 3, 177, 185, 209, 208, 29],⟨areaIndex (0,1,7),true,(105429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[151, 18, 16, 182, 126, 175],⟨areaIndex (3,5,7),false,(67247/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[152, 19, 17, 183, 185, 173, 20],⟨areaIndex (3,7,9),true,(122639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[153, 168, 30, 24, 186, 174, 21],⟨areaIndex (3,8,9),true,(47767/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[30, 165, 180, 181, 130, 202, 29],⟨areaIndex (0,5,7),true,(174433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 169, 8, 174, 213, 211, 4],⟨areaIndex (0,1,8),true,(5277/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 168, 17, 171, 156, 22],⟨areaIndex (2,4,8),false,(629503/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(629503/1000000)⟩, ⟨areaIndex (0,1,8),true,(5277/50000)⟩, ⟨areaIndex (0,5,7),true,(174433/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(47767/250000)⟩, ⟨areaIndex (3,7,9),true,(122639/1000000)⟩, ⟨areaIndex (3,5,7),false,(67247/100000)⟩,
   ⟨areaIndex (0,1,7),true,(105429/1000000)⟩, ⟨areaIndex (0,7,8),true,(136229/1000000)⟩, ⟨areaIndex (4,7,8),true,(30443/250000)⟩,
   ⟨areaIndex (1,2,7),true,(118989/1000000)⟩, ⟨areaIndex (3,7,8),true,(63499/500000)⟩, ⟨areaIndex (1,2,5),true,(152439/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 169, 18, 172, 189, 15],⟨areaIndex (2,5,8),true,(26959/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 170, 19, 173, 139, 14],⟨areaIndex (2,8,9),false,(513409/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 205, 172],⟨areaIndex (0,5,9),true,(360433/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 206, 171],⟨areaIndex (0,8,9),true,(322229/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[13, 202, 196],⟨areaIndex (1,2,3),true,(304989/1000000)⟩⟩, .regular ⟨.polynomial 40,[137, 4, 181],⟨areaIndex (2,3,8),false,(135841/200000)⟩⟩,
   .regular ⟨.polynomial 26,[194, 190, 14],⟨areaIndex (2,4,8),true,(76943/250000)⟩⟩, .regular ⟨.polynomial 28,[183, 17, 178],⟨areaIndex (3,5,7),true,(156499/500000)⟩⟩,
   .regular ⟨.polynomial 29,[184, 11, 177],⟨areaIndex (3,5,9),true,(94267/250000)⟩⟩, .regular ⟨.polynomial 30,[181, 17, 180],⟨areaIndex (4,5,7),true,(76943/250000)⟩⟩,
   .regular ⟨.polynomial 2,[204, 25, 200, 199, 142],⟨areaIndex (2,4,9),true,(111427/1000000)⟩⟩, .regular ⟨.polynomial 3,[200, 195, 199, 10, 11],⟨areaIndex (2,5,7),true,(61221/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(61221/500000)⟩, ⟨areaIndex (2,4,9),true,(111427/1000000)⟩, ⟨areaIndex (4,5,7),true,(76943/250000)⟩,
   ⟨areaIndex (3,5,9),true,(94267/250000)⟩, ⟨areaIndex (3,5,7),true,(156499/500000)⟩, ⟨areaIndex (2,4,8),true,(76943/250000)⟩,
   ⟨areaIndex (2,3,8),false,(135841/200000)⟩, ⟨areaIndex (1,2,3),true,(304989/1000000)⟩, ⟨areaIndex (0,8,9),true,(322229/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(360433/1000000)⟩, ⟨areaIndex (2,8,9),false,(513409/1000000)⟩, ⟨areaIndex (2,5,8),true,(26959/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[227, 200, 210, 222, 18, 206, 173],⟨areaIndex (0,3,7),true,(105189/1000000)⟩⟩, .regular ⟨.polynomial 32,[221, 12, 192, 146, 219, 206, 170],⟨areaIndex (0,3,8),true,(30357/250000)⟩⟩,
   .regular ⟨.polynomial 10,[214, 2, 138, 25, 212, 203, 146],⟨areaIndex (1,4,7),true,(127157/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 8, 30, 194, 205, 187, 147],⟨areaIndex (4,8,9),true,(42277/250000)⟩⟩,
   .regular ⟨.polynomial 35,[210, 186, 197, 199, 205, 20, 148],⟨areaIndex (4,7,9),true,(28879/250000)⟩⟩, .regular ⟨.polynomial 37,[26, 2, 205],⟨areaIndex (1,2,4),true,(169573/500000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 201, 188],⟨areaIndex (2,5,9),true,(154221/500000)⟩⟩, .regular ⟨.polynomial 16,[191, 3, 188],⟨areaIndex (4,5,9),true,(88777/250000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(161223/250000)⟩⟩, .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(345779/500000)⟩⟩,
   .regular ⟨.polynomial 20,[17],⟨areaIndex (1,2,5),true,(304989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[187, 195, 228, 229, 10, 147, 15],⟨areaIndex (3,7,8),true,(63507/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(63507/500000)⟩, ⟨areaIndex (1,2,5),true,(304989/1000000)⟩, ⟨areaIndex (4,5,9),false,(345779/500000)⟩,
   ⟨areaIndex (2,5,9),false,(161223/250000)⟩, ⟨areaIndex (4,5,9),true,(88777/250000)⟩, ⟨areaIndex (2,5,9),true,(154221/500000)⟩,
   ⟨areaIndex (1,2,4),true,(169573/500000)⟩, ⟨areaIndex (4,7,9),true,(28879/250000)⟩, ⟨areaIndex (4,8,9),true,(42277/250000)⟩,
   ⟨areaIndex (1,4,7),true,(127157/1000000)⟩, ⟨areaIndex (0,3,8),true,(30357/250000)⟩, ⟨areaIndex (0,3,7),true,(105189/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[187, 7, 227, 151, 240, 6, 225],⟨areaIndex (1,2,7),true,(119009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[187, 217, 223, 0, 221, 18, 204],⟨areaIndex (4,7,8),true,(6089/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[186, 30, 221, 224, 27, 12, 22],⟨areaIndex (0,7,8),true,(68133/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[21, 3, 211, 219, 243, 242, 28],⟨areaIndex (0,1,7),true,(105431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[185, 18, 16, 216, 160, 209],⟨areaIndex (3,5,7),false,(672429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[186, 19, 17, 217, 219, 207, 20],⟨areaIndex (3,7,9),true,(122967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[187, 202, 29, 23, 220, 208, 21],⟨areaIndex (3,8,9),true,(48043/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[29, 199, 214, 215, 164, 236, 28],⟨areaIndex (0,5,7),true,(35027/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 203, 8, 208, 247, 245, 4],⟨areaIndex (0,1,8),true,(105541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 202, 17, 205, 190, 22],⟨areaIndex (2,4,8),false,(314743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 203, 18, 206, 223, 15],⟨areaIndex (2,5,8),true,(134807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 204, 19, 207, 173, 14],⟨areaIndex (2,8,9),false,(256297/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(256297/500000)⟩, ⟨areaIndex (2,5,8),true,(134807/1000000)⟩, ⟨areaIndex (2,4,8),false,(314743/500000)⟩,
   ⟨areaIndex (0,1,8),true,(105541/1000000)⟩, ⟨areaIndex (0,5,7),true,(35027/200000)⟩, ⟨areaIndex (3,8,9),true,(48043/250000)⟩,
   ⟨areaIndex (3,7,9),true,(122967/1000000)⟩, ⟨areaIndex (3,5,7),false,(672429/1000000)⟩, ⟨areaIndex (0,1,7),true,(105431/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(68133/500000)⟩, ⟨areaIndex (4,7,8),true,(6089/50000)⟩, ⟨areaIndex (1,2,7),true,(119009/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[4, 239, 206],⟨areaIndex (0,5,9),true,(72227/200000)⟩⟩, .regular ⟨.polynomial 38,[10, 240, 205],⟨areaIndex (0,8,9),true,(161133/500000)⟩⟩,
   .regular ⟨.polynomial 26,[226, 222, 12],⟨areaIndex (2,4,8),true,(15389/50000)⟩⟩, .regular ⟨.polynomial 28,[215, 15, 210],⟨areaIndex (3,5,7),true,(156507/500000)⟩⟩,
   .regular ⟨.polynomial 29,[216, 9, 209],⟨areaIndex (3,5,9),true,(94543/250000)⟩⟩, .regular ⟨.polynomial 30,[213, 15, 212],⟨areaIndex (4,5,7),true,(15389/50000)⟩⟩,
   .regular ⟨.polynomial 2,[236, 23, 232, 231, 174],⟨areaIndex (2,4,9),true,(111431/1000000)⟩⟩, .regular ⟨.polynomial 3,[232, 227, 231, 8, 9],⟨areaIndex (2,5,7),true,(122447/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[252, 9, 223, 177, 250, 237, 201],⟨areaIndex (0,3,8),true,(12143/100000)⟩⟩, .regular ⟨.polynomial 10,[245, 1, 169, 22, 243, 234, 177],⟨areaIndex (1,4,7),true,(12717/100000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 7, 27, 225, 236, 218, 178],⟨areaIndex (4,8,9),true,(16949/100000)⟩⟩, .regular ⟨.polynomial 35,[241, 217, 228, 230, 236, 17, 179],⟨areaIndex (4,7,9),true,(115767/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(115767/1000000)⟩, ⟨areaIndex (4,8,9),true,(16949/100000)⟩, ⟨areaIndex (1,4,7),true,(12717/100000)⟩,
   ⟨areaIndex (0,3,8),true,(12143/100000)⟩, ⟨areaIndex (2,5,7),true,(122447/1000000)⟩, ⟨areaIndex (2,4,9),true,(111431/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(15389/50000)⟩, ⟨areaIndex (3,5,9),true,(94543/250000)⟩, ⟨areaIndex (3,5,7),true,(156507/500000)⟩,
   ⟨areaIndex (2,4,8),true,(15389/50000)⟩, ⟨areaIndex (0,8,9),true,(161133/500000)⟩, ⟨areaIndex (0,5,9),true,(72227/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 37,[23, 2, 236],⟨areaIndex (1,2,4),true,(339179/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 232, 219],⟨areaIndex (2,5,9),true,(308447/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[222, 3, 219],⟨areaIndex (4,5,9),true,(35549/100000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(64451/100000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(691553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[217, 225, 258, 259, 40, 177, 13],⟨areaIndex (3,7,8),true,(15877/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[217, 6, 257, 181, 270, 5, 255],⟨areaIndex (1,2,7),true,(29753/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[217, 247, 253, 0, 251, 16, 234],⟨areaIndex (4,7,8),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[216, 26, 251, 254, 23, 11, 18],⟨areaIndex (0,7,8),true,(8517/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[214, 15, 13, 245, 247, 235, 16],⟨areaIndex (3,7,9),true,(123083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[215, 230, 23, 19, 248, 236, 17],⟨areaIndex (3,8,9),true,(2407/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[23, 227, 242, 243, 192, 264, 22],⟨areaIndex (0,5,7),true,(175393/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(175393/1000000)⟩, ⟨areaIndex (3,8,9),true,(2407/12500)⟩, ⟨areaIndex (3,7,9),true,(123083/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(8517/62500)⟩, ⟨areaIndex (4,7,8),true,(121781/1000000)⟩, ⟨areaIndex (1,2,7),true,(29753/250000)⟩,
   ⟨areaIndex (3,7,8),true,(15877/125000)⟩, ⟨areaIndex (4,5,9),false,(691553/1000000)⟩, ⟨areaIndex (2,5,9),false,(64451/100000)⟩,
   ⟨areaIndex (4,5,9),true,(35549/100000)⟩, ⟨areaIndex (2,5,9),true,(308447/1000000)⟩, ⟨areaIndex (1,2,4),true,(339179/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[7, 229, 13, 232, 217, 17],⟨areaIndex (2,4,8),false,(629483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[8, 230, 14, 233, 250, 11],⟨areaIndex (2,5,8),true,(134809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[9, 231, 15, 234, 200, 10],⟨areaIndex (2,8,9),false,(256157/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 266, 233],⟨areaIndex (0,5,9),true,(361393/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 267, 232],⟨areaIndex (0,8,9),true,(10071/31250)⟩⟩, .regular ⟨.polynomial 40,[197, 3, 241],⟨areaIndex (2,3,8),false,(679191/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[254, 250, 10],⟨areaIndex (2,4,8),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 29,[243, 8, 236],⟨areaIndex (3,5,9),true,(1183/3125)⟩⟩,
   .regular ⟨.polynomial 30,[240, 12, 239],⟨areaIndex (4,5,7),true,(307781/1000000)⟩⟩, .regular ⟨.polynomial 3,[258, 253, 257, 7, 8],⟨areaIndex (2,5,7),true,(7653/62500)⟩⟩,
   .regular ⟨.polynomial 33,[2, 3, 20, 249, 260, 242, 202],⟨areaIndex (4,8,9),true,(169623/1000000)⟩⟩, .regular ⟨.polynomial 14,[1, 254, 241],⟨areaIndex (2,5,9),true,(9639/31250)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(9639/31250)⟩, ⟨areaIndex (4,8,9),true,(169623/1000000)⟩, ⟨areaIndex (2,5,7),true,(7653/62500)⟩,
   ⟨areaIndex (4,5,7),true,(307781/1000000)⟩, ⟨areaIndex (3,5,9),true,(1183/3125)⟩, ⟨areaIndex (2,4,8),true,(307781/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(679191/1000000)⟩, ⟨areaIndex (0,8,9),true,(10071/31250)⟩, ⟨areaIndex (0,5,9),true,(361393/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(256157/500000)⟩, ⟨areaIndex (2,5,8),true,(134809/1000000)⟩, ⟨areaIndex (2,4,8),false,(629483/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 16,[244, 1, 241],⟨areaIndex (4,5,9),true,(355623/1000000)⟩⟩, .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(644377/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[2],⟨areaIndex (4,5,9),false,(21611/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[235, 17, 270, 273, 42, 30, 10],⟨areaIndex (0,7,8),true,(136273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[10, 22, 260, 268, 292, 291, 43],⟨areaIndex (0,1,7),true,(13179/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[234, 8, 7, 265, 209, 258],⟨areaIndex (3,5,7),false,(336211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[235, 9, 8, 266, 268, 256, 10],⟨areaIndex (3,7,9),true,(30781/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[236, 251, 17, 12, 269, 257, 11],⟨areaIndex (3,8,9),true,(24087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[17, 248, 263, 264, 213, 285, 16],⟨areaIndex (0,5,7),true,(35097/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 252, 27, 257, 296, 294, 4],⟨areaIndex (0,1,8),true,(52771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[7, 251, 11, 254, 220, 8],⟨areaIndex (2,8,9),false,(512217/1000000)⟩⟩, .regular ⟨.polynomial 23,[2, 286, 253],⟨areaIndex (0,5,9),true,(72297/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(72297/200000)⟩, ⟨areaIndex (2,8,9),false,(512217/1000000)⟩, ⟨areaIndex (0,1,8),true,(52771/500000)⟩,
   ⟨areaIndex (0,5,7),true,(35097/200000)⟩, ⟨areaIndex (3,8,9),true,(24087/125000)⟩, ⟨areaIndex (3,7,9),true,(30781/250000)⟩,
   ⟨areaIndex (3,5,7),false,(336211/500000)⟩, ⟨areaIndex (0,1,7),true,(13179/125000)⟩, ⟨areaIndex (0,7,8),true,(136273/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(21611/31250)⟩, ⟨areaIndex (2,5,9),false,(644377/1000000)⟩, ⟨areaIndex (4,5,9),true,(355623/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 38,[8, 287, 252],⟨areaIndex (0,8,9),true,(322273/1000000)⟩⟩, .regular ⟨.polynomial 29,[261, 5, 254],⟨areaIndex (3,5,9),true,(47337/125000)⟩⟩,
   .regular ⟨.polynomial 33,[0, 19, 14, 265, 276, 258, 218],⟨areaIndex (4,8,9),true,(169669/1000000)⟩⟩, .regular ⟨.polynomial 16,[259, 0, 256],⟨areaIndex (4,5,9),true,(355669/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[0],⟨areaIndex (2,5,9),false,(644331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[249, 10, 284, 287, 7, 44, 4],⟨areaIndex (0,7,8),true,(68137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[247, 262, 28, 23, 280, 268, 4],⟨areaIndex (3,8,9),true,(192743/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[8, 259, 274, 275, 224, 296, 7],⟨areaIndex (0,5,7),true,(175517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[17, 261, 5, 264, 230, 3],⟨areaIndex (2,8,9),false,(512183/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 296, 263],⟨areaIndex (0,5,9),true,(361517/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[4, 297, 262],⟨areaIndex (0,8,9),true,(161137/500000)⟩⟩, .regular ⟨.polynomial 29,[271, 4, 264],⟨areaIndex (3,5,9),true,(378743/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(378743/1000000)⟩, ⟨areaIndex (0,8,9),true,(161137/500000)⟩, ⟨areaIndex (0,5,9),true,(361517/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(512183/1000000)⟩, ⟨areaIndex (0,5,7),true,(175517/1000000)⟩, ⟨areaIndex (3,8,9),true,(192743/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(68137/500000)⟩, ⟨areaIndex (2,5,9),false,(644331/1000000)⟩, ⟨areaIndex (4,5,9),true,(355669/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(169669/1000000)⟩, ⟨areaIndex (3,5,9),true,(47337/125000)⟩, ⟨areaIndex (0,8,9),true,(322273/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[253, 27, 26, 284, 286, 274, 0],⟨areaIndex (3,7,9),true,(123143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[254, 269, 35, 30, 287, 275, 1],⟨areaIndex (3,8,9),true,(4819/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[5, 266, 281, 282, 231, 303, 4],⟨areaIndex (0,5,7),true,(175529/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 302, 269],⟨areaIndex (0,5,9),true,(361529/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[298, 295, 3],⟨areaIndex (1,3,9),true,(309143/1000000)⟩⟩, .regular ⟨.polynomial 29,[277, 3, 270],⟨areaIndex (3,5,9),true,(9469/25000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9469/25000)⟩, ⟨areaIndex (1,3,9),true,(309143/1000000)⟩, ⟨areaIndex (0,5,9),true,(361529/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(175529/1000000)⟩, ⟨areaIndex (3,8,9),true,(4819/25000)⟩, ⟨areaIndex (3,7,9),true,(123143/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(361529/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(161137/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(309143/1000000)⟩, ⟨areaIndex (3,5,9),true,(9469/25000)⟩]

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
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmpmStage0
