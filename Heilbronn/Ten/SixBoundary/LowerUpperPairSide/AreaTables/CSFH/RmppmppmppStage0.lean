module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmppmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmppStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(945991/1250000)⟩, ⟨areaIndex (2,5,9),false,(30084864749/40000000000)⟩, ⟨areaIndex (2,4,9),false,(17117/40000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,5),false,(37871881/40000000)⟩, ⟨areaIndex (2,3,4),false,(17117/40000)⟩,
   ⟨areaIndex (1,5,9),false,(190840534717/200000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,9),false,(219847328523/500000000000)⟩,
   ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,2,9),false,(24178541197/40000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,1,9),false,(129123473501/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(9915135251/40000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(606061/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(32596883/200000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(15356153461/125000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(22883/40000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(8079835297/50000000000)⟩,
   ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,7) true false
      [((-1),[9]), ((-1),[5, 8]), ((1),[5]), ((1),[3, 8])] (945991/1250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (30084864749/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (17117/40000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (190840534717/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (219847328523/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (24178541197/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (129123473501/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (9915135251/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (15356153461/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (22883/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (0,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,5,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,5,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨8,2,3,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 7 1 2 5 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 9 2 5 7 8

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 1 3 0 5 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 2 5 1 3 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 1 3 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 9 0 1 4 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 5 9 0 1 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 7 8 0 2 5 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (0,3,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,4,5,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,7,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,7,8)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (2,4,7,8)

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,5,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,7,8,9)

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (3,5,7,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (4,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def terms46 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation52 : Relation := .fan (0,3,9) 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .fan (0,8,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .fan (4,5,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨9,0,4,5,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨9,2,3,5,7⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 0 7 3 4 5 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 0 8 3 4 5 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 5 8 0 4 7 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 5 8 3 4 7 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,3,5,9)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (0,4,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (0,5,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   clause46_holds S hbox hs,
   clause47_holds S hbox hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 48, 19],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩, .regular ⟨.polynomial 1,[12, 51, 19],⟨areaIndex (0,8,9),false,(694137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 37, 35],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[4, 36, 32],⟨areaIndex (5,7,9),false,(283061/500000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 32, 22],⟨areaIndex (2,5,8),false,(190061/500000)⟩⟩, .regular ⟨.polynomial 4,[6, 37, 23],⟨areaIndex (2,8,9),false,(283061/500000)⟩⟩,
   .regular ⟨.polynomial 5,[67, 55, 64, 60, 22],⟨areaIndex (0,2,5),true,(22673/200000)⟩⟩, .regular ⟨.polynomial 6,[68, 49, 65, 53, 16],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 39, 1, 54, 22],⟨areaIndex (1,2,5),true,(124217/1000000)⟩⟩, .regular ⟨.polynomial 8,[50, 40, 46, 45, 13],⟨areaIndex (2,4,9),true,(38743/250000)⟩⟩,
   .regular ⟨.polynomial 9,[42, 39, 41, 40, 4],⟨areaIndex (2,5,7),true,(32321/250000)⟩⟩, .regular ⟨.polynomial 10,[51, 35, 48, 38, 16],⟨areaIndex (3,5,9),true,(42759/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(42759/250000)⟩, ⟨areaIndex (2,5,7),true,(32321/250000)⟩, ⟨areaIndex (2,4,9),true,(38743/250000)⟩,
   ⟨areaIndex (1,2,5),true,(124217/1000000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩, ⟨areaIndex (0,2,5),true,(22673/200000)⟩,
   ⟨areaIndex (2,8,9),false,(283061/500000)⟩, ⟨areaIndex (2,5,8),false,(190061/500000)⟩, ⟨areaIndex (5,7,9),false,(283061/500000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (0,8,9),false,(694137/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[70, 43, 61, 3, 18],⟨areaIndex (0,2,5),true,(157983/1000000)⟩⟩, .regular ⟨.polynomial 12,[0, 32, 62, 2, 14],⟨areaIndex (0,5,7),true,(177897/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[0, 32, 63, 34, 10],⟨areaIndex (0,5,8),true,(143231/1000000)⟩⟩, .regular ⟨.polynomial 14,[55, 35, 4, 38, 15],⟨areaIndex (2,5,8),true,(10117/100000)⟩⟩,
   .regular ⟨.polynomial 15,[56, 34, 0, 4, 17],⟨areaIndex (3,5,8),true,(108819/1000000)⟩⟩, .regular ⟨.polynomial 16,[53, 37, 6, 39, 14],⟨areaIndex (2,5,8),true,(55037/500000)⟩⟩,
   .regular ⟨.polynomial 17,[54, 36, 0, 39, 19],⟨areaIndex (4,5,8),true,(12209/100000)⟩⟩, .regular ⟨.polynomial 18,[8, 37, 50, 39, 15],⟨areaIndex (2,5,8),true,(27049/200000)⟩⟩,
   .regular ⟨.polynomial 19,[58, 40, 50, 3, 15],⟨areaIndex (3,7,8),true,(94883/1000000)⟩⟩, .regular ⟨.polynomial 20,[55, 41, 51, 2, 16],⟨areaIndex (4,7,8),true,(98129/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 53, 71, 68, 28],⟨areaIndex (0,2,9),true,(17031/125000)⟩⟩, .regular ⟨.polynomial 22,[15, 42, 71, 65, 34],⟨areaIndex (1,7,9),true,(51617/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(51617/500000)⟩, ⟨areaIndex (0,2,9),true,(17031/125000)⟩, ⟨areaIndex (4,7,8),true,(98129/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(94883/1000000)⟩, ⟨areaIndex (2,5,8),true,(27049/200000)⟩, ⟨areaIndex (4,5,8),true,(12209/100000)⟩,
   ⟨areaIndex (2,5,8),true,(55037/500000)⟩, ⟨areaIndex (3,5,8),true,(108819/1000000)⟩, ⟨areaIndex (2,5,8),true,(10117/100000)⟩,
   ⟨areaIndex (0,5,8),true,(143231/1000000)⟩, ⟨areaIndex (0,5,7),true,(177897/1000000)⟩, ⟨areaIndex (0,2,5),true,(157983/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[1, 43, 72, 55, 35],⟨areaIndex (2,7,9),true,(116521/1000000)⟩⟩, .regular ⟨.polynomial 24,[77, 44, 73, 13, 36],⟨areaIndex (3,7,9),true,(53257/500000)⟩⟩,
   .regular ⟨.polynomial 25,[63, 47, 57, 50, 28],⟨areaIndex (3,5,9),true,(25587/125000)⟩⟩, .regular ⟨.polynomial 26,[18, 75, 58, 84, 73, 13, 33],⟨areaIndex (0,2,7),true,(24271/250000)⟩⟩,
   .regular ⟨.polynomial 27,[48, 5, 58, 77, 8, 76, 26],⟨areaIndex (2,5,7),true,(32339/250000)⟩⟩, .regular ⟨.polynomial 28,[48, 89, 77, 73, 78, 72, 36],⟨areaIndex (0,5,7),true,(239629/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[49, 90, 78, 74, 79, 73, 29],⟨areaIndex (1,3,9),true,(331967/1000000)⟩⟩, .regular ⟨.polynomial 29,[84, 11, 56, 18, 82, 71, 34],⟨areaIndex (0,3,8),true,(27181/250000)⟩⟩,
   .regular ⟨.polynomial 30,[77, 3, 58, 23, 75, 68, 36],⟨areaIndex (1,4,7),true,(102637/1000000)⟩⟩, .regular ⟨.polynomial 31,[93, 52, 76, 82, 90, 6, 39],⟨areaIndex (0,3,7),true,(68831/500000)⟩⟩,
   .regular ⟨.polynomial 32,[93, 53, 1, 83, 91, 55, 40],⟨areaIndex (0,4,7),true,(146057/1000000)⟩⟩, .regular ⟨.polynomial 33,[94, 53, 86, 77, 91, 56, 46],⟨areaIndex (1,4,8),true,(116599/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(116599/1000000)⟩, ⟨areaIndex (0,4,7),true,(146057/1000000)⟩, ⟨areaIndex (0,3,7),true,(68831/500000)⟩,
   ⟨areaIndex (1,4,7),true,(102637/1000000)⟩, ⟨areaIndex (0,3,8),true,(27181/250000)⟩, ⟨areaIndex (1,3,9),true,(331967/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(239629/1000000)⟩, ⟨areaIndex (2,5,7),true,(32339/250000)⟩, ⟨areaIndex (0,2,7),true,(24271/250000)⟩,
   ⟨areaIndex (3,5,9),true,(25587/125000)⟩, ⟨areaIndex (3,7,9),true,(53257/500000)⟩, ⟨areaIndex (2,7,9),true,(116521/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[23, 53, 85, 66, 13, 56, 37],⟨areaIndex (0,7,8),true,(61097/500000)⟩⟩, .regular ⟨.polynomial 35,[78, 56, 64, 12, 73, 11, 41],⟨areaIndex (4,7,9),true,(1944/15625)⟩⟩,
   .regular ⟨.polynomial 36,[4, 86, 12],⟨areaIndex (0,3,9),true,(42147/125000)⟩⟩, .regular ⟨.polynomial 37,[90, 24, 20],⟨areaIndex (0,4,5),true,(358321/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 88, 2],⟨areaIndex (0,4,9),true,(363473/1000000)⟩⟩, .regular ⟨.polynomial 39,[4, 89, 58],⟨areaIndex (0,8,9),true,(154097/500000)⟩⟩,
   .regular ⟨.polynomial 40,[81, 72, 21],⟨areaIndex (2,3,8),true,(280883/1000000)⟩⟩, .regular ⟨.polynomial 41,[78, 73, 21],⟨areaIndex (2,4,8),true,(284129/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[24, 45, 62],⟨areaIndex (2,8,9),false,(523877/1000000)⟩⟩, .regular ⟨.polynomial 43,[75, 20, 62],⟨areaIndex (2,8,9),true,(302521/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 25, 66],⟨areaIndex (3,5,7),true,(148351/500000)⟩⟩, .regular ⟨.polynomial 45,[28, 25, 67],⟨areaIndex (4,5,7),true,(313219/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(313219/1000000)⟩, ⟨areaIndex (3,5,7),true,(148351/500000)⟩, ⟨areaIndex (2,8,9),true,(302521/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(523877/1000000)⟩, ⟨areaIndex (2,4,8),true,(284129/1000000)⟩, ⟨areaIndex (2,3,8),true,(280883/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(154097/500000)⟩, ⟨areaIndex (0,4,9),true,(363473/1000000)⟩, ⟨areaIndex (0,4,5),true,(358321/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(42147/125000)⟩, ⟨areaIndex (4,7,9),true,(1944/15625)⟩, ⟨areaIndex (0,7,8),true,(61097/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[84],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 46,[39],⟨areaIndex (2,4,5),false,(211257/250000)⟩⟩,
   .regular ⟨.polynomial 47,[81],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 48,[11],⟨areaIndex (0,2,5),true,(358321/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[79],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 50,[89],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[69, 89, 19, 26, 15, 91, 78],⟨areaIndex (3,7,9),true,(59379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[68, 0, 103, 21, 116, 102, 101],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[68, 37, 41, 107, 22, 82, 9],⟨areaIndex (3,7,8),true,(124443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,9, true⟩,[68, 76, 105, 27, 18, 30],⟨areaIndex (3,7,9),true,(2008/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[69, 77, 106, 28, 17, 79],⟨areaIndex (4,7,9),true,(141411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[70, 77, 17, 44, 112, 86, 83],⟨areaIndex (3,4,8),true,(48077/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(48077/500000)⟩, ⟨areaIndex (4,7,9),true,(141411/1000000)⟩, ⟨areaIndex (3,7,9),true,(2008/15625)⟩,
   ⟨areaIndex (3,7,8),true,(124443/1000000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩, ⟨areaIndex (3,7,9),true,(59379/500000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(358321/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(211257/250000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[70, 99, 103, 4, 119, 115, 113],⟨areaIndex (0,4,7),true,(2353/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[71, 100, 104, 5, 25, 17, 1],⟨areaIndex (4,7,8),true,(124083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[69, 4, 38, 105, 118, 30, 20],⟨areaIndex (0,7,8),true,(24747/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[10, 46, 43, 20, 124, 123, 121],⟨areaIndex (0,1,8),true,(26167/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[11, 47, 44, 21, 15, 88, 13],⟨areaIndex (4,8,9),false,(49301/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 17, 36, 100, 12, 92],⟨areaIndex (3,5,7),false,(654101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,4, true⟩,[16, 47, 46, 22, 16],⟨areaIndex (2,4,8),false,(587693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[0, 5, 97, 102, 128, 126, 3],⟨areaIndex (0,1,7),true,(105701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 6, 98, 103, 104, 48],⟨areaIndex (2,5,7),true,(16403/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,5,9, false⟩,[70, 88, 44, 0, 70],⟨areaIndex (5,7,9),false,(504377/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,5, true⟩,[71, 88, 24, 50, 18, 119],⟨areaIndex (0,5,8),true,(1691/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[72, 89, 25, 51, 111, 44],⟨areaIndex (3,5,8),true,(122621/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(122621/1000000)⟩, ⟨areaIndex (0,5,8),true,(1691/10000)⟩, ⟨areaIndex (5,7,9),false,(504377/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(16403/125000)⟩, ⟨areaIndex (0,1,7),true,(105701/1000000)⟩, ⟨areaIndex (2,4,8),false,(587693/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(654101/1000000)⟩, ⟨areaIndex (4,8,9),false,(49301/200000)⟩, ⟨areaIndex (0,1,8),true,(26167/250000)⟩,
   ⟨areaIndex (0,7,8),true,(24747/200000)⟩, ⟨areaIndex (4,7,8),true,(124083/1000000)⟩, ⟨areaIndex (0,4,7),true,(2353/12500)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[73, 90, 26, 52, 108, 93],⟨areaIndex (4,5,8),true,(65193/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[28, 90, 48, 103, 21, 2, 122],⟨areaIndex (0,5,7),true,(4623/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[29, 91, 49, 104, 54, 105],⟨areaIndex (2,5,7),true,(153281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[30, 92, 50, 105, 26, 10],⟨areaIndex (4,7,9),false,(119223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,9, false⟩,[10, 96, 19, 4, 100, 25, 0],⟨areaIndex (4,8,9),false,(236607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[7, 94, 95, 97, 2, 108],⟨areaIndex (2,5,8),true,(78113/500000)⟩⟩,
   .regular ⟨.polynomial 51,[15, 98],⟨areaIndex (0,5,9),true,(144717/200000)⟩⟩, .regular ⟨.polynomial 52,[45, 127, 21],⟨areaIndex (0,3,9),true,(179587/500000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 128, 97],⟨areaIndex (0,8,9),true,(61947/200000)⟩⟩, .regular ⟨.polynomial 3,[82, 6, 56],⟨areaIndex (5,7,9),false,(6029/12500)⟩⟩,
   .regular ⟨.polynomial 54,[9, 20, 102],⟨areaIndex (4,5,7),true,(347469/1000000)⟩⟩, .regular ⟨.polynomial 8,[124, 114, 120, 119, 30],⟨areaIndex (2,4,9),true,(40443/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(40443/250000)⟩, ⟨areaIndex (4,5,7),true,(347469/1000000)⟩, ⟨areaIndex (5,7,9),false,(6029/12500)⟩,
   ⟨areaIndex (0,8,9),true,(61947/200000)⟩, ⟨areaIndex (0,3,9),true,(179587/500000)⟩, ⟨areaIndex (0,5,9),true,(144717/200000)⟩,
   ⟨areaIndex (2,5,8),true,(78113/500000)⟩, ⟨areaIndex (4,8,9),false,(236607/1000000)⟩, ⟨areaIndex (4,7,9),false,(119223/500000)⟩,
   ⟨areaIndex (2,5,7),true,(153281/1000000)⟩, ⟨areaIndex (0,5,7),true,(4623/15625)⟩, ⟨areaIndex (4,5,8),true,(65193/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 10,[124, 108, 121, 111, 30],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 55,[121, 109, 1, 112, 34],⟨areaIndex (2,3,4),true,(260087/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[122, 110, 2, 113, 32],⟨areaIndex (4,5,9),true,(260087/1000000)⟩⟩, .regular ⟨.polynomial 56,[114, 28, 111, 4, 36],⟨areaIndex (3,4,7),true,(148581/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[14, 106, 9, 108, 6],⟨areaIndex (0,5,8),true,(196569/1000000)⟩⟩, .regular ⟨.polynomial 57,[36, 38, 120, 116, 125],⟨areaIndex (3,5,9),false,(306917/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 108, 12, 3, 91],⟨areaIndex (4,5,8),true,(34959/250000)⟩⟩, .regular ⟨.polynomial 58,[118, 110, 6, 8, 40],⟨areaIndex (3,5,7),true,(178197/500000)⟩⟩,
   .regular ⟨.polynomial 59,[58, 111, 140, 0, 91],⟨areaIndex (3,7,9),true,(140813/1000000)⟩⟩, .regular ⟨.polynomial 60,[32, 112, 141, 10, 17],⟨areaIndex (0,5,7),true,(5559/15625)⟩⟩,
   .regular ⟨.polynomial 61,[14, 7, 15, 118, 4],⟨areaIndex (0,4,9),true,(261813/500000)⟩⟩, .regular ⟨.polynomial 62,[106, 19, 143, 8, 0],⟨areaIndex (5,7,9),false,(354599/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(354599/1000000)⟩, ⟨areaIndex (0,4,9),true,(261813/500000)⟩, ⟨areaIndex (0,5,7),true,(5559/15625)⟩,
   ⟨areaIndex (3,7,9),true,(140813/1000000)⟩, ⟨areaIndex (3,5,7),true,(178197/500000)⟩, ⟨areaIndex (4,5,8),true,(34959/250000)⟩,
   ⟨areaIndex (3,5,9),false,(306917/1000000)⟩, ⟨areaIndex (0,5,8),true,(196569/1000000)⟩, ⟨areaIndex (3,4,7),true,(148581/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(260087/1000000)⟩, ⟨areaIndex (2,3,4),true,(260087/1000000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[65, 127, 104, 6, 102],⟨areaIndex (2,3,9),true,(20003/200000)⟩⟩, .regular ⟨.polynomial 25,[0, 10, 128, 121, 48],⟨areaIndex (3,5,9),true,(29593/100000)⟩⟩,
   .regular ⟨.polynomial 25,[49, 8, 129, 122, 11],⟨areaIndex (2,3,9),false,(56471/500000)⟩⟩, .regular ⟨.polynomial 25,[50, 9, 130, 123, 2],⟨areaIndex (4,5,9),false,(146851/500000)⟩⟩,
   .regular ⟨.polynomial 64,[131, 7, 1, 4, 10],⟨areaIndex (2,7,9),true,(187917/1000000)⟩⟩, .regular ⟨.polynomial 65,[128, 149, 14, 67, 125, 7, 11],⟨areaIndex (0,4,7),true,(126321/500000)⟩⟩,
   .regular ⟨.polynomial 66,[129, 21, 4, 153, 126, 13, 2],⟨areaIndex (0,3,8),true,(10161/40000)⟩⟩, .regular ⟨.polynomial 67,[1, 121, 151, 12, 8, 123, 27],⟨areaIndex (0,5,8),true,(357303/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 122, 11, 13, 128, 124, 28],⟨areaIndex (3,5,8),true,(88401/500000)⟩⟩, .regular ⟨.polynomial 31,[165, 124, 148, 26, 37, 7, 111],⟨areaIndex (0,3,7),true,(4793/31250)⟩⟩,
   .regular ⟨.polynomial 35,[20, 125, 133, 5, 142, 13, 53],⟨areaIndex (4,7,9),true,(207017/1000000)⟩⟩, .regular ⟨.polynomial 69,[27, 118, 17],⟨areaIndex (0,3,5),false,(20697/25000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,5),false,(20697/25000)⟩, ⟨areaIndex (4,7,9),true,(207017/1000000)⟩, ⟨areaIndex (0,3,7),true,(4793/31250)⟩,
   ⟨areaIndex (3,5,8),true,(88401/500000)⟩, ⟨areaIndex (0,5,8),true,(357303/1000000)⟩, ⟨areaIndex (0,3,8),true,(10161/40000)⟩,
   ⟨areaIndex (0,4,7),true,(126321/500000)⟩, ⟨areaIndex (2,7,9),true,(187917/1000000)⟩, ⟨areaIndex (4,5,9),false,(146851/500000)⟩,
   ⟨areaIndex (2,3,9),false,(56471/500000)⟩, ⟨areaIndex (3,5,9),true,(29593/100000)⟩, ⟨areaIndex (2,3,9),true,(20003/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[2, 156, 15],⟨areaIndex (0,3,9),true,(387189/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 157, 2],⟨areaIndex (0,4,9),true,(552659/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[161, 0, 33],⟨areaIndex (0,8,9),true,(102263/250000)⟩⟩, .regular ⟨.polynomial 71,[7, 122, 129],⟨areaIndex (0,8,9),false,(214917/500000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 1, 130],⟨areaIndex (0,5,9),true,(171871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,0,9, false⟩,[5, 8, 9, 10, 4, 0],⟨areaIndex (0,8,9),true,(107697/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(107697/250000)⟩, ⟨areaIndex (0,5,9),true,(171871/200000)⟩, ⟨areaIndex (0,8,9),false,(214917/500000)⟩,
   ⟨areaIndex (0,8,9),true,(102263/250000)⟩, ⟨areaIndex (0,4,9),true,(552659/1000000)⟩, ⟨areaIndex (0,3,9),true,(387189/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 0) (u := 2)
    (index := areaIndex (0,8,9)) (low := (107697/250000))
    (high := (214917/500000)) hb10
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppmppStage0
