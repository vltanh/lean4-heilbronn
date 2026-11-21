module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(121769/250000)), ((21139/200000),(201211/500000)), ((440777/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((334353/1000000),(418307/500000)), ((632787/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((465039/1000000),(881851/1000000)), ((161967/1000000),(645881/1000000)), ((61513/500000),(631673/1000000)), ((114201/250000),(895559/1000000)), ((71/100),(1)), ((119863/1000000),(297513/500000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(38909252939/62500000000)⟩, ⟨areaIndex (2,4,5),false,(853124998119/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(10246087/15625000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩,
   ⟨areaIndex (1,4,5),false,(418307/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(368167468059/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,3),false,(214317835037/250000000000)⟩,
   ⟨areaIndex (0,1,9),false,(5305174549/10000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(67702135911/500000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(334353/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(155507967407/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(20201212833/125000000000)⟩, ⟨areaIndex (0,2,4),true,(12154388243/31250000000)⟩,
   ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(66551316927/500000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (410748387601/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (38909252939/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (853124998119/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959007739/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (10246087/15625000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (95719627307/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (418307/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (368167468059/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (214317835037/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (5305174549/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (67702135911/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (334353/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (155507967407/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (20201212833/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (12154388243/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (167083947923/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (66551316927/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,5,9)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,4,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,0,2,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,1,2,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,0,1,2,5⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,2,5,7⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 0 8 1 2 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 2 4 0 5 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 4 0 7 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 2 4 1 5 7 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 3 4 2 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 8 2 4 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 5 9 0 1 2 3

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 5 9 0 1 3 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 5 9 0 1 4 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 5 9 0 2 4 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 5 9 0 2 4 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,3,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (0,4,5,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,4,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,4,5,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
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

def terms45 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (1,2,3) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (2,3,4) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (2,4,5) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (4,5,7) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (5,7,9) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 1 2 3 5

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 0 8 2 3 4 5

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 4 5 7 8 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (5,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hbox hs,
   clause42_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[10, 19],⟨areaIndex (0,7,8),false,(280287/1000000)⟩⟩, .regular ⟨.polynomial 1,[11, 45, 19],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 34, 29],⟨areaIndex (4,7,9),false,(436549/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 33, 30],⟨areaIndex (5,7,9),false,(635497/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 42, 58, 45, 12],⟨areaIndex (0,1,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 4,[62, 43, 59, 46, 20],⟨areaIndex (1,2,5),true,(137961/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[63, 43, 56, 48, 20],⟨areaIndex (1,2,4),true,(9803/62500)⟩⟩, .regular ⟨.polynomial 6,[58, 39, 57, 42, 11],⟨areaIndex (0,2,7),true,(12819/125000)⟩⟩,
   .regular ⟨.polynomial 7,[41, 35, 40, 37, 9],⟨areaIndex (2,5,7),true,(153621/1000000)⟩⟩, .regular ⟨.polynomial 8,[51, 35, 49, 46, 12],⟨areaIndex (1,3,4),true,(208021/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[60, 32, 57, 42, 12],⟨areaIndex (0,4,7),true,(15761/100000)⟩⟩, .regular ⟨.polynomial 10,[65, 40, 56, 5, 16],⟨areaIndex (0,2,5),true,(83727/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(83727/500000)⟩, ⟨areaIndex (0,4,7),true,(15761/100000)⟩, ⟨areaIndex (1,3,4),true,(208021/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(153621/1000000)⟩, ⟨areaIndex (0,2,7),true,(12819/125000)⟩, ⟨areaIndex (1,2,4),true,(9803/62500)⟩,
   ⟨areaIndex (1,2,5),true,(137961/1000000)⟩, ⟨areaIndex (0,1,9),true,(23583/250000)⟩, ⟨areaIndex (5,7,9),false,(635497/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(436549/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (0,7,8),false,(280287/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[0, 30, 57, 3, 12],⟨areaIndex (0,5,7),true,(3733/20000)⟩⟩, .regular ⟨.polynomial 12,[0, 30, 58, 32, 9],⟨areaIndex (0,5,8),true,(32219/250000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 32, 52, 5, 14],⟨areaIndex (1,5,7),true,(176633/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 32, 53, 34, 11],⟨areaIndex (1,5,8),true,(12741/100000)⟩⟩,
   .regular ⟨.polynomial 15,[64, 34, 60, 40, 14],⟨areaIndex (3,7,9),true,(51063/500000)⟩⟩, .regular ⟨.polynomial 16,[6, 35, 61, 39, 15],⟨areaIndex (4,7,9),true,(137601/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 47, 63, 59, 23],⟨areaIndex (0,2,9),true,(67911/500000)⟩⟩, .regular ⟨.polynomial 18,[14, 37, 63, 57, 29],⟨areaIndex (1,7,9),true,(51617/500000)⟩⟩,
   .regular ⟨.polynomial 19,[1, 38, 64, 49, 30],⟨areaIndex (2,7,9),true,(58193/500000)⟩⟩, .regular ⟨.polynomial 20,[55, 41, 50, 46, 22],⟨areaIndex (3,5,9),true,(123901/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[16, 65, 51, 74, 63, 8, 27],⟨areaIndex (0,2,8),true,(120161/1000000)⟩⟩, .regular ⟨.polynomial 22,[41, 73, 67, 56, 68, 55, 24],⟨areaIndex (0,5,7),true,(40991/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(40991/125000)⟩, ⟨areaIndex (0,2,8),true,(120161/1000000)⟩, ⟨areaIndex (3,5,9),true,(123901/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(58193/500000)⟩, ⟨areaIndex (1,7,9),true,(51617/500000)⟩, ⟨areaIndex (0,2,9),true,(67911/500000)⟩,
   ⟨areaIndex (4,7,9),true,(137601/1000000)⟩, ⟨areaIndex (3,7,9),true,(51063/500000)⟩, ⟨areaIndex (1,5,8),true,(12741/100000)⟩,
   ⟨areaIndex (1,5,7),true,(176633/1000000)⟩, ⟨areaIndex (0,5,8),true,(32219/250000)⟩, ⟨areaIndex (0,5,7),true,(3733/20000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[42, 74, 68, 57, 69, 56, 22],⟨areaIndex (2,4,9),true,(100441/250000)⟩⟩, .regular ⟨.polynomial 23,[41, 75, 68, 57, 69, 56, 26],⟨areaIndex (0,7,8),true,(113673/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[44, 19, 6, 59, 64, 58, 27],⟨areaIndex (1,5,7),true,(22941/100000)⟩⟩, .regular ⟨.polynomial 25,[18, 52, 45, 64, 6, 53, 27],⟨areaIndex (3,4,7),true,(62661/500000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 45, 7, 49, 3, 47, 25],⟨areaIndex (2,5,8),true,(32549/250000)⟩⟩, .regular ⟨.polynomial 27,[86, 7, 71, 74, 85, 58, 34],⟨areaIndex (0,2,3),true,(67697/200000)⟩⟩,
   .regular ⟨.polynomial 28,[86, 48, 69, 75, 83, 8, 35],⟨areaIndex (0,3,7),true,(64691/500000)⟩⟩, .regular ⟨.polynomial 29,[86, 48, 77, 69, 83, 51, 41],⟨areaIndex (1,4,8),true,(101703/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 50, 64, 77, 24, 52, 32],⟨areaIndex (0,4,7),true,(227563/1000000)⟩⟩, .regular ⟨.polynomial 31,[83, 50, 79, 62, 10, 53, 43],⟨areaIndex (2,4,8),true,(26583/200000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 78, 17],⟨areaIndex (0,3,9),true,(81127/250000)⟩⟩, .regular ⟨.polynomial 33,[81, 21, 56],⟨areaIndex (0,4,5),true,(78719/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(78719/250000)⟩, ⟨areaIndex (0,3,9),true,(81127/250000)⟩, ⟨areaIndex (2,4,8),true,(26583/200000)⟩,
   ⟨areaIndex (0,4,7),true,(227563/1000000)⟩, ⟨areaIndex (1,4,8),true,(101703/1000000)⟩, ⟨areaIndex (0,3,7),true,(64691/500000)⟩,
   ⟨areaIndex (0,2,3),true,(67697/200000)⟩, ⟨areaIndex (2,5,8),true,(32549/250000)⟩, ⟨areaIndex (3,4,7),true,(62661/500000)⟩,
   ⟨areaIndex (1,5,7),true,(22941/100000)⟩, ⟨areaIndex (0,7,8),true,(113673/1000000)⟩, ⟨areaIndex (2,4,9),true,(100441/250000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[3, 80, 18],⟨areaIndex (0,4,9),true,(114541/250000)⟩⟩, .regular ⟨.polynomial 35,[13, 36, 56],⟨areaIndex (0,5,8),true,(140641/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 82, 56],⟨areaIndex (0,5,9),true,(87491/125000)⟩⟩, .regular ⟨.polynomial 36,[15, 49, 83],⟨areaIndex (5,7,9),false,(459209/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 84, 56],⟨areaIndex (0,8,9),true,(299673/1000000)⟩⟩, .regular ⟨.polynomial 38,[76, 73, 13],⟨areaIndex (2,3,4),true,(155661/500000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 13, 63],⟨areaIndex (2,4,5),true,(356111/1000000)⟩⟩, .regular ⟨.polynomial 40,[71, 22, 59],⟨areaIndex (2,8,9),true,(151193/500000)⟩⟩,
   .regular ⟨.polynomial 41,[19],⟨areaIndex (2,4,5),false,(149559/250000)⟩⟩, .regular ⟨.polynomial 42,[74],⟨areaIndex (4,5,9),false,(153/500)⟩⟩,
   .support 43 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [68, 6] ⟨areaIndex (4,5,9),true,(153761/1000000)⟩, .regular ⟨.polynomial 44,[89],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (4,5,9),true,(153761/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (2,4,5),false,(149559/250000)⟩, ⟨areaIndex (2,8,9),true,(151193/500000)⟩, ⟨areaIndex (2,4,5),true,(356111/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(155661/500000)⟩, ⟨areaIndex (0,8,9),true,(299673/1000000)⟩, ⟨areaIndex (5,7,9),false,(459209/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(87491/125000)⟩, ⟨areaIndex (0,5,8),true,(140641/1000000)⟩, ⟨areaIndex (0,4,9),true,(114541/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[12],⟨areaIndex (0,2,5),true,(78719/250000)⟩⟩, .regular ⟨.polynomial 46,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 47,[7],⟨areaIndex (2,3,4),false,(643889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[63, 34, 95, 20, 108, 93, 92],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[63, 73, 14, 98, 22, 10, 88],⟨areaIndex (2,3,8),true,(72617/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[64, 74, 15, 99, 22, 25, 77],⟨areaIndex (3,7,8),true,(36311/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,9, true⟩,[64, 72, 98, 30, 17, 7],⟨areaIndex (4,7,9),true,(161483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[65, 72, 14, 17, 104, 81, 80],⟨areaIndex (3,4,8),true,(100249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[65, 91, 95, 4, 24, 22, 0],⟨areaIndex (4,7,8),true,(104821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[63, 78, 41, 25, 5, 89, 48],⟨areaIndex (2,7,8),true,(25703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[63, 76, 38, 31, 48, 84, 83],⟨areaIndex (3,4,7),true,(5061/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[8, 0, 91, 94, 116, 115, 114],⟨areaIndex (0,1,7),true,(55047/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(55047/500000)⟩, ⟨areaIndex (3,4,7),true,(5061/40000)⟩, ⟨areaIndex (2,7,8),true,(25703/250000)⟩,
   ⟨areaIndex (4,7,8),true,(104821/1000000)⟩, ⟨areaIndex (3,4,8),true,(100249/1000000)⟩, ⟨areaIndex (4,7,9),true,(161483/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(36311/250000)⟩, ⟨areaIndex (2,3,8),true,(72617/200000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (2,3,4),false,(643889/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(78719/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[9, 1, 92, 95, 30, 110],⟨areaIndex (0,2,7),true,(21013/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 2, 93, 96, 11, 87],⟨areaIndex (3,5,7),false,(631563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[12, 85, 33, 9, 32, 13],⟨areaIndex (0,2,8),true,(174637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[64, 8, 42, 95, 14, 27, 24],⟨areaIndex (0,5,7),true,(372397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[65, 9, 43, 96, 1, 110, 23],⟨areaIndex (0,7,8),true,(145049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[66, 10, 44, 97, 22, 94],⟨areaIndex (2,5,7),true,(170249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[67, 11, 45, 98, 21, 20],⟨areaIndex (4,5,7),false,(22137/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[67, 85, 46, 1, 25, 93, 92],⟨areaIndex (3,4,7),true,(167147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[68, 85, 24, 39, 26, 94, 93],⟨areaIndex (3,4,8),true,(23543/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[69, 86, 25, 40, 105, 47],⟨areaIndex (3,5,8),true,(49101/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[8, 89, 16, 0, 126, 124, 10],⟨areaIndex (0,1,8),true,(5359/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[4, 90, 14, 92, 121, 22, 10],⟨areaIndex (0,2,8),true,(6699/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(6699/31250)⟩, ⟨areaIndex (0,1,8),true,(5359/50000)⟩, ⟨areaIndex (3,5,8),true,(49101/500000)⟩,
   ⟨areaIndex (3,4,8),true,(23543/200000)⟩, ⟨areaIndex (3,4,7),true,(167147/1000000)⟩, ⟨areaIndex (4,5,7),false,(22137/50000)⟩,
   ⟨areaIndex (2,5,7),true,(170249/1000000)⟩, ⟨areaIndex (0,7,8),true,(145049/1000000)⟩, ⟨areaIndex (0,5,7),true,(372397/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(174637/1000000)⟩, ⟨areaIndex (3,5,7),false,(631563/1000000)⟩, ⟨areaIndex (0,2,7),true,(21013/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[5, 91, 15, 93, 17, 90],⟨areaIndex (7,8,9),true,(3999/40000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,3, true⟩,[33, 0, 90, 92, 86, 42, 38],⟨areaIndex (0,3,8),false,(10793/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,4, true⟩,[34, 1, 91, 93, 29, 106, 49],⟨areaIndex (2,4,8),false,(63931/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[35, 2, 92, 94, 9, 104],⟨areaIndex (2,5,8),true,(175029/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 95],⟨areaIndex (0,5,9),true,(744899/1000000)⟩⟩, .regular ⟨.polynomial 48,[19, 96],⟨areaIndex (2,3,5),true,(351331/500000)⟩⟩,
   .regular ⟨.polynomial 49,[20, 97],⟨areaIndex (2,5,9),true,(351331/500000)⟩⟩, .regular ⟨.polynomial 1,[89, 15, 123],⟨areaIndex (5,7,9),false,(20737/50000)⟩⟩,
   .regular ⟨.polynomial 50,[28, 119, 115],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 51,[116, 113, 13],⟨areaIndex (2,3,4),true,(353147/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[48, 6, 103],⟨areaIndex (2,4,5),true,(25059/62500)⟩⟩, .regular ⟨.polynomial 53,[104, 26, 102],⟨areaIndex (4,5,7),true,(290821/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(290821/1000000)⟩, ⟨areaIndex (2,4,5),true,(25059/62500)⟩, ⟨areaIndex (2,3,4),true,(353147/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (5,7,9),false,(20737/50000)⟩, ⟨areaIndex (2,5,9),true,(351331/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351331/500000)⟩, ⟨areaIndex (0,5,9),true,(744899/1000000)⟩, ⟨areaIndex (2,5,8),true,(175029/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(63931/250000)⟩, ⟨areaIndex (0,3,8),false,(10793/25000)⟩, ⟨areaIndex (7,8,9),true,(3999/40000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 54,[103, 101, 11],⟨areaIndex (5,7,9),true,(11439/40000)⟩⟩, .regular ⟨.polynomial 7,[2, 64, 117, 6, 86],⟨areaIndex (2,5,7),true,(44981/250000)⟩⟩,
   .regular ⟨.polynomial 12,[22, 103, 9, 105, 6],⟨areaIndex (0,5,8),true,(125269/500000)⟩⟩, .regular ⟨.polynomial 55,[1, 104, 8, 106, 7],⟨areaIndex (2,5,8),true,(49477/250000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 105, 41, 107, 8],⟨areaIndex (4,5,8),true,(99691/1000000)⟩⟩, .regular ⟨.polynomial 57,[17, 20, 135, 36, 14],⟨areaIndex (0,3,8),true,(115361/500000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 21, 136, 37, 16],⟨areaIndex (2,4,8),true,(27333/200000)⟩⟩, .regular ⟨.polynomial 58,[10, 4, 13, 20, 43, 1, 98],⟨areaIndex (0,2,8),true,(217223/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 5, 118, 0, 14, 138, 18],⟨areaIndex (2,4,5),true,(403099/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 143, 137, 0, 16, 125, 91],⟨areaIndex (2,4,9),true,(429/1000)⟩⟩,
   .regular ⟨.polynomial 60,[113, 0, 111, 126, 9, 3, 49],⟨areaIndex (7,8,9),true,(73239/500000)⟩⟩, .regular ⟨.polynomial 61,[65, 6, 17, 141, 46, 26, 108],⟨areaIndex (2,4,8),true,(154699/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(154699/1000000)⟩, ⟨areaIndex (7,8,9),true,(73239/500000)⟩, ⟨areaIndex (2,4,9),true,(429/1000)⟩,
   ⟨areaIndex (2,4,5),true,(403099/1000000)⟩, ⟨areaIndex (0,2,8),true,(217223/1000000)⟩, ⟨areaIndex (2,4,8),true,(27333/200000)⟩,
   ⟨areaIndex (0,3,8),true,(115361/500000)⟩, ⟨areaIndex (4,5,8),true,(99691/1000000)⟩, ⟨areaIndex (2,5,8),true,(49477/250000)⟩,
   ⟨areaIndex (0,5,8),true,(125269/500000)⟩, ⟨areaIndex (2,5,7),true,(44981/250000)⟩, ⟨areaIndex (5,7,9),true,(11439/40000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[0, 8, 7],⟨areaIndex (2,4,5),true,(226149/500000)⟩⟩, .regular ⟨.polynomial 62,[116, 114, 2],⟨areaIndex (5,7,9),true,(166239/500000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (2,4,9),false,(273851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,2,4, false⟩,[109, 1, 143, 35, 149, 2, 0],⟨areaIndex (2,4,7),false,(44107/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(44107/500000)⟩, ⟨areaIndex (2,4,9),false,(273851/500000)⟩, ⟨areaIndex (5,7,9),true,(166239/500000)⟩,
   ⟨areaIndex (2,4,5),true,(226149/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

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
  exact false_of_endpoints (l := 132) (u := 0)
    (index := areaIndex (2,4,7)) (low := (93/1000))
    (high := (44107/500000)) hb9
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmppStage0
