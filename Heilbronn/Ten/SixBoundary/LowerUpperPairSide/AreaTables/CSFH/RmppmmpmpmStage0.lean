module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmmpmpm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (1,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(410748387601/500000000000)⟩, ⟨areaIndex (2,4,9),false,(38909252939/62500000000)⟩,
   ⟨areaIndex (2,3,9),false,(440185114551/1000000000000)⟩, ⟨areaIndex (2,3,5),false,(959007739/1000000000)⟩, ⟨areaIndex (2,3,4),false,(10246087/15625000)⟩,
   ⟨areaIndex (1,8,9),false,(399412772921/500000000000)⟩, ⟨areaIndex (1,5,9),false,(95719627307/100000000000)⟩, ⟨areaIndex (1,4,9),false,(433448683073/500000000000)⟩,
   ⟨areaIndex (1,4,5),false,(418307/500000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,5),false,(368167468059/500000000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(82007831991/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(334353/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(104802307653/1000000000000)⟩, ⟨areaIndex (1,4,5),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(155507967407/250000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(12154388243/31250000000)⟩, ⟨areaIndex (0,2,3),true,(167083947923/500000000000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(66551316927/500000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (440185114551/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (399412772921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (433448683073/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cap_seed hs (1,2,3) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.1
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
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
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (82007831991/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (104802307653/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 8 1 2 3 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 1 5 2 3 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 2 4 0 5 7 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 2 4 0 7 8 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 3 5 0 2 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 4 7 1 2 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 0 1 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (0,5,7,9)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (0,7,8,9)

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .affine (1,4,5,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,5,7,9)

def clause18 : Clause := [(relation18.index facts true).getD []]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,4,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,5,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,4,5) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,3,4) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,4,5) 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (3,5,7) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (3,5,9) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (4,5,7) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 8 0 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 8 0 3 5 9

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 5 9 0 1 3 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (0,3,7,9)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (0,4,5,8)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (2,4,5,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (4,5,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 2 4 3 5 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,5,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .six 2 3 4 5 7 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (2,4,7,9)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,5,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[43, 42, 18],⟨areaIndex (1,5,9),true,(145401/500000)⟩⟩, .regular ⟨.polynomial 1,[66, 47, 63, 49, 16],⟨areaIndex (1,2,5),true,(5109/40000)⟩⟩,
   .regular ⟨.polynomial 2,[42, 38, 41, 39, 7],⟨areaIndex (2,5,7),true,(145843/1000000)⟩⟩, .regular ⟨.polynomial 3,[51, 34, 49, 44, 7],⟨areaIndex (1,3,4),true,(208021/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 21, 3, 30, 4],⟨areaIndex (1,5,8),true,(52139/500000)⟩⟩, .regular ⟨.polynomial 5,[45, 22, 38, 31, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[54, 58, 46, 66, 4, 62, 16],⟨areaIndex (0,2,8),true,(103383/1000000)⟩⟩, .regular ⟨.polynomial 7,[37, 5, 43, 53, 46, 51, 12],⟨areaIndex (1,5,7),true,(1459/10000)⟩⟩,
   .regular ⟨.polynomial 8,[26, 66, 58, 45, 59, 44, 10],⟨areaIndex (0,5,7),true,(4679/31250)⟩⟩, .regular ⟨.polynomial 9,[25, 67, 58, 45, 59, 44, 11],⟨areaIndex (0,7,8),true,(113673/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[68, 36, 63, 50, 3, 41, 24],⟨areaIndex (2,4,8),true,(125353/1000000)⟩⟩, .regular ⟨.polynomial 11,[59, 34, 57, 47, 9, 41, 15],⟨areaIndex (1,4,7),true,(38469/250000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(38469/250000)⟩, ⟨areaIndex (2,4,8),true,(125353/1000000)⟩, ⟨areaIndex (0,7,8),true,(113673/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(4679/31250)⟩, ⟨areaIndex (1,5,7),true,(1459/10000)⟩, ⟨areaIndex (0,2,8),true,(103383/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(52139/500000)⟩, ⟨areaIndex (1,3,4),true,(208021/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(145843/1000000)⟩, ⟨areaIndex (1,2,5),true,(5109/40000)⟩, ⟨areaIndex (1,5,9),true,(145401/500000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[76, 34, 58, 65, 74, 41, 26],⟨areaIndex (1,4,8),true,(93649/1000000)⟩⟩, .regular ⟨.polynomial 13,[54, 31, 49, 38, 52, 34, 14],⟨areaIndex (3,4,7),true,(18951/200000)⟩⟩,
   .regular ⟨.polynomial 14,[5, 64, 32],⟨areaIndex (0,5,9),true,(20983/62500)⟩⟩, .regular ⟨.polynomial 15,[5, 65, 31],⟨areaIndex (0,8,9),true,(299673/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[3, 11, 38],⟨areaIndex (1,4,5),true,(290927/1000000)⟩⟩, .regular ⟨.polynomial 17,[56, 53, 3],⟨areaIndex (2,3,4),true,(56151/200000)⟩⟩,
   .regular ⟨.polynomial 18,[15, 50, 36],⟨areaIndex (2,5,9),true,(331843/1000000)⟩⟩, .regular ⟨.polynomial 19,[40],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 19,[1],⟨areaIndex (4,5,9),false,(668157/1000000)⟩⟩, .regular ⟨.polynomial 20,[52],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[70],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 22,[77],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(668157/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(331843/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(56151/200000)⟩, ⟨areaIndex (1,4,5),true,(290927/1000000)⟩, ⟨areaIndex (0,8,9),true,(299673/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(20983/62500)⟩, ⟨areaIndex (3,4,7),true,(18951/200000)⟩, ⟨areaIndex (1,4,8),true,(93649/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[55],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 23,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(143849/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[40, 51, 77, 84, 92, 75, 74],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[40, 50, 80, 81, 89, 16, 20],⟨areaIndex (1,7,8),true,(10737/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[41, 51, 81, 82, 88, 11, 69],⟨areaIndex (2,3,8),true,(169847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[42, 52, 82, 83, 87, 16, 57],⟨areaIndex (3,7,8),true,(116713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[43, 53, 83, 84, 86, 59, 56],⟨areaIndex (3,8,9),true,(8749/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[43, 71, 77, 4, 19, 21, 61],⟨areaIndex (4,7,8),true,(48711/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[42, 55, 28, 20, 5, 69, 30],⟨areaIndex (2,7,8),true,(101357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[40, 50, 76, 5, 30, 63, 62],⟨areaIndex (3,4,7),true,(10639/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[40, 0, 71, 74, 100, 99, 98],⟨areaIndex (0,1,7),true,(21957/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(21957/200000)⟩, ⟨areaIndex (3,4,7),true,(10639/100000)⟩, ⟨areaIndex (2,7,8),true,(101357/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(48711/500000)⟩, ⟨areaIndex (3,8,9),true,(8749/62500)⟩, ⟨areaIndex (3,7,8),true,(116713/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(169847/500000)⟩, ⟨areaIndex (1,7,8),true,(10737/100000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (2,4,5),false,(143849/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[41, 1, 72, 75, 13, 82, 19],⟨areaIndex (1,5,7),true,(329341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 2, 73, 76, 12, 68],⟨areaIndex (3,5,7),false,(127309/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[43, 3, 74, 77, 11, 12],⟨areaIndex (4,5,7),false,(558633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,2, false⟩,[14, 65, 33, 9, 98, 15],⟨areaIndex (0,2,8),true,(36361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 62, 34, 29, 42, 20],⟨areaIndex (2,8,9),false,(612559/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[43, 61, 73, 77, 17, 95, 26],⟨areaIndex (0,5,7),true,(143737/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,8, true⟩,[44, 62, 74, 78, 2, 95, 26],⟨areaIndex (0,7,8),true,(32927/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[2, 59, 75, 9, 25, 72, 71],⟨areaIndex (3,4,7),true,(24301/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 63, 13, 70, 108, 106, 8],⟨areaIndex (0,1,8),true,(26721/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[7, 64, 14, 71, 91, 8],⟨areaIndex (1,5,8),true,(34749/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[8, 65, 15, 72, 86, 43],⟨areaIndex (2,5,8),true,(61351/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,5, true⟩,[8, 66, 14, 69, 101, 5],⟨areaIndex (0,5,8),true,(18861/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(18861/200000)⟩, ⟨areaIndex (2,5,8),true,(61351/500000)⟩, ⟨areaIndex (1,5,8),true,(34749/250000)⟩,
   ⟨areaIndex (0,1,8),true,(26721/250000)⟩, ⟨areaIndex (3,4,7),true,(24301/200000)⟩, ⟨areaIndex (0,7,8),true,(32927/250000)⟩,
   ⟨areaIndex (0,5,7),true,(143737/500000)⟩, ⟨areaIndex (2,8,9),false,(612559/1000000)⟩, ⟨areaIndex (0,2,8),true,(36361/250000)⟩,
   ⟨areaIndex (4,5,7),false,(558633/1000000)⟩, ⟨areaIndex (3,5,7),false,(127309/200000)⟩, ⟨areaIndex (1,5,7),true,(329341/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[14, 67],⟨areaIndex (2,3,5),true,(701207/1000000)⟩⟩, .regular ⟨.polynomial 26,[102, 1, 71],⟨areaIndex (0,4,5),true,(56061/200000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 100, 68],⟨areaIndex (0,5,9),true,(236737/500000)⟩⟩, .regular ⟨.polynomial 28,[8, 101, 67],⟨areaIndex (0,8,9),true,(79427/250000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 97, 91],⟨areaIndex (1,2,3),true,(12039/40000)⟩⟩, .regular ⟨.polynomial 30,[40, 7, 75],⟨areaIndex (1,4,5),true,(65129/200000)⟩⟩,
   .regular ⟨.polynomial 31,[93, 90, 10],⟨areaIndex (2,3,4),true,(61501/200000)⟩⟩, .regular ⟨.polynomial 32,[44, 8, 77],⟨areaIndex (2,4,5),true,(68211/200000)⟩⟩,
   .regular ⟨.polynomial 33,[82, 25, 75],⟨areaIndex (3,5,7),true,(302713/1000000)⟩⟩, .regular ⟨.polynomial 34,[83, 25, 74],⟨areaIndex (3,5,9),true,(10187/31250)⟩⟩,
   .regular ⟨.polynomial 35,[80, 25, 77],⟨areaIndex (4,5,7),true,(141711/500000)⟩⟩, .regular ⟨.polynomial 2,[10, 95, 98, 3, 64],⟨areaIndex (2,5,7),true,(18477/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(18477/125000)⟩, ⟨areaIndex (4,5,7),true,(141711/500000)⟩, ⟨areaIndex (3,5,9),true,(10187/31250)⟩,
   ⟨areaIndex (3,5,7),true,(302713/1000000)⟩, ⟨areaIndex (2,4,5),true,(68211/200000)⟩, ⟨areaIndex (2,3,4),true,(61501/200000)⟩,
   ⟨areaIndex (1,4,5),true,(65129/200000)⟩, ⟨areaIndex (1,2,3),true,(12039/40000)⟩, ⟨areaIndex (0,8,9),true,(79427/250000)⟩,
   ⟨areaIndex (0,5,9),true,(236737/500000)⟩, ⟨areaIndex (0,4,5),true,(56061/200000)⟩, ⟨areaIndex (2,3,5),true,(701207/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 36,[10, 77, 9, 82, 39],⟨areaIndex (0,5,8),true,(104917/1000000)⟩⟩, .regular ⟨.polynomial 37,[12, 80, 1, 87, 23],⟨areaIndex (2,5,8),true,(124043/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 3, 108, 98, 39, 18, 37],⟨areaIndex (1,4,7),true,(39041/200000)⟩⟩, .regular ⟨.polynomial 38,[122, 85, 14, 116, 39, 92, 77],⟨areaIndex (2,4,8),true,(138883/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 117, 13, 93, 119, 86, 78],⟨areaIndex (4,8,9),true,(22791/200000)⟩⟩, .regular ⟨.polynomial 40,[129, 83, 110, 14, 29, 7, 72],⟨areaIndex (0,3,7),true,(100029/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 116, 90],⟨areaIndex (0,3,9),true,(286029/1000000)⟩⟩, .regular ⟨.polynomial 42,[120, 6, 89],⟨areaIndex (0,4,5),true,(290917/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 6, 90],⟨areaIndex (2,4,5),true,(177963/500000)⟩⟩, .regular ⟨.polynomial 18,[9, 101, 87],⟨areaIndex (2,5,9),true,(41727/125000)⟩⟩,
   .regular ⟨.polynomial 44,[92, 5, 87],⟨areaIndex (4,5,9),true,(59991/200000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(140009/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(140009/200000)⟩, ⟨areaIndex (4,5,9),true,(59991/200000)⟩, ⟨areaIndex (2,5,9),true,(41727/125000)⟩,
   ⟨areaIndex (2,4,5),true,(177963/500000)⟩, ⟨areaIndex (0,4,5),true,(290917/1000000)⟩, ⟨areaIndex (0,3,9),true,(286029/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(100029/1000000)⟩, ⟨areaIndex (4,8,9),true,(22791/200000)⟩, ⟨areaIndex (2,4,8),true,(138883/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(39041/200000)⟩, ⟨areaIndex (2,5,8),true,(124043/1000000)⟩, ⟨areaIndex (0,5,8),true,(104917/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(83273/125000)⟩⟩, .regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(290917/1000000)⟩⟩, .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(138499/200000)⟩⟩,
   .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,4),false,(322037/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[90, 101, 127, 11, 142, 24, 124],⟨areaIndex (1,2,7),true,(29393/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[90, 100, 17, 131, 12, 34, 21],⟨areaIndex (3,7,8),true,(8043/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[91, 101, 18, 132, 12, 107, 21],⟨areaIndex (3,8,9),true,(29361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[91, 119, 125, 2, 67, 16, 109],⟨areaIndex (4,7,8),true,(19847/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[90, 103, 35, 68, 3, 117, 21],⟨areaIndex (2,7,8),true,(101867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[90, 102, 124, 19, 37, 135, 30],⟨areaIndex (0,7,8),true,(2267/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 39, 119, 122, 148, 147, 146],⟨areaIndex (0,1,7),true,(110089/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(110089/1000000)⟩, ⟨areaIndex (0,7,8),true,(2267/15625)⟩, ⟨areaIndex (2,7,8),true,(101867/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(19847/200000)⟩, ⟨areaIndex (3,8,9),true,(29361/200000)⟩, ⟨areaIndex (3,7,8),true,(8043/62500)⟩,
   ⟨areaIndex (1,2,7),true,(29393/250000)⟩, ⟨areaIndex (2,3,4),false,(322037/500000)⟩, ⟨areaIndex (2,4,5),false,(138499/200000)⟩,
   ⟨areaIndex (0,2,5),true,(290917/1000000)⟩, ⟨areaIndex (1,2,5),true,(12039/40000)⟩, ⟨areaIndex (4,5,9),false,(83273/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 40, 120, 123, 10, 130, 30],⟨areaIndex (1,5,7),true,(70179/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 41, 121, 124, 36, 16],⟨areaIndex (2,5,7),true,(76321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 42, 122, 125, 61, 117],⟨areaIndex (3,5,7),false,(315821/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[11, 109, 25, 23, 89, 15],⟨areaIndex (2,8,9),false,(11843/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[90, 108, 120, 124, 13, 20, 37],⟨areaIndex (0,5,7),true,(79547/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 105, 121, 7, 34, 118, 117],⟨areaIndex (3,4,7),true,(126689/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 109, 11, 116, 154, 152, 6],⟨areaIndex (0,1,8),true,(107037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[4, 110, 12, 117, 137, 6],⟨areaIndex (1,5,8),true,(143249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[5, 111, 13, 118, 43, 6],⟨areaIndex (2,5,8),true,(31429/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[71, 110, 13, 119, 96, 21],⟨areaIndex (2,8,9),false,(586633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[21, 111, 29, 116, 26, 43],⟨areaIndex (0,5,8),true,(106709/1000000)⟩⟩, .regular ⟨.polynomial 25,[13, 114],⟨areaIndex (2,3,5),true,(701717/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(701717/1000000)⟩, ⟨areaIndex (0,5,8),true,(106709/1000000)⟩, ⟨areaIndex (2,8,9),false,(586633/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31429/250000)⟩, ⟨areaIndex (1,5,8),true,(143249/1000000)⟩, ⟨areaIndex (0,1,8),true,(107037/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(126689/1000000)⟩, ⟨areaIndex (0,5,7),true,(79547/250000)⟩, ⟨areaIndex (2,8,9),false,(11843/20000)⟩,
   ⟨areaIndex (3,5,7),false,(315821/500000)⟩, ⟨areaIndex (2,5,7),true,(76321/500000)⟩, ⟨areaIndex (1,5,7),true,(70179/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 26,[149, 1, 118],⟨areaIndex (0,4,5),true,(292709/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 147, 115],⟨areaIndex (0,5,9),true,(126047/250000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 148, 114],⟨areaIndex (0,8,9),true,(20693/62500)⟩⟩, .regular ⟨.polynomial 29,[21, 144, 138],⟨areaIndex (1,2,3),true,(75893/250000)⟩⟩,
   .regular ⟨.polynomial 30,[87, 8, 122],⟨areaIndex (1,4,5),true,(164949/500000)⟩⟩, .regular ⟨.polynomial 31,[140, 137, 11],⟨areaIndex (2,3,4),true,(312689/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[38, 9, 124],⟨areaIndex (2,4,5),true,(357599/1000000)⟩⟩, .regular ⟨.polynomial 33,[129, 24, 122],⟨areaIndex (3,5,7),true,(4917/15625)⟩⟩,
   .regular ⟨.polynomial 34,[130, 24, 121],⟨areaIndex (3,5,9),true,(66561/200000)⟩⟩, .regular ⟨.polynomial 35,[127, 24, 124],⟨areaIndex (4,5,7),true,(57047/200000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 142, 145, 3, 29],⟨areaIndex (2,5,7),true,(76479/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 124, 9, 129, 34],⟨areaIndex (0,5,8),true,(111247/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(111247/1000000)⟩, ⟨areaIndex (2,5,7),true,(76479/500000)⟩, ⟨areaIndex (4,5,7),true,(57047/200000)⟩,
   ⟨areaIndex (3,5,9),true,(66561/200000)⟩, ⟨areaIndex (3,5,7),true,(4917/15625)⟩, ⟨areaIndex (2,4,5),true,(357599/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(312689/1000000)⟩, ⟨areaIndex (1,4,5),true,(164949/500000)⟩, ⟨areaIndex (1,2,3),true,(75893/250000)⟩,
   ⟨areaIndex (0,8,9),true,(20693/62500)⟩, ⟨areaIndex (0,5,9),true,(126047/250000)⟩, ⟨areaIndex (0,4,5),true,(292709/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[12, 127, 1, 134, 21],⟨areaIndex (2,5,8),true,(62919/500000)⟩⟩, .regular ⟨.polynomial 11,[9, 3, 155, 145, 35, 19, 84],⟨areaIndex (1,4,7),true,(25161/125000)⟩⟩,
   .regular ⟨.polynomial 38,[169, 132, 14, 163, 35, 139, 124],⟨areaIndex (2,4,8),true,(140197/1000000)⟩⟩, .regular ⟨.polynomial 39,[6, 164, 13, 140, 44, 133, 125],⟨areaIndex (4,8,9),true,(14833/125000)⟩⟩,
   .regular ⟨.polynomial 40,[176, 130, 157, 14, 28, 7, 119],⟨areaIndex (0,3,7),true,(103901/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 163, 137],⟨areaIndex (0,3,9),true,(289901/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[167, 6, 136],⟨areaIndex (0,4,5),true,(297247/1000000)⟩⟩, .regular ⟨.polynomial 43,[4, 6, 137],⟨areaIndex (2,4,5),true,(71807/200000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 148, 134],⟨areaIndex (2,5,9),true,(169479/500000)⟩⟩, .regular ⟨.polynomial 44,[139, 5, 134],⟨areaIndex (4,5,9),true,(38083/125000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(86917/125000)⟩⟩, .regular ⟨.polynomial 19,[2],⟨areaIndex (4,5,9),false,(330521/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(330521/500000)⟩, ⟨areaIndex (2,5,9),false,(86917/125000)⟩, ⟨areaIndex (4,5,9),true,(38083/125000)⟩,
   ⟨areaIndex (2,5,9),true,(169479/500000)⟩, ⟨areaIndex (2,4,5),true,(71807/200000)⟩, ⟨areaIndex (0,4,5),true,(297247/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(289901/1000000)⟩, ⟨areaIndex (0,3,7),true,(103901/1000000)⟩, ⟨areaIndex (4,8,9),true,(14833/125000)⟩,
   ⟨areaIndex (2,4,8),true,(140197/1000000)⟩, ⟨areaIndex (1,4,7),true,(25161/125000)⟩, ⟨areaIndex (2,5,8),true,(62919/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 21,[20],⟨areaIndex (1,2,5),true,(75893/250000)⟩⟩, .regular ⟨.polynomial 22,[6],⟨areaIndex (0,2,5),true,(297247/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[20],⟨areaIndex (2,4,5),false,(687311/1000000)⟩⟩, .regular ⟨.polynomial 24,[7],⟨areaIndex (2,3,4),false,(128193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[137, 148, 174, 11, 189, 24, 171],⟨areaIndex (1,2,7),true,(117879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[137, 147, 17, 178, 12, 35, 21],⟨areaIndex (3,7,8),true,(66983/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[138, 148, 18, 179, 12, 154, 21],⟨areaIndex (3,8,9),true,(37039/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[138, 166, 172, 2, 114, 16, 156],⟨areaIndex (4,7,8),true,(99411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[137, 150, 36, 115, 3, 164, 21],⟨areaIndex (2,7,8),true,(102477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[137, 149, 171, 19, 38, 182, 30],⟨areaIndex (0,7,8),true,(37447/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 40, 166, 169, 195, 194, 193],⟨areaIndex (0,1,7),true,(27543/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 41, 167, 170, 10, 177, 30],⟨areaIndex (1,5,7),true,(176799/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(176799/500000)⟩, ⟨areaIndex (0,1,7),true,(27543/250000)⟩, ⟨areaIndex (0,7,8),true,(37447/250000)⟩,
   ⟨areaIndex (2,7,8),true,(102477/1000000)⟩, ⟨areaIndex (4,7,8),true,(99411/1000000)⟩, ⟨areaIndex (3,8,9),true,(37039/250000)⟩,
   ⟨areaIndex (3,7,8),true,(66983/500000)⟩, ⟨areaIndex (1,2,7),true,(117879/1000000)⟩, ⟨areaIndex (2,3,4),false,(128193/200000)⟩,
   ⟨areaIndex (2,4,5),false,(687311/1000000)⟩, ⟨areaIndex (0,2,5),true,(297247/1000000)⟩, ⟨areaIndex (1,2,5),true,(75893/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 42, 168, 171, 36, 16],⟨areaIndex (2,5,7),true,(38477/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 43, 169, 172, 108, 164],⟨areaIndex (3,5,7),false,(630307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[136, 154, 166, 170, 12, 19, 36],⟨areaIndex (0,5,7),true,(328161/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[41, 151, 167, 6, 33, 164, 163],⟨areaIndex (3,4,7),true,(127827/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 155, 10, 162, 200, 198, 5],⟨areaIndex (0,1,8),true,(107079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 156, 11, 163, 183, 5],⟨areaIndex (1,5,8),true,(143951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 157, 12, 164, 42, 5],⟨areaIndex (2,5,8),true,(25249/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[117, 156, 12, 165, 142, 20],⟨areaIndex (2,8,9),false,(583037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[20, 157, 28, 162, 25, 42],⟨areaIndex (0,5,8),true,(112751/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 160],⟨areaIndex (2,3,5),true,(702327/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[195, 1, 164],⟨areaIndex (0,4,5),true,(298751/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 193, 161],⟨areaIndex (0,5,9),true,(514161/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(514161/1000000)⟩, ⟨areaIndex (0,4,5),true,(298751/1000000)⟩, ⟨areaIndex (2,3,5),true,(702327/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(112751/1000000)⟩, ⟨areaIndex (2,8,9),false,(583037/1000000)⟩, ⟨areaIndex (2,5,8),true,(25249/200000)⟩,
   ⟨areaIndex (1,5,8),true,(143951/1000000)⟩, ⟨areaIndex (0,1,8),true,(107079/1000000)⟩, ⟨areaIndex (3,4,7),true,(127827/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(328161/1000000)⟩, ⟨areaIndex (3,5,7),false,(630307/1000000)⟩, ⟨areaIndex (2,5,7),true,(38477/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 28,[14, 194, 160],⟨areaIndex (0,8,9),true,(83947/250000)⟩⟩, .regular ⟨.polynomial 29,[20, 190, 184],⟨areaIndex (1,2,3),true,(303879/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[133, 8, 168],⟨areaIndex (1,4,5),true,(1653/5000)⟩⟩, .regular ⟨.polynomial 31,[186, 183, 11],⟨areaIndex (2,3,4),true,(313827/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[37, 9, 170],⟨areaIndex (2,4,5),true,(179721/500000)⟩⟩, .regular ⟨.polynomial 33,[175, 23, 168],⟨areaIndex (3,5,7),true,(159983/500000)⟩⟩,
   .regular ⟨.polynomial 34,[176, 23, 167],⟨areaIndex (3,5,9),true,(83539/250000)⟩⟩, .regular ⟨.polynomial 35,[173, 23, 170],⟨areaIndex (4,5,7),true,(285411/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 188, 191, 3, 28],⟨areaIndex (2,5,7),true,(19257/125000)⟩⟩, .regular ⟨.polynomial 36,[10, 170, 9, 175, 33],⟨areaIndex (0,5,8),true,(57183/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 173, 1, 180, 20],⟨areaIndex (2,5,8),true,(31589/250000)⟩⟩, .regular ⟨.polynomial 45,[181, 189, 172, 7, 4, 44, 32],⟨areaIndex (3,8,9),true,(18547/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(18547/125000)⟩, ⟨areaIndex (2,5,8),true,(31589/250000)⟩, ⟨areaIndex (0,5,8),true,(57183/500000)⟩,
   ⟨areaIndex (2,5,7),true,(19257/125000)⟩, ⟨areaIndex (4,5,7),true,(285411/1000000)⟩, ⟨areaIndex (3,5,9),true,(83539/250000)⟩,
   ⟨areaIndex (3,5,7),true,(159983/500000)⟩, ⟨areaIndex (2,4,5),true,(179721/500000)⟩, ⟨areaIndex (2,3,4),true,(313827/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(1653/5000)⟩, ⟨areaIndex (1,2,3),true,(303879/1000000)⟩, ⟨areaIndex (0,8,9),true,(83947/250000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 11,[10, 4, 202, 192, 35, 20, 131],⟨areaIndex (1,4,7),true,(202187/1000000)⟩⟩, .regular ⟨.polynomial 38,[216, 179, 15, 210, 35, 186, 171],⟨areaIndex (2,4,8),true,(14093/100000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 211, 14, 187, 44, 180, 172],⟨areaIndex (4,8,9),true,(12027/100000)⟩⟩, .regular ⟨.polynomial 40,[223, 177, 204, 15, 28, 8, 166],⟨areaIndex (0,3,7),true,(52527/500000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 210, 184],⟨areaIndex (0,3,9),true,(145527/500000)⟩⟩, .regular ⟨.polynomial 42,[214, 7, 183],⟨areaIndex (0,4,5),true,(150183/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 7, 184],⟨areaIndex (2,4,5),true,(180143/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 195, 181],⟨areaIndex (2,5,9),true,(42507/125000)⟩⟩,
   .regular ⟨.polynomial 46,[190, 8, 181],⟨areaIndex (3,5,9),true,(41797/125000)⟩⟩, .regular ⟨.polynomial 44,[187, 6, 182],⟨areaIndex (4,5,9),true,(30627/100000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(69373/100000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(82493/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(82493/125000)⟩, ⟨areaIndex (2,5,9),false,(69373/100000)⟩, ⟨areaIndex (4,5,9),true,(30627/100000)⟩,
   ⟨areaIndex (3,5,9),true,(41797/125000)⟩, ⟨areaIndex (2,5,9),true,(42507/125000)⟩, ⟨areaIndex (2,4,5),true,(180143/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150183/500000)⟩, ⟨areaIndex (0,3,9),true,(145527/500000)⟩, ⟨areaIndex (0,3,7),true,(52527/500000)⟩,
   ⟨areaIndex (4,8,9),true,(12027/100000)⟩, ⟨areaIndex (2,4,8),true,(14093/100000)⟩, ⟨areaIndex (1,4,7),true,(202187/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[22],⟨areaIndex (1,2,5),true,(303879/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(150183/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22],⟨areaIndex (2,4,5),false,(686173/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(319857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[185, 196, 222, 12, 237, 26, 219],⟨areaIndex (1,2,7),true,(23583/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[185, 195, 19, 226, 13, 37, 23],⟨areaIndex (3,7,8),true,(67867/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[186, 196, 20, 227, 13, 202, 9],⟨areaIndex (3,8,9),true,(297/2000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[186, 214, 220, 2, 162, 17, 204],⟨areaIndex (4,7,8),true,(99509/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[185, 198, 38, 163, 3, 212, 23],⟨areaIndex (2,7,8),true,(25651/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[185, 197, 219, 20, 40, 230, 32],⟨areaIndex (0,7,8),true,(30227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[6, 42, 214, 217, 243, 242, 241],⟨areaIndex (0,1,7),true,(55103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[7, 43, 215, 218, 10, 225, 32],⟨areaIndex (1,5,7),true,(70803/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(70803/200000)⟩, ⟨areaIndex (0,1,7),true,(55103/500000)⟩, ⟨areaIndex (0,7,8),true,(30227/200000)⟩,
   ⟨areaIndex (2,7,8),true,(25651/250000)⟩, ⟨areaIndex (4,7,8),true,(99509/1000000)⟩, ⟨areaIndex (3,8,9),true,(297/2000)⟩,
   ⟨areaIndex (3,7,8),true,(67867/500000)⟩, ⟨areaIndex (1,2,7),true,(23583/200000)⟩, ⟨areaIndex (2,3,4),false,(319857/500000)⟩,
   ⟨areaIndex (2,4,5),false,(686173/1000000)⟩, ⟨areaIndex (0,2,5),true,(150183/500000)⟩, ⟨areaIndex (1,2,5),true,(303879/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[8, 44, 216, 219, 38, 17],⟨areaIndex (2,5,7),true,(154479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 45, 217, 220, 156, 212],⟨areaIndex (3,5,7),false,(314883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[184, 202, 214, 218, 12, 20, 38],⟨areaIndex (0,5,7),true,(332303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[43, 199, 215, 6, 35, 212, 211],⟨areaIndex (3,4,7),true,(4007/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 203, 10, 210, 248, 246, 5],⟨areaIndex (0,1,8),true,(13387/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 204, 11, 211, 231, 5],⟨areaIndex (1,5,8),true,(18017/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 205, 12, 212, 44, 5],⟨areaIndex (2,5,8),true,(126527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[165, 204, 12, 213, 190, 20],⟨areaIndex (2,8,9),false,(58181/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[20, 205, 29, 210, 26, 44],⟨areaIndex (0,5,8),true,(114783/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 208],⟨areaIndex (2,3,5),true,(351227/500000)⟩⟩,
   .regular ⟨.polynomial 26,[243, 1, 212],⟨areaIndex (0,4,5),true,(300783/1000000)⟩⟩, .regular ⟨.polynomial 27,[8, 241, 209],⟨areaIndex (0,5,9),true,(518303/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(518303/1000000)⟩, ⟨areaIndex (0,4,5),true,(300783/1000000)⟩, ⟨areaIndex (2,3,5),true,(351227/500000)⟩,
   ⟨areaIndex (0,5,8),true,(114783/1000000)⟩, ⟨areaIndex (2,8,9),false,(58181/100000)⟩, ⟨areaIndex (2,5,8),true,(126527/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18017/125000)⟩, ⟨areaIndex (0,1,8),true,(13387/125000)⟩, ⟨areaIndex (3,4,7),true,(4007/31250)⟩,
   ⟨areaIndex (0,5,7),true,(332303/1000000)⟩, ⟨areaIndex (3,5,7),false,(314883/500000)⟩, ⟨areaIndex (2,5,7),true,(154479/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 28,[14, 242, 208],⟨areaIndex (0,8,9),true,(67427/200000)⟩⟩, .regular ⟨.polynomial 29,[20, 238, 232],⟨areaIndex (1,2,3),true,(60783/200000)⟩⟩,
   .regular ⟨.polynomial 30,[181, 8, 216],⟨areaIndex (1,4,5),true,(66157/200000)⟩⟩, .regular ⟨.polynomial 31,[234, 231, 11],⟨areaIndex (2,3,4),true,(19639/62500)⟩⟩,
   .regular ⟨.polynomial 32,[38, 9, 218],⟨areaIndex (2,4,5),true,(360457/1000000)⟩⟩, .regular ⟨.polynomial 33,[223, 23, 216],⟨areaIndex (3,5,7),true,(160867/500000)⟩⟩,
   .regular ⟨.polynomial 34,[224, 23, 215],⟨areaIndex (3,5,9),true,(669/2000)⟩⟩, .regular ⟨.polynomial 35,[221, 23, 218],⟨areaIndex (4,5,7),true,(285509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[10, 236, 239, 3, 28],⟨areaIndex (2,5,7),true,(154523/1000000)⟩⟩, .regular ⟨.polynomial 36,[10, 218, 9, 223, 33],⟨areaIndex (0,5,8),true,(57713/500000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 221, 1, 228, 20],⟨areaIndex (2,5,8),true,(126553/1000000)⟩⟩, .regular ⟨.polynomial 45,[229, 237, 220, 7, 4, 45, 32],⟨areaIndex (3,8,9),true,(149103/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(149103/1000000)⟩, ⟨areaIndex (2,5,8),true,(126553/1000000)⟩, ⟨areaIndex (0,5,8),true,(57713/500000)⟩,
   ⟨areaIndex (2,5,7),true,(154523/1000000)⟩, ⟨areaIndex (4,5,7),true,(285509/1000000)⟩, ⟨areaIndex (3,5,9),true,(669/2000)⟩,
   ⟨areaIndex (3,5,7),true,(160867/500000)⟩, ⟨areaIndex (2,4,5),true,(360457/1000000)⟩, ⟨areaIndex (2,3,4),true,(19639/62500)⟩,
   ⟨areaIndex (1,4,5),true,(66157/200000)⟩, ⟨areaIndex (1,2,3),true,(60783/200000)⟩, ⟨areaIndex (0,8,9),true,(67427/200000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 11,[10, 4, 250, 240, 35, 20, 179],⟨areaIndex (1,4,7),true,(202407/1000000)⟩⟩, .regular ⟨.polynomial 38,[264, 227, 15, 258, 35, 234, 219],⟨areaIndex (2,4,8),true,(141273/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 259, 14, 235, 45, 228, 220],⟨areaIndex (4,8,9),true,(60433/500000)⟩⟩, .regular ⟨.polynomial 40,[271, 225, 252, 15, 28, 8, 214],⟨areaIndex (0,3,7),true,(26377/250000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 258, 232],⟨areaIndex (0,3,9),true,(72877/250000)⟩⟩, .regular ⟨.polynomial 42,[262, 7, 231],⟨areaIndex (0,4,5),true,(150713/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 7, 232],⟨areaIndex (2,4,5),true,(180413/500000)⟩⟩, .regular ⟨.polynomial 18,[10, 243, 229],⟨areaIndex (2,5,9),true,(340523/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[238, 8, 229],⟨areaIndex (3,5,9),true,(335103/1000000)⟩⟩, .regular ⟨.polynomial 44,[235, 6, 230],⟨areaIndex (4,5,9),true,(153433/500000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(346567/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(659477/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(659477/1000000)⟩, ⟨areaIndex (2,5,9),false,(346567/500000)⟩, ⟨areaIndex (4,5,9),true,(153433/500000)⟩,
   ⟨areaIndex (3,5,9),true,(335103/1000000)⟩, ⟨areaIndex (2,5,9),true,(340523/1000000)⟩, ⟨areaIndex (2,4,5),true,(180413/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150713/500000)⟩, ⟨areaIndex (0,3,9),true,(72877/250000)⟩, ⟨areaIndex (0,3,7),true,(26377/250000)⟩,
   ⟨areaIndex (4,8,9),true,(60433/500000)⟩, ⟨areaIndex (2,4,8),true,(141273/1000000)⟩, ⟨areaIndex (1,4,7),true,(202407/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 21,[22],⟨areaIndex (1,2,5),true,(60783/200000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(150713/500000)⟩⟩,
   .regular ⟨.polynomial 24,[22],⟨areaIndex (2,4,5),false,(42861/62500)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(319587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[233, 244, 270, 12, 285, 26, 267],⟨areaIndex (1,2,7),true,(117919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[233, 243, 19, 274, 13, 37, 23],⟨areaIndex (3,7,8),true,(68189/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[233, 261, 267, 1, 209, 16, 251],⟨areaIndex (4,7,8),true,(19911/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[232, 245, 37, 210, 2, 259, 22],⟨areaIndex (2,7,8),true,(1604/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[232, 244, 266, 19, 39, 277, 31],⟨areaIndex (0,7,8),true,(151513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 41, 261, 264, 290, 289, 288],⟨areaIndex (0,1,7),true,(5511/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 42, 262, 265, 9, 272, 31],⟨areaIndex (1,5,7),true,(35411/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 43, 263, 266, 37, 16],⟨areaIndex (2,5,7),true,(154707/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(154707/1000000)⟩, ⟨areaIndex (1,5,7),true,(35411/100000)⟩, ⟨areaIndex (0,1,7),true,(5511/50000)⟩,
   ⟨areaIndex (0,7,8),true,(151513/1000000)⟩, ⟨areaIndex (2,7,8),true,(1604/15625)⟩, ⟨areaIndex (4,7,8),true,(19911/200000)⟩,
   ⟨areaIndex (3,7,8),true,(68189/500000)⟩, ⟨areaIndex (1,2,7),true,(117919/1000000)⟩, ⟨areaIndex (2,3,4),false,(319587/500000)⟩,
   ⟨areaIndex (2,4,5),false,(42861/62500)⟩, ⟨areaIndex (0,2,5),true,(150713/500000)⟩, ⟨areaIndex (1,2,5),true,(60783/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 44, 264, 267, 203, 259],⟨areaIndex (3,5,7),false,(629531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[231, 249, 261, 265, 11, 19, 37],⟨areaIndex (0,5,7),true,(5216/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[42, 246, 262, 6, 34, 259, 258],⟨areaIndex (3,4,7),true,(128361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 250, 9, 257, 295, 293, 5],⟨areaIndex (0,1,8),true,(107103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 251, 10, 258, 278, 5],⟨areaIndex (1,5,8),true,(36051/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 252, 11, 259, 43, 5],⟨areaIndex (2,5,8),true,(126627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,9, true⟩,[212, 251, 30, 260, 237, 19],⟨areaIndex (2,8,9),false,(116271/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[19, 252, 28, 257, 25, 43],⟨areaIndex (0,5,8),true,(57799/500000)⟩⟩,
   .regular ⟨.polynomial 25,[12, 255],⟨areaIndex (2,3,5),true,(351253/500000)⟩⟩, .regular ⟨.polynomial 26,[290, 1, 259],⟨areaIndex (0,4,5),true,(150799/500000)⟩⟩,
   .regular ⟨.polynomial 27,[8, 288, 256],⟨areaIndex (0,5,9),true,(32489/62500)⟩⟩, .regular ⟨.polynomial 28,[14, 289, 255],⟨areaIndex (0,8,9),true,(337513/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(337513/1000000)⟩, ⟨areaIndex (0,5,9),true,(32489/62500)⟩, ⟨areaIndex (0,4,5),true,(150799/500000)⟩,
   ⟨areaIndex (2,3,5),true,(351253/500000)⟩, ⟨areaIndex (0,5,8),true,(57799/500000)⟩, ⟨areaIndex (2,8,9),false,(116271/200000)⟩,
   ⟨areaIndex (2,5,8),true,(126627/1000000)⟩, ⟨areaIndex (1,5,8),true,(36051/250000)⟩, ⟨areaIndex (0,1,8),true,(107103/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128361/1000000)⟩, ⟨areaIndex (0,5,7),true,(5216/15625)⟩, ⟨areaIndex (3,5,7),false,(629531/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 29,[19, 285, 279],⟨areaIndex (1,2,3),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 30,[228, 8, 263],⟨areaIndex (1,4,5),true,(330853/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[281, 278, 11],⟨areaIndex (2,3,4),true,(314361/1000000)⟩⟩, .regular ⟨.polynomial 32,[37, 9, 265],⟨areaIndex (2,4,5),true,(3609/10000)⟩⟩,
   .regular ⟨.polynomial 33,[270, 22, 263],⟨areaIndex (3,5,7),true,(161189/500000)⟩⟩, .regular ⟨.polynomial 35,[267, 22, 264],⟨areaIndex (4,5,7),true,(57111/200000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 282, 285, 2, 26],⟨areaIndex (2,5,7),true,(6189/40000)⟩⟩, .regular ⟨.polynomial 36,[9, 264, 8, 269, 31],⟨areaIndex (0,5,8),true,(115837/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[11, 267, 1, 274, 19],⟨areaIndex (2,5,8),true,(126637/1000000)⟩⟩, .regular ⟨.polynomial 45,[275, 283, 266, 6, 36, 43, 30],⟨areaIndex (3,8,9),true,(299/2000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 4, 296, 286, 33, 19, 225],⟨areaIndex (1,4,7),true,(8099/40000)⟩⟩, .regular ⟨.polynomial 38,[310, 273, 14, 304, 33, 280, 265],⟨areaIndex (2,4,8),true,(14139/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(14139/100000)⟩, ⟨areaIndex (1,4,7),true,(8099/40000)⟩, ⟨areaIndex (3,8,9),true,(299/2000)⟩,
   ⟨areaIndex (2,5,8),true,(126637/1000000)⟩, ⟨areaIndex (0,5,8),true,(115837/1000000)⟩, ⟨areaIndex (2,5,7),true,(6189/40000)⟩,
   ⟨areaIndex (4,5,7),true,(57111/200000)⟩, ⟨areaIndex (3,5,7),true,(161189/500000)⟩, ⟨areaIndex (2,4,5),true,(3609/10000)⟩,
   ⟨areaIndex (2,3,4),true,(314361/1000000)⟩, ⟨areaIndex (1,4,5),true,(330853/1000000)⟩, ⟨areaIndex (1,2,3),true,(303919/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[39, 305, 13, 281, 43, 274, 266],⟨areaIndex (4,8,9),true,(60569/500000)⟩⟩, .regular ⟨.polynomial 40,[317, 271, 298, 14, 27, 40, 260],⟨areaIndex (0,3,7),true,(10573/100000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 304, 278],⟨areaIndex (0,3,9),true,(29173/100000)⟩⟩, .regular ⟨.polynomial 42,[308, 7, 277],⟨areaIndex (0,4,5),true,(301837/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 7, 278],⟨areaIndex (2,4,5),true,(361027/1000000)⟩⟩, .regular ⟨.polynomial 18,[10, 289, 275],⟨areaIndex (2,5,9),true,(13629/40000)⟩⟩,
   .regular ⟨.polynomial 46,[284, 8, 275],⟨areaIndex (3,5,9),true,(671/2000)⟩⟩, .regular ⟨.polynomial 44,[281, 6, 276],⟨areaIndex (4,5,9),true,(153569/500000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(346431/500000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(26371/40000)⟩⟩,
   .regular ⟨.polynomial 21,[21],⟨areaIndex (1,2,5),true,(303919/1000000)⟩⟩, .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(301837/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(301837/1000000)⟩, ⟨areaIndex (1,2,5),true,(303919/1000000)⟩, ⟨areaIndex (4,5,9),false,(26371/40000)⟩,
   ⟨areaIndex (2,5,9),false,(346431/500000)⟩, ⟨areaIndex (4,5,9),true,(153569/500000)⟩, ⟨areaIndex (3,5,9),true,(671/2000)⟩,
   ⟨areaIndex (2,5,9),true,(13629/40000)⟩, ⟨areaIndex (2,4,5),true,(361027/1000000)⟩, ⟨areaIndex (0,4,5),true,(301837/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(29173/100000)⟩, ⟨areaIndex (0,3,7),true,(10573/100000)⟩, ⟨areaIndex (4,8,9),true,(60569/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 24,[21],⟨areaIndex (2,4,5),false,(685639/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(638973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[279, 290, 316, 12, 331, 25, 313],⟨areaIndex (1,2,7),true,(737/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[279, 289, 19, 320, 13, 36, 22],⟨areaIndex (3,7,8),true,(136653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[279, 307, 313, 1, 255, 16, 297],⟨areaIndex (4,7,8),true,(99571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[278, 291, 36, 256, 2, 305, 22],⟨areaIndex (2,7,8),true,(102679/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[278, 290, 312, 19, 38, 323, 30],⟨areaIndex (0,7,8),true,(75811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[5, 40, 307, 310, 336, 335, 334],⟨areaIndex (0,1,7),true,(55113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[6, 41, 308, 311, 9, 318, 30],⟨areaIndex (1,5,7),true,(354139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[7, 42, 309, 312, 36, 16],⟨areaIndex (2,5,7),true,(154793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[8, 43, 310, 313, 249, 305],⟨areaIndex (3,5,7),false,(157361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[277, 295, 307, 311, 11, 19, 36],⟨areaIndex (0,5,7),true,(334401/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(334401/1000000)⟩, ⟨areaIndex (3,5,7),false,(157361/250000)⟩, ⟨areaIndex (2,5,7),true,(154793/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(354139/1000000)⟩, ⟨areaIndex (0,1,7),true,(55113/500000)⟩, ⟨areaIndex (0,7,8),true,(75811/500000)⟩,
   ⟨areaIndex (2,7,8),true,(102679/1000000)⟩, ⟨areaIndex (4,7,8),true,(99571/1000000)⟩, ⟨areaIndex (3,7,8),true,(136653/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(737/6250)⟩, ⟨areaIndex (2,3,4),false,(638973/1000000)⟩, ⟨areaIndex (2,4,5),false,(685639/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[41, 292, 308, 6, 33, 305, 304],⟨areaIndex (3,4,7),true,(128411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 296, 9, 303, 341, 339, 5],⟨areaIndex (0,1,8),true,(53553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[3, 297, 10, 304, 324, 5],⟨areaIndex (1,5,8),true,(36057/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[4, 298, 11, 305, 42, 5],⟨areaIndex (2,5,8),true,(25333/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[18, 297, 27, 302, 24, 41],⟨areaIndex (0,5,8),true,(57953/500000)⟩⟩, .regular ⟨.polynomial 25,[11, 300],⟨areaIndex (2,3,5),true,(702529/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[335, 1, 304],⟨areaIndex (0,4,5),true,(150953/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 333, 301],⟨areaIndex (0,5,9),true,(520401/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 334, 300],⟨areaIndex (0,8,9),true,(168811/500000)⟩⟩, .regular ⟨.polynomial 29,[18, 330, 324],⟨areaIndex (1,2,3),true,(3799/12500)⟩⟩,
   .regular ⟨.polynomial 30,[273, 7, 308],⟨areaIndex (1,4,5),true,(330877/1000000)⟩⟩, .regular ⟨.polynomial 31,[326, 323, 10],⟨areaIndex (2,3,4),true,(314411/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314411/1000000)⟩, ⟨areaIndex (1,4,5),true,(330877/1000000)⟩, ⟨areaIndex (1,2,3),true,(3799/12500)⟩,
   ⟨areaIndex (0,8,9),true,(168811/500000)⟩, ⟨areaIndex (0,5,9),true,(520401/1000000)⟩, ⟨areaIndex (0,4,5),true,(150953/500000)⟩,
   ⟨areaIndex (2,3,5),true,(702529/1000000)⟩, ⟨areaIndex (0,5,8),true,(57953/500000)⟩, ⟨areaIndex (2,5,8),true,(25333/200000)⟩,
   ⟨areaIndex (1,5,8),true,(36057/250000)⟩, ⟨areaIndex (0,1,8),true,(53553/500000)⟩, ⟨areaIndex (3,4,7),true,(128411/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[36, 8, 310],⟨areaIndex (2,4,5),true,(72211/200000)⟩⟩, .regular ⟨.polynomial 33,[315, 21, 308],⟨areaIndex (3,5,7),true,(322653/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[312, 21, 309],⟨areaIndex (4,5,7),true,(285571/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 327, 330, 2, 25],⟨areaIndex (2,5,7),true,(387/2500)⟩⟩,
   .regular ⟨.polynomial 36,[9, 309, 8, 314, 30],⟨areaIndex (0,5,8),true,(115997/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 312, 1, 319, 18],⟨areaIndex (2,5,8),true,(126669/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 332, 312, 6, 34, 333, 269],⟨areaIndex (4,7,9),true,(23253/250000)⟩⟩, .regular ⟨.polynomial 45,[321, 329, 312, 7, 36, 43, 30],⟨areaIndex (3,8,9),true,(5987/40000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 5, 342, 332, 33, 19, 271],⟨areaIndex (1,4,7),true,(101249/500000)⟩⟩, .regular ⟨.polynomial 38,[356, 319, 15, 350, 33, 326, 311],⟨areaIndex (2,4,8),true,(35359/250000)⟩⟩,
   .regular ⟨.polynomial 39,[39, 351, 14, 327, 43, 320, 312],⟨areaIndex (4,8,9),true,(7579/62500)⟩⟩, .regular ⟨.polynomial 40,[363, 317, 344, 15, 27, 40, 306],⟨areaIndex (0,3,7),true,(52917/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(52917/500000)⟩, ⟨areaIndex (4,8,9),true,(7579/62500)⟩, ⟨areaIndex (2,4,8),true,(35359/250000)⟩,
   ⟨areaIndex (1,4,7),true,(101249/500000)⟩, ⟨areaIndex (3,8,9),true,(5987/40000)⟩, ⟨areaIndex (4,7,9),true,(23253/250000)⟩,
   ⟨areaIndex (2,5,8),true,(126669/1000000)⟩, ⟨areaIndex (0,5,8),true,(115997/1000000)⟩, ⟨areaIndex (2,5,7),true,(387/2500)⟩,
   ⟨areaIndex (4,5,7),true,(285571/1000000)⟩, ⟨areaIndex (3,5,7),true,(322653/1000000)⟩, ⟨areaIndex (2,4,5),true,(72211/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 13,[12, 318, 336, 41, 339, 40, 39],⟨areaIndex (3,4,7),true,(6423/50000)⟩⟩, .regular ⟨.polynomial 41,[1, 351, 325],⟨areaIndex (0,3,9),true,(145917/500000)⟩⟩,
   .regular ⟨.polynomial 42,[355, 9, 324],⟨areaIndex (0,4,5),true,(301997/1000000)⟩⟩, .regular ⟨.polynomial 17,[342, 339, 2],⟨areaIndex (2,3,4),true,(15723/50000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 10, 326],⟨areaIndex (2,4,5),true,(72221/200000)⟩⟩, .regular ⟨.polynomial 48,[341, 337, 10],⟨areaIndex (2,4,9),true,(69753/250000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 338, 324],⟨areaIndex (2,5,9),true,(213/625)⟩⟩, .regular ⟨.polynomial 46,[333, 11, 324],⟨areaIndex (3,5,9),true,(13427/40000)⟩⟩,
   .regular ⟨.polynomial 44,[330, 9, 325],⟨areaIndex (4,5,9),true,(4801/15625)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(10824/15625)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(412/625)⟩⟩, .regular ⟨.polynomial 21,[25],⟨areaIndex (1,2,5),true,(3799/12500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(3799/12500)⟩, ⟨areaIndex (4,5,9),false,(412/625)⟩, ⟨areaIndex (2,5,9),false,(10824/15625)⟩,
   ⟨areaIndex (4,5,9),true,(4801/15625)⟩, ⟨areaIndex (3,5,9),true,(13427/40000)⟩, ⟨areaIndex (2,5,9),true,(213/625)⟩,
   ⟨areaIndex (2,4,9),true,(69753/250000)⟩, ⟨areaIndex (2,4,5),true,(72221/200000)⟩, ⟨areaIndex (2,3,4),true,(15723/50000)⟩,
   ⟨areaIndex (0,4,5),true,(301997/1000000)⟩, ⟨areaIndex (0,3,9),true,(145917/500000)⟩, ⟨areaIndex (3,4,7),true,(6423/50000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[9],⟨areaIndex (0,2,5),true,(301997/1000000)⟩⟩, .regular ⟨.polynomial 24,[9],⟨areaIndex (2,4,5),false,(34277/50000)⟩⟩,
   .regular ⟨.polynomial 24,[9],⟨areaIndex (2,3,4),false,(127779/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[327, 337, 22, 368, 15, 14, 25],⟨areaIndex (3,7,8),true,(68391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[327, 355, 361, 49, 303, 18, 345],⟨areaIndex (4,7,8),true,(99577/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[326, 339, 38, 304, 50, 353, 25],⟨areaIndex (2,7,8),true,(102687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[326, 23, 360, 21, 40, 371, 33],⟨areaIndex (0,7,8),true,(75827/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[4, 18, 355, 358, 384, 383, 382],⟨areaIndex (0,1,7),true,(27557/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[5, 19, 356, 359, 8, 366, 33],⟨areaIndex (1,5,7),true,(354149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[6, 20, 357, 360, 39, 16],⟨areaIndex (2,5,7),true,(77413/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 21, 358, 361, 297, 353],⟨areaIndex (3,5,7),false,(62941/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[325, 28, 355, 359, 10, 20, 39],⟨areaIndex (0,5,7),true,(334623/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(334623/1000000)⟩, ⟨areaIndex (3,5,7),false,(62941/100000)⟩, ⟨areaIndex (2,5,7),true,(77413/500000)⟩,
   ⟨areaIndex (1,5,7),true,(354149/1000000)⟩, ⟨areaIndex (0,1,7),true,(27557/250000)⟩, ⟨areaIndex (0,7,8),true,(75827/500000)⟩,
   ⟨areaIndex (2,7,8),true,(102687/1000000)⟩, ⟨areaIndex (4,7,8),true,(99577/1000000)⟩, ⟨areaIndex (3,7,8),true,(68391/500000)⟩,
   ⟨areaIndex (2,3,4),false,(127779/200000)⟩, ⟨areaIndex (2,4,5),false,(34277/50000)⟩, ⟨areaIndex (0,2,5),true,(301997/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 343, 8, 350, 388, 386, 4],⟨areaIndex (0,1,8),true,(107107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,5, true⟩,[2, 344, 9, 351, 371, 4],⟨areaIndex (1,5,8),true,(144237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[3, 345, 10, 352, 44, 4],⟨areaIndex (2,5,8),true,(3167/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[16, 344, 28, 349, 24, 43],⟨areaIndex (0,5,8),true,(116023/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 347],⟨areaIndex (2,3,5),true,(702537/1000000)⟩⟩, .regular ⟨.polynomial 26,[382, 1, 351],⟨areaIndex (0,4,5),true,(302023/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[6, 380, 348],⟨areaIndex (0,5,9),true,(520623/1000000)⟩⟩, .regular ⟨.polynomial 28,[12, 381, 347],⟨areaIndex (0,8,9),true,(168827/500000)⟩⟩,
   .regular ⟨.polynomial 32,[34, 5, 354],⟨areaIndex (2,4,5),true,(90279/250000)⟩⟩, .regular ⟨.polynomial 33,[359, 17, 352],⟨areaIndex (3,5,7),true,(161391/500000)⟩⟩,
   .regular ⟨.polynomial 35,[356, 17, 353],⟨areaIndex (4,5,7),true,(285577/1000000)⟩⟩, .regular ⟨.polynomial 2,[6, 371, 374, 2, 20],⟨areaIndex (2,5,7),true,(154829/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(154829/1000000)⟩, ⟨areaIndex (4,5,7),true,(285577/1000000)⟩, ⟨areaIndex (3,5,7),true,(161391/500000)⟩,
   ⟨areaIndex (2,4,5),true,(90279/250000)⟩, ⟨areaIndex (0,8,9),true,(168827/500000)⟩, ⟨areaIndex (0,5,9),true,(520623/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(302023/1000000)⟩, ⟨areaIndex (2,3,5),true,(702537/1000000)⟩, ⟨areaIndex (0,5,8),true,(116023/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(3167/25000)⟩, ⟨areaIndex (1,5,8),true,(144237/1000000)⟩, ⟨areaIndex (0,1,8),true,(107107/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 36,[6, 353, 5, 358, 25],⟨areaIndex (0,5,8),true,(58029/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 356, 1, 363, 14],⟨areaIndex (2,5,8),true,(63341/500000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 376, 356, 34, 29, 377, 313],⟨areaIndex (4,7,9),true,(9303/100000)⟩⟩, .regular ⟨.polynomial 45,[365, 33, 356, 35, 31, 41, 25],⟨areaIndex (3,8,9),true,(37441/250000)⟩⟩,
   .regular ⟨.polynomial 11,[54, 5, 386, 376, 28, 39, 315],⟨areaIndex (1,4,7),true,(202517/1000000)⟩⟩, .regular ⟨.polynomial 38,[400, 363, 12, 394, 28, 370, 355],⟨areaIndex (2,4,8),true,(70727/500000)⟩⟩,
   .regular ⟨.polynomial 39,[34, 395, 11, 371, 40, 364, 356],⟨areaIndex (4,8,9),true,(121317/1000000)⟩⟩, .regular ⟨.polynomial 40,[407, 361, 388, 12, 23, 35, 350],⟨areaIndex (0,3,7),true,(105877/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[40, 362, 380, 36, 383, 35, 34],⟨areaIndex (3,4,7),true,(128531/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 395, 369],⟨areaIndex (0,3,9),true,(291877/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[399, 9, 368],⟨areaIndex (0,4,5),true,(151029/500000)⟩⟩, .regular ⟨.polynomial 17,[386, 383, 2],⟨areaIndex (2,3,4),true,(314531/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(314531/1000000)⟩, ⟨areaIndex (0,4,5),true,(151029/500000)⟩, ⟨areaIndex (0,3,9),true,(291877/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(128531/1000000)⟩, ⟨areaIndex (0,3,7),true,(105877/1000000)⟩, ⟨areaIndex (4,8,9),true,(121317/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70727/500000)⟩, ⟨areaIndex (1,4,7),true,(202517/1000000)⟩, ⟨areaIndex (3,8,9),true,(37441/250000)⟩,
   ⟨areaIndex (4,7,9),true,(9303/100000)⟩, ⟨areaIndex (2,5,8),true,(63341/500000)⟩, ⟨areaIndex (0,5,8),true,(58029/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 43,[6, 10, 370],⟨areaIndex (2,4,5),true,(22571/62500)⟩⟩, .regular ⟨.polynomial 48,[385, 381, 10],⟨areaIndex (2,4,9),true,(27903/100000)⟩⟩,
   .regular ⟨.polynomial 18,[14, 382, 368],⟨areaIndex (2,5,9),true,(340829/1000000)⟩⟩, .regular ⟨.polynomial 46,[377, 11, 368],⟨areaIndex (3,5,9),true,(83941/250000)⟩⟩,
   .regular ⟨.polynomial 44,[374, 9, 369],⟨areaIndex (4,5,9),true,(307317/1000000)⟩⟩, .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(692683/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(659171/1000000)⟩⟩, .regular ⟨.polynomial 22,[8],⟨areaIndex (0,2,5),true,(151029/500000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (2,4,5),false,(685469/1000000)⟩⟩, .regular ⟨.polynomial 24,[8],⟨areaIndex (2,3,4),false,(39929/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[370, 380, 21, 411, 14, 13, 24],⟨areaIndex (3,7,8),true,(68421/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[370, 398, 404, 92, 346, 17, 388],⟨areaIndex (4,7,8),true,(4979/50000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(4979/50000)⟩, ⟨areaIndex (3,7,8),true,(68421/500000)⟩, ⟨areaIndex (2,3,4),false,(39929/62500)⟩,
   ⟨areaIndex (2,4,5),false,(685469/1000000)⟩, ⟨areaIndex (0,2,5),true,(151029/500000)⟩, ⟨areaIndex (4,5,9),false,(659171/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(692683/1000000)⟩, ⟨areaIndex (4,5,9),true,(307317/1000000)⟩, ⟨areaIndex (3,5,9),true,(83941/250000)⟩,
   ⟨areaIndex (2,5,9),true,(340829/1000000)⟩, ⟨areaIndex (2,4,9),true,(27903/100000)⟩, ⟨areaIndex (2,4,5),true,(22571/62500)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[369, 382, 34, 347, 93, 396, 24],⟨areaIndex (2,7,8),true,(102691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[369, 22, 403, 20, 36, 414, 29],⟨areaIndex (0,7,8),true,(151667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[4, 17, 398, 401, 33, 13],⟨areaIndex (2,5,7),true,(154839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[5, 18, 399, 402, 338, 394],⟨areaIndex (3,5,7),false,(629397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[366, 25, 396, 400, 8, 17, 33],⟨areaIndex (0,5,7),true,(83677/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[1, 384, 6, 391, 429, 427, 45],⟨areaIndex (0,1,8),true,(26777/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 385, 7, 392, 37, 3],⟨areaIndex (2,5,8),true,(63343/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 384, 24, 389, 20, 36],⟨areaIndex (0,5,8),true,(116069/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 387],⟨areaIndex (2,3,5),true,(702541/1000000)⟩⟩, .regular ⟨.polynomial 26,[422, 1, 391],⟨areaIndex (0,4,5),true,(302069/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 420, 388],⟨areaIndex (0,5,9),true,(130177/250000)⟩⟩, .regular ⟨.polynomial 28,[9, 421, 387],⟨areaIndex (0,8,9),true,(337667/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(337667/1000000)⟩, ⟨areaIndex (0,5,9),true,(130177/250000)⟩, ⟨areaIndex (0,4,5),true,(302069/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702541/1000000)⟩, ⟨areaIndex (0,5,8),true,(116069/1000000)⟩, ⟨areaIndex (2,5,8),true,(63343/500000)⟩,
   ⟨areaIndex (0,1,8),true,(26777/250000)⟩, ⟨areaIndex (0,5,7),true,(83677/250000)⟩, ⟨areaIndex (3,5,7),false,(629397/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(154839/1000000)⟩, ⟨areaIndex (0,7,8),true,(151667/1000000)⟩, ⟨areaIndex (2,7,8),true,(102691/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 32,[30, 5, 394],⟨areaIndex (2,4,5),true,(18057/50000)⟩⟩, .regular ⟨.polynomial 33,[399, 14, 392],⟨areaIndex (3,5,7),true,(161421/500000)⟩⟩,
   .regular ⟨.polynomial 35,[396, 14, 393],⟨areaIndex (4,5,7),true,(14279/50000)⟩⟩, .regular ⟨.polynomial 2,[6, 411, 414, 2, 17],⟨areaIndex (2,5,7),true,(3871/25000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 393, 5, 398, 21],⟨areaIndex (0,5,8),true,(58041/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 396, 1, 403, 13],⟨areaIndex (2,5,8),true,(126687/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[3, 416, 396, 30, 25, 417, 353],⟨areaIndex (4,7,9),true,(93043/1000000)⟩⟩, .regular ⟨.polynomial 45,[405, 29, 396, 31, 27, 37, 22],⟨areaIndex (3,8,9),true,(149819/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[94, 5, 426, 416, 68, 35, 355],⟨areaIndex (1,4,7),true,(202541/1000000)⟩⟩, .regular ⟨.polynomial 38,[440, 403, 12, 434, 25, 410, 395],⟨areaIndex (2,4,8),true,(141461/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[30, 435, 11, 411, 36, 404, 396],⟨areaIndex (4,8,9),true,(6067/50000)⟩⟩, .regular ⟨.polynomial 40,[447, 401, 428, 12, 63, 31, 390],⟨areaIndex (0,3,7),true,(21179/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(21179/200000)⟩, ⟨areaIndex (4,8,9),true,(6067/50000)⟩, ⟨areaIndex (2,4,8),true,(141461/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(202541/1000000)⟩, ⟨areaIndex (3,8,9),true,(149819/1000000)⟩, ⟨areaIndex (4,7,9),true,(93043/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(126687/1000000)⟩, ⟨areaIndex (0,5,8),true,(58041/500000)⟩, ⟨areaIndex (2,5,7),true,(3871/25000)⟩,
   ⟨areaIndex (4,5,7),true,(14279/50000)⟩, ⟨areaIndex (3,5,7),true,(161421/500000)⟩, ⟨areaIndex (2,4,5),true,(18057/50000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 13,[36, 402, 420, 32, 423, 31, 30],⟨areaIndex (3,4,7),true,(128569/1000000)⟩⟩, .regular ⟨.polynomial 41,[1, 435, 409],⟨areaIndex (0,3,9),true,(58379/200000)⟩⟩,
   .regular ⟨.polynomial 42,[439, 9, 408],⟨areaIndex (0,4,5),true,(151041/500000)⟩⟩, .regular ⟨.polynomial 17,[426, 423, 2],⟨areaIndex (2,3,4),true,(314569/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 10, 410],⟨areaIndex (2,4,5),true,(90287/250000)⟩⟩, .regular ⟨.polynomial 18,[13, 421, 407],⟨areaIndex (2,5,9),true,(8521/25000)⟩⟩,
   .regular ⟨.polynomial 46,[416, 10, 407],⟨areaIndex (3,5,9),true,(335819/1000000)⟩⟩, .regular ⟨.polynomial 44,[413, 8, 408],⟨areaIndex (4,5,9),true,(15367/50000)⟩⟩,
   .regular ⟨.polynomial 19,[0],⟨areaIndex (2,5,9),false,(34633/50000)⟩⟩, .regular ⟨.polynomial 19,[3],⟨areaIndex (4,5,9),false,(16479/25000)⟩⟩,
   .regular ⟨.polynomial 22,[7],⟨areaIndex (0,2,5),true,(151041/500000)⟩⟩, .regular ⟨.polynomial 24,[6],⟨areaIndex (2,3,4),false,(159713/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(159713/250000)⟩, ⟨areaIndex (0,2,5),true,(151041/500000)⟩, ⟨areaIndex (4,5,9),false,(16479/25000)⟩,
   ⟨areaIndex (2,5,9),false,(34633/50000)⟩, ⟨areaIndex (4,5,9),true,(15367/50000)⟩, ⟨areaIndex (3,5,9),true,(335819/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(8521/25000)⟩, ⟨areaIndex (2,4,5),true,(90287/250000)⟩, ⟨areaIndex (2,3,4),true,(314569/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(151041/500000)⟩, ⟨areaIndex (0,3,9),true,(58379/200000)⟩, ⟨areaIndex (3,4,7),true,(128569/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[408, 418, 19, 449, 12, 11, 22],⟨areaIndex (3,7,8),true,(13687/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,8, true⟩,[405, 18, 439, 16, 31, 450, 25],⟨areaIndex (0,7,8),true,(151677/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[2, 13, 434, 437, 29, 9],⟨areaIndex (2,5,7),true,(30969/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,5, true⟩,[401, 20, 431, 435, 4, 12, 28],⟨areaIndex (0,5,7),true,(334741/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[6, 417, 17, 422, 13, 29],⟨areaIndex (0,5,8),true,(58043/500000)⟩⟩, .regular ⟨.polynomial 26,[454, 0, 423],⟨areaIndex (0,4,5),true,(151043/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 452, 420],⟨areaIndex (0,5,9),true,(520741/1000000)⟩⟩, .regular ⟨.polynomial 28,[5, 453, 419],⟨areaIndex (0,8,9),true,(337677/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[5, 436, 422],⟨areaIndex (2,5,9),true,(68169/200000)⟩⟩, .regular ⟨.polynomial 33,[431, 8, 424],⟨areaIndex (3,5,7),true,(32287/100000)⟩⟩,
   .regular ⟨.polynomial 36,[4, 423, 3, 428, 12],⟨areaIndex (0,5,8),true,(116091/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 460, 4, 436, 21, 429, 421],⟨areaIndex (4,8,9),true,(121351/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(121351/1000000)⟩, ⟨areaIndex (0,5,8),true,(116091/1000000)⟩, ⟨areaIndex (3,5,7),true,(32287/100000)⟩,
   ⟨areaIndex (2,5,9),true,(68169/200000)⟩, ⟨areaIndex (0,8,9),true,(337677/1000000)⟩, ⟨areaIndex (0,5,9),true,(520741/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(151043/500000)⟩, ⟨areaIndex (0,5,8),true,(58043/500000)⟩, ⟨areaIndex (0,5,7),true,(334741/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(30969/200000)⟩, ⟨areaIndex (0,7,8),true,(151677/1000000)⟩, ⟨areaIndex (3,7,8),true,(13687/100000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 13,[20, 426, 444, 17, 447, 16, 15],⟨areaIndex (3,4,7),true,(128589/1000000)⟩⟩, .regular ⟨.polynomial 42,[462, 2, 431],⟨areaIndex (0,4,5),true,(302091/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[449, 446, 1],⟨areaIndex (2,3,4),true,(314589/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (4,5,9),false,(131831/200000)⟩⟩,
   .regular ⟨.polynomial 24,[1],⟨areaIndex (2,4,5),false,(685411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[1, 430, 5, 435, 3, 10],⟨areaIndex (0,5,8),true,(116093/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(116093/1000000)⟩, ⟨areaIndex (2,4,5),false,(685411/1000000)⟩, ⟨areaIndex (4,5,9),false,(131831/200000)⟩,
   ⟨areaIndex (2,3,4),true,(314589/1000000)⟩, ⟨areaIndex (0,4,5),true,(302091/1000000)⟩, ⟨areaIndex (3,4,7),true,(128589/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(302091/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(116093/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(520741/1000000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(337677/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(685411/1000000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(32287/100000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩]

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
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hsub : exported.all (state34.contains) = true := by decide +kernel
  intro e he
  exact hb35 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmmpmpmStage0
