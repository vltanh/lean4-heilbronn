module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage SE_HA/rmpppmmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(26877/50000)), ((21139/200000),(478759/1000000)), ((508513/1000000),(881577/1000000)), ((750647/1000000),(907/1000)), ((168109/500000),(135963/200000)), ((750647/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((134853/250000),(881851/1000000)), ((12481/31250),(770349/1000000)), ((124903/1000000),(224737/500000)), ((482307/1000000),(419293/500000)), ((71/100),(1)), ((119863/1000000),(230873/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (0,2,7) true, Bracket.fact (1,7,9) false,
   Bracket.fact (0,2,8) true, Bracket.fact (1,8,9) false, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) true, Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false,
   Bracket.fact (4,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true,
   Bracket.fact (4,8,9) true, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(613097483587/1000000000000)⟩, ⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(274728686067/500000000000)⟩,
   ⟨areaIndex (2,5,9),false,(608888921849/1000000000000)⟩, ⟨areaIndex (2,5,7),false,(765070481037/1000000000000)⟩, ⟨areaIndex (2,3,9),false,(386867602719/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(952708291/1000000000)⟩, ⟨areaIndex (2,3,4),false,(129551713/200000000)⟩, ⟨areaIndex (1,5,9),false,(183741424347/200000000000)⟩,
   ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(721263601619/1000000000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(119666066931/200000000000)⟩,
   ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(43162371921/50000000000)⟩, ⟨areaIndex (0,1,9),false,(101025366287/200000000000)⟩, ⟨areaIndex (0,1,8),false,(397970406819/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(421373509983/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(1833858257/3125000000)⟩, ⟨areaIndex (0,1,3),false,(35721115007/50000000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(750647/1000000)⟩, ⟨areaIndex (1,5,9),true,(14435365809/62500000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(5775706191/31250000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(750647/1000000)⟩, ⟨areaIndex (1,3,4),true,(42360401/125000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(15130597/100000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(215726782703/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(2112955501/10000000000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(4158975457/10000000000)⟩, ⟨areaIndex (0,2,3),true,(6884763503/15625000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(94200358211/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,7,9) false false
      [((-1),[8, 13]), ((1),[5, 8]), ((1),[9, 12]), ((-1),[5, 12])] (613097483587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (274728686067/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (608888921849/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (765070481037/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (386867602719/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (952708291/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (129551713/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (183741424347/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (135963/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (721263601619/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (119666066931/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (428696600697/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (43162371921/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (101025366287/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (397970406819/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (421373509983/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (1833858257/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (35721115007/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (750647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (14435365809/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (5775706191/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (750647/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (42360401/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (15130597/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (215726782703/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (2112955501/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (4158975457/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (6884763503/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (94200358211/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,3,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 2 3 5 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 4 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 4 5 7 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 8 1 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 5 0 4 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 2 4 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 3 5 0 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 5 2 4 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 9 0 1 3 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 9 1 3 7 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 0 2 3 7

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 9 0 2 3 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,1,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (0,3,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,3,7,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,4,5,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,5,7,8)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (2,3,4,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (4,5,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (5,7,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def terms37 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,4,9)]), ((-1),[(4,5,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,3,5) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (3,5,9) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (5,7,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,5,7,8,9⟩

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,0,5,7,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨5,0,7,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 4 7 1 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 4 7 2 3 5 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 5 9 0 1 3 7

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 5 9 0 3 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 5 9 0 3 7 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,4,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,3,5,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,4,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (3,4,7,9)

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (3,5,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def terms65 : SignedPoly := [((-1),[(0,1,7),(0,7,9)]), ((-1023/1000),[(0,1,7)]), ((1023/1000),[(0,1,9)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 9) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .fan (0,2,3) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (0,5,7) 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .fan (3,4,9) 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 0 8 2 3 5 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 8 9 0 2 3 5

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (0,2,3,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (0,3,9) 7

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (4,5,9) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨3,0,4,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .plucker ⟨5,4,7,8,9⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,3,4,7)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .six 0 7 3 4 5 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 0 4 7 8

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,5,7) 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 1 7 2 3 5 9

def clause81 : Clause := [(relation81.index facts false).getD []]

def terms82 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   clause37_holds S hbox hs,
   clause38_holds S hbox hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   clause82_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[71, 63, 53],⟨areaIndex (0,1,3),true,(1401/5000)⟩⟩, .regular ⟨.polynomial 0,[27, 64, 54],⟨areaIndex (0,1,7),false,(528423/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 55, 39],⟨areaIndex (1,5,7),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 2,[76, 65, 75, 70, 28],⟨areaIndex (0,2,5),true,(881/8000)⟩⟩,
   .regular ⟨.polynomial 3,[77, 58, 76, 61, 30],⟨areaIndex (1,2,5),true,(109821/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 51, 61, 53, 8],⟨areaIndex (1,2,3),true,(5257/40000)⟩⟩,
   .regular ⟨.polynomial 4,[1, 52, 62, 54, 20],⟨areaIndex (2,5,9),true,(115307/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 60, 70, 61, 33],⟨areaIndex (3,5,7),true,(67017/500000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 38, 68, 48, 10],⟨areaIndex (0,4,7),true,(10879/100000)⟩⟩, .regular ⟨.polynomial 7,[70, 40, 69, 41, 26],⟨areaIndex (4,8,9),true,(110427/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 51, 72, 64, 19],⟨areaIndex (0,3,5),true,(40099/125000)⟩⟩, .regular ⟨.polynomial 9,[65, 40, 61, 3, 8],⟨areaIndex (3,5,8),true,(10231/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(10231/100000)⟩, ⟨areaIndex (0,3,5),true,(40099/125000)⟩, ⟨areaIndex (4,8,9),true,(110427/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(10879/100000)⟩, ⟨areaIndex (3,5,7),true,(67017/500000)⟩, ⟨areaIndex (2,5,9),true,(115307/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(5257/40000)⟩, ⟨areaIndex (1,2,5),true,(109821/1000000)⟩, ⟨areaIndex (0,2,5),true,(881/8000)⟩,
   ⟨areaIndex (1,5,7),false,(804171/1000000)⟩, ⟨areaIndex (0,1,7),false,(528423/1000000)⟩, ⟨areaIndex (0,1,3),true,(1401/5000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 10,[66, 39, 61, 0, 13],⟨areaIndex (1,5,8),true,(14347/125000)⟩⟩, .regular ⟨.polynomial 11,[61, 42, 56, 5, 17],⟨areaIndex (3,5,8),true,(107539/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[62, 41, 7, 0, 15],⟨areaIndex (2,5,8),true,(50491/500000)⟩⟩, .regular ⟨.polynomial 13,[7, 42, 51, 44, 15],⟨areaIndex (3,5,8),true,(125603/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 52, 65, 62, 26],⟨areaIndex (2,5,9),true,(611/5000)⟩⟩, .regular ⟨.polynomial 15,[1, 83, 44, 85, 50, 13, 18],⟨areaIndex (0,2,8),true,(102423/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[62, 79, 47, 85, 3, 9, 35],⟨areaIndex (2,7,8),true,(12637/100000)⟩⟩, .regular ⟨.polynomial 17,[48, 79, 46, 10, 47, 80, 36],⟨areaIndex (7,8,9),true,(127337/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[75, 79, 61, 90, 74, 81, 29],⟨areaIndex (0,3,8),true,(40443/250000)⟩⟩, .regular ⟨.polynomial 19,[82, 70, 11, 93, 81, 8, 30],⟨areaIndex (0,8,9),true,(119547/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[89, 6, 83, 70, 4, 63, 41],⟨areaIndex (2,4,8),true,(37373/250000)⟩⟩, .regular ⟨.polynomial 21,[84, 59, 1, 64, 83, 7, 42],⟨areaIndex (4,8,9),true,(29507/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(29507/200000)⟩, ⟨areaIndex (2,4,8),true,(37373/250000)⟩, ⟨areaIndex (0,8,9),true,(119547/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(40443/250000)⟩, ⟨areaIndex (7,8,9),true,(127337/1000000)⟩, ⟨areaIndex (2,7,8),true,(12637/100000)⟩,
   ⟨areaIndex (0,2,8),true,(102423/1000000)⟩, ⟨areaIndex (2,5,9),true,(611/5000)⟩, ⟨areaIndex (3,5,8),true,(125603/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(50491/500000)⟩, ⟨areaIndex (3,5,8),true,(107539/1000000)⟩, ⟨areaIndex (1,5,8),true,(14347/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 22,[54, 72, 66, 65, 69, 16, 25],⟨areaIndex (2,4,7),true,(22337/200000)⟩⟩, .regular ⟨.polynomial 23,[24, 57, 79, 86, 97, 64, 44],⟨areaIndex (1,4,8),true,(118751/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[25, 56, 79, 86, 89, 77, 28],⟨areaIndex (0,1,7),true,(30347/200000)⟩⟩, .regular ⟨.polynomial 25,[80, 3, 62, 78, 79, 57, 29],⟨areaIndex (1,7,8),true,(103477/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[96, 56, 75, 86, 91, 11, 29],⟨areaIndex (0,2,7),true,(182249/1000000)⟩⟩, .regular ⟨.polynomial 27,[97, 57, 18, 71, 25, 63, 35],⟨areaIndex (0,7,9),true,(171101/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 93, 83],⟨areaIndex (0,1,3),true,(67547/200000)⟩⟩, .regular ⟨.polynomial 29,[10, 90, 15],⟨areaIndex (0,3,5),true,(3043/8000)⟩⟩,
   .regular ⟨.polynomial 30,[95, 2, 66],⟨areaIndex (0,3,9),true,(357101/1000000)⟩⟩, .regular ⟨.polynomial 31,[7, 20, 65],⟨areaIndex (1,4,5),true,(326527/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 6, 63],⟨areaIndex (1,5,7),true,(311253/1000000)⟩⟩, .regular ⟨.polynomial 33,[82, 10, 75],⟨areaIndex (2,3,4),true,(59537/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(59537/200000)⟩, ⟨areaIndex (1,5,7),true,(311253/1000000)⟩, ⟨areaIndex (1,4,5),true,(326527/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(357101/1000000)⟩, ⟨areaIndex (0,3,5),true,(3043/8000)⟩, ⟨areaIndex (0,1,3),true,(67547/200000)⟩,
   ⟨areaIndex (0,7,9),true,(171101/1000000)⟩, ⟨areaIndex (0,2,7),true,(182249/1000000)⟩, ⟨areaIndex (1,7,8),true,(103477/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(30347/200000)⟩, ⟨areaIndex (1,4,8),true,(118751/1000000)⟩, ⟨areaIndex (2,4,7),true,(22337/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[21, 17, 65],⟨areaIndex (2,5,7),true,(10011/31250)⟩⟩, .regular ⟨.polynomial 35,[69, 13, 64],⟨areaIndex (4,5,9),true,(66707/200000)⟩⟩,
   .regular ⟨.polynomial 36,[67, 65, 18],⟨areaIndex (5,7,9),true,(313337/1000000)⟩⟩, .regular ⟨.polynomial 37,[1],⟨areaIndex (3,4,9),false,(273301/500000)⟩⟩,
   .regular ⟨.polynomial 37,[78],⟨areaIndex (4,5,9),false,(601137/1000000)⟩⟩, .regular ⟨.polynomial 38,[82],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[36],⟨areaIndex (1,2,5),true,(5257/40000)⟩⟩, .regular ⟨.polynomial 40,[105],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩,
   .regular ⟨.polynomial 41,[85],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,4,5),false,(140463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[72, 99, 109, 19, 115, 64],⟨areaIndex (0,7,9),false,(5701/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,5, false⟩,[73, 100, 110, 20, 119, 58],⟨areaIndex (1,5,7),false,(360137/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,7),false,(360137/500000)⟩, ⟨areaIndex (0,7,9),false,(5701/10000)⟩, ⟨areaIndex (2,4,5),false,(140463/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(5257/40000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(601137/1000000)⟩, ⟨areaIndex (3,4,9),false,(273301/500000)⟩,
   ⟨areaIndex (5,7,9),true,(313337/1000000)⟩, ⟨areaIndex (4,5,9),true,(66707/200000)⟩, ⟨areaIndex (2,5,7),true,(10011/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,9, true⟩,[74, 101, 111, 21, 70, 58],⟨areaIndex (1,7,9),false,(23457/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[75, 102, 112, 22, 5, 6, 4],⟨areaIndex (2,5,7),false,(154359/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[76, 103, 113, 23, 18, 104],⟨areaIndex (3,5,7),true,(14723/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[77, 104, 114, 24, 113, 17, 92],⟨areaIndex (4,5,7),true,(147611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[78, 105, 115, 25, 110, 101, 10],⟨areaIndex (5,7,9),false,(133111/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[70, 85, 112, 114, 22, 108, 107],⟨areaIndex (1,3,8),true,(402093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[71, 86, 113, 115, 123, 105, 103],⟨areaIndex (1,8,9),true,(32179/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,3, false⟩,[72, 87, 114, 116, 123, 19, 103],⟨areaIndex (2,3,8),true,(390307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[73, 88, 115, 117, 27, 31, 19],⟨areaIndex (2,7,8),true,(77543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[74, 89, 116, 118, 120, 97, 6],⟨areaIndex (3,7,8),true,(101429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[75, 90, 117, 119, 25, 96, 94],⟨areaIndex (3,8,9),true,(355643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[70, 8, 24, 112, 115, 105, 42],⟨areaIndex (2,7,9),true,(47871/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(47871/500000)⟩, ⟨areaIndex (3,8,9),true,(355643/1000000)⟩, ⟨areaIndex (3,7,8),true,(101429/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(77543/500000)⟩, ⟨areaIndex (2,3,8),true,(390307/1000000)⟩, ⟨areaIndex (1,8,9),true,(32179/250000)⟩,
   ⟨areaIndex (1,3,8),true,(402093/1000000)⟩, ⟨areaIndex (5,7,9),false,(133111/250000)⟩, ⟨areaIndex (4,5,7),true,(147611/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(14723/100000)⟩, ⟨areaIndex (2,5,7),false,(154359/250000)⟩, ⟨areaIndex (1,7,9),false,(23457/40000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[71, 44, 47, 6, 116, 106, 43],⟨areaIndex (2,8,9),true,(104857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,5, true⟩,[68, 101, 36, 108, 17, 29, 123],⟨areaIndex (0,5,7),true,(148239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[16, 94, 47, 39, 2, 92, 23],⟨areaIndex (7,8,9),true,(140263/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,1,9, true⟩,[13, 92, 6, 48, 119, 71, 14],⟨areaIndex (1,8,9),false,(88997/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,5, false⟩,[14, 93, 7, 49, 112, 13],⟨areaIndex (3,5,8),true,(17143/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 7,1,8, true⟩,[25, 95, 99, 105, 11, 39, 10],⟨areaIndex (1,7,8),true,(84327/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 7,2,8, true⟩,[26, 96, 100, 106, 10, 43, 5],⟨areaIndex (2,7,8),true,(80509/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[25, 28, 101, 16, 36, 139, 136],⟨areaIndex (0,1,7),true,(95211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[26, 29, 102, 17, 136, 24, 134],⟨areaIndex (0,2,7),true,(50671/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[27, 96, 10, 4, 137, 25, 135],⟨areaIndex (0,2,8),true,(21811/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[28, 97, 11, 5, 28],⟨areaIndex (3,8,9),false,(556993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,9, true⟩,[0, 8, 105, 13, 81, 7],⟨areaIndex (1,7,9),false,(580301/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(580301/1000000)⟩, ⟨areaIndex (3,8,9),false,(556993/1000000)⟩, ⟨areaIndex (0,2,8),true,(21811/100000)⟩,
   ⟨areaIndex (0,2,7),true,(50671/200000)⟩, ⟨areaIndex (0,1,7),true,(95211/500000)⟩, ⟨areaIndex (2,7,8),true,(80509/500000)⟩,
   ⟨areaIndex (1,7,8),true,(84327/500000)⟩, ⟨areaIndex (3,5,8),true,(17143/125000)⟩, ⟨areaIndex (1,8,9),false,(88997/125000)⟩,
   ⟨areaIndex (7,8,9),true,(140263/1000000)⟩, ⟨areaIndex (0,5,7),true,(148239/500000)⟩, ⟨areaIndex (2,8,9),true,(104857/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[1, 9, 106, 14, 7, 108],⟨areaIndex (3,5,7),true,(37319/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[20, 10, 100, 102, 81, 1],⟨areaIndex (1,8,9),false,(174783/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[21, 11, 101, 103, 115, 114, 112],⟨areaIndex (3,4,8),true,(125487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[22, 12, 102, 104, 2, 111],⟨areaIndex (3,5,8),true,(147291/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[23, 13, 103, 105, 35, 106],⟨areaIndex (4,8,9),false,(374897/1000000)⟩⟩, .regular ⟨.polynomial 43,[19, 106],⟨areaIndex (3,5,9),true,(701279/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[10, 141, 131],⟨areaIndex (0,1,3),true,(188211/500000)⟩⟩, .regular ⟨.polynomial 44,[58, 138, 3],⟨areaIndex (0,3,5),true,(402063/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[38, 4, 107],⟨areaIndex (3,8,9),false,(273423/500000)⟩⟩, .regular ⟨.polynomial 46,[110, 108, 18],⟨areaIndex (5,7,9),true,(326263/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[39, 128, 138, 130, 85],⟨areaIndex (1,2,3),true,(5389/40000)⟩⟩, .regular ⟨.polynomial 5,[3, 136, 146, 137, 109],⟨areaIndex (3,5,7),true,(75027/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(75027/500000)⟩, ⟨areaIndex (1,2,3),true,(5389/40000)⟩, ⟨areaIndex (5,7,9),true,(326263/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(273423/500000)⟩, ⟨areaIndex (0,3,5),true,(402063/1000000)⟩, ⟨areaIndex (0,1,3),true,(188211/500000)⟩,
   ⟨areaIndex (3,5,9),true,(701279/1000000)⟩, ⟨areaIndex (4,8,9),false,(374897/1000000)⟩, ⟨areaIndex (3,5,8),true,(147291/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(125487/1000000)⟩, ⟨areaIndex (1,8,9),false,(174783/250000)⟩, ⟨areaIndex (3,5,7),true,(37319/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 47,[1, 6, 138, 130, 39],⟨areaIndex (1,3,9),true,(36227/200000)⟩⟩, .regular ⟨.polynomial 48,[138, 7, 0, 1, 96],⟨areaIndex (3,7,9),true,(23329/250000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 0, 8, 28, 5],⟨areaIndex (3,5,7),true,(155207/1000000)⟩⟩, .regular ⟨.polynomial 50,[148, 125, 147, 12, 10],⟨areaIndex (0,3,4),true,(53407/250000)⟩⟩,
   .regular ⟨.polynomial 51,[150, 118, 148, 36, 47],⟨areaIndex (0,4,7),true,(149107/1000000)⟩⟩, .regular ⟨.polynomial 52,[45, 11, 9, 72, 44],⟨areaIndex (0,5,9),true,(4217/15625)⟩⟩,
   .regular ⟨.polynomial 53,[28, 117, 0, 119, 37],⟨areaIndex (0,5,8),true,(3957/40000)⟩⟩, .regular ⟨.polynomial 10,[145, 118, 140, 15, 49],⟨areaIndex (1,5,8),true,(131907/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[140, 119, 75, 16, 50],⟨areaIndex (2,5,8),true,(22311/200000)⟩⟩, .regular ⟨.polynomial 13,[6, 120, 15, 122, 40],⟨areaIndex (3,5,8),true,(149599/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[150, 16, 143, 140, 104],⟨areaIndex (2,5,9),true,(61581/500000)⟩⟩, .regular ⟨.polynomial 17,[124, 155, 122, 6, 13, 156, 112],⟨areaIndex (7,8,9),true,(140949/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(140949/1000000)⟩, ⟨areaIndex (2,5,9),true,(61581/500000)⟩, ⟨areaIndex (3,5,8),true,(149599/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(22311/200000)⟩, ⟨areaIndex (1,5,8),true,(131907/1000000)⟩, ⟨areaIndex (0,5,8),true,(3957/40000)⟩,
   ⟨areaIndex (0,5,9),true,(4217/15625)⟩, ⟨areaIndex (0,4,7),true,(149107/1000000)⟩, ⟨areaIndex (0,3,4),true,(53407/250000)⟩,
   ⟨areaIndex (3,5,7),true,(155207/1000000)⟩, ⟨areaIndex (3,7,9),true,(23329/250000)⟩, ⟨areaIndex (1,3,9),true,(36227/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[163, 2, 157, 144, 26, 137, 115],⟨areaIndex (2,4,8),true,(34611/200000)⟩⟩, .regular ⟨.polynomial 54,[151, 127, 146, 137, 12, 45, 55],⟨areaIndex (1,4,7),true,(29989/200000)⟩⟩,
   .regular ⟨.polynomial 55,[146, 128, 3, 138, 144, 46, 56],⟨areaIndex (2,4,7),true,(3017/25000)⟩⟩, .regular ⟨.polynomial 23,[20, 131, 153, 160, 171, 24, 118],⟨areaIndex (1,4,8),true,(132351/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[21, 18, 153, 10, 163, 149, 58],⟨areaIndex (0,1,7),true,(269/1250)⟩⟩, .regular ⟨.polynomial 57,[13, 128, 26, 11, 162, 23, 60],⟨areaIndex (0,3,8),true,(197881/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[165, 129, 44, 12, 0, 20, 60],⟨areaIndex (0,7,8),true,(25557/200000)⟩⟩, .regular ⟨.polynomial 27,[171, 21, 23, 43, 59, 17, 58],⟨areaIndex (0,7,9),true,(114823/500000)⟩⟩,
   .regular ⟨.polynomial 28,[3, 167, 157],⟨areaIndex (0,1,3),true,(1003/2500)⟩⟩, .regular ⟨.polynomial 29,[3, 14, 11],⟨areaIndex (0,3,5),true,(89281/200000)⟩⟩,
   .regular ⟨.polynomial 30,[169, 2, 20],⟨areaIndex (0,3,9),true,(207981/500000)⟩⟩, .regular ⟨.polynomial 59,[168, 16, 139],⟨areaIndex (0,4,5),true,(11397/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(11397/40000)⟩, ⟨areaIndex (0,3,9),true,(207981/500000)⟩, ⟨areaIndex (0,3,5),true,(89281/200000)⟩,
   ⟨areaIndex (0,1,3),true,(1003/2500)⟩, ⟨areaIndex (0,7,9),true,(114823/500000)⟩, ⟨areaIndex (0,7,8),true,(25557/200000)⟩,
   ⟨areaIndex (0,3,8),true,(197881/1000000)⟩, ⟨areaIndex (0,1,7),true,(269/1250)⟩, ⟨areaIndex (1,4,8),true,(132351/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(3017/25000)⟩, ⟨areaIndex (1,4,7),true,(29989/200000)⟩, ⟨areaIndex (2,4,8),true,(34611/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 60,[17, 5, 137],⟨areaIndex (0,5,7),true,(31971/100000)⟩⟩, .regular ⟨.polynomial 31,[9, 17, 141],⟨areaIndex (1,4,5),true,(178629/500000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 44, 139],⟨areaIndex (1,5,7),true,(393561/1000000)⟩⟩, .regular ⟨.polynomial 33,[158, 12, 151],⟨areaIndex (2,3,4),true,(7667/25000)⟩⟩,
   .regular ⟨.polynomial 61,[67, 117, 34],⟨areaIndex (2,5,9),false,(592589/1000000)⟩⟩, .regular ⟨.polynomial 62,[16, 20, 145],⟨areaIndex (2,4,5),true,(37761/100000)⟩⟩,
   .regular ⟨.polynomial 34,[21, 47, 143],⟨areaIndex (2,5,7),true,(365573/1000000)⟩⟩, .regular ⟨.polynomial 63,[155, 29, 145],⟨areaIndex (3,4,9),true,(69829/250000)⟩⟩,
   .regular ⟨.polynomial 64,[22, 74, 143],⟨areaIndex (3,8,9),false,(272269/500000)⟩⟩, .regular ⟨.polynomial 36,[146, 144, 21],⟨areaIndex (5,7,9),true,(326949/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(600821/1000000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 72] ⟨areaIndex (0,1,9),true,(11909/125000)⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(11909/125000)⟩, ⟨areaIndex (4,5,9),false,(600821/1000000)⟩, ⟨areaIndex (5,7,9),true,(326949/1000000)⟩,
   ⟨areaIndex (3,8,9),false,(272269/500000)⟩, ⟨areaIndex (3,4,9),true,(69829/250000)⟩, ⟨areaIndex (2,5,7),true,(365573/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(37761/100000)⟩, ⟨areaIndex (2,5,9),false,(592589/1000000)⟩, ⟨areaIndex (2,3,4),true,(7667/25000)⟩,
   ⟨areaIndex (1,5,7),true,(393561/1000000)⟩, ⟨areaIndex (1,4,5),true,(178629/500000)⟩, ⟨areaIndex (0,5,7),true,(31971/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(5389/40000)⟩⟩, .regular ⟨.polynomial 40,[13],⟨areaIndex (0,2,5),true,(11397/40000)⟩⟩,
   .regular ⟨.polynomial 42,[10],⟨areaIndex (2,4,5),false,(17333/25000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,3,4),false,(62239/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[150, 177, 187, 23, 4, 142],⟨areaIndex (0,7,9),false,(142451/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,5, false⟩,[151, 178, 188, 24, 19, 179],⟨areaIndex (3,5,7),true,(77913/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[152, 179, 189, 25, 18, 16, 167],⟨areaIndex (4,5,7),true,(152383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[153, 180, 190, 26, 37, 176, 85],⟨areaIndex (5,7,9),false,(32313/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[145, 160, 37, 189, 27, 30, 17],⟨areaIndex (1,7,8),true,(197953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[146, 161, 38, 190, 60, 30, 14],⟨areaIndex (2,7,8),true,(89683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[147, 162, 39, 191, 193, 170, 4],⟨areaIndex (3,7,8),true,(20553/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[148, 163, 40, 192, 24, 15, 53],⟨areaIndex (3,8,9),true,(183071/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(183071/500000)⟩, ⟨areaIndex (3,7,8),true,(20553/200000)⟩, ⟨areaIndex (2,7,8),true,(89683/500000)⟩,
   ⟨areaIndex (1,7,8),true,(197953/1000000)⟩, ⟨areaIndex (5,7,9),false,(32313/62500)⟩, ⟨areaIndex (4,5,7),true,(152383/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(77913/500000)⟩, ⟨areaIndex (0,7,9),false,(142451/250000)⟩, ⟨areaIndex (2,3,4),false,(62239/100000)⟩,
   ⟨areaIndex (2,4,5),false,(17333/25000)⟩, ⟨areaIndex (0,2,5),true,(11397/40000)⟩, ⟨areaIndex (1,2,5),true,(5389/40000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[143, 6, 21, 185, 188, 178, 37],⟨areaIndex (2,7,9),true,(11979/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[144, 7, 22, 186, 48, 55],⟨areaIndex (3,7,9),true,(23593/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,8, true⟩,[10, 174, 35, 181, 64, 32, 195],⟨areaIndex (0,7,8),true,(13203/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 167, 42, 38, 2, 165, 17],⟨areaIndex (7,8,9),true,(75887/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[94, 18, 2, 10, 31, 208, 16],⟨areaIndex (0,1,7),true,(44293/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[95, 19, 3, 11, 205, 15, 203],⟨areaIndex (0,2,7),true,(260401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[96, 165, 6, 44, 206, 16, 204],⟨areaIndex (0,2,8),true,(111673/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,1,9, true⟩,[22, 3, 5, 8, 149, 65],⟨areaIndex (1,7,9),false,(28513/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[23, 4, 6, 9, 46, 62],⟨areaIndex (3,5,7),true,(158271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[13, 5, 168, 170, 32, 51],⟨areaIndex (0,5,8),true,(106057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[14, 6, 169, 171, 150, 2],⟨areaIndex (1,8,9),false,(69077/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[15, 7, 170, 172, 184, 183, 27],⟨areaIndex (3,4,8),true,(63257/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(63257/500000)⟩, ⟨areaIndex (1,8,9),false,(69077/100000)⟩, ⟨areaIndex (0,5,8),true,(106057/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(158271/1000000)⟩, ⟨areaIndex (1,7,9),false,(28513/50000)⟩, ⟨areaIndex (0,2,8),true,(111673/500000)⟩,
   ⟨areaIndex (0,2,7),true,(260401/1000000)⟩, ⟨areaIndex (0,1,7),true,(44293/200000)⟩, ⟨areaIndex (7,8,9),true,(75887/500000)⟩,
   ⟨areaIndex (0,7,8),true,(13203/100000)⟩, ⟨areaIndex (3,7,9),true,(23593/250000)⟩, ⟨areaIndex (2,7,9),true,(11979/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[16, 8, 171, 173, 3, 66],⟨areaIndex (3,5,8),true,(19327/125000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[17, 9, 172, 174, 26, 175],⟨areaIndex (4,8,9),false,(18397/50000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 175],⟨areaIndex (3,5,9),true,(140523/200000)⟩⟩, .regular ⟨.polynomial 0,[10, 210, 200],⟨areaIndex (0,1,3),true,(81493/200000)⟩⟩,
   .regular ⟨.polynomial 66,[10, 211, 195],⟨areaIndex (0,2,3),true,(446401/1000000)⟩⟩, .regular ⟨.polynomial 44,[47, 7, 4],⟨areaIndex (0,3,5),true,(229277/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 15, 179],⟨areaIndex (0,5,7),true,(331087/1000000)⟩⟩, .regular ⟨.polynomial 68,[191, 17, 181],⟨areaIndex (3,4,9),true,(70093/250000)⟩⟩,
   .regular ⟨.polynomial 45,[110, 7, 179],⟨areaIndex (3,8,9),false,(539521/1000000)⟩⟩, .regular ⟨.polynomial 46,[182, 180, 17],⟨areaIndex (5,7,9),true,(168887/500000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 200, 210, 202, 41],⟨areaIndex (1,2,3),true,(34737/250000)⟩⟩, .regular ⟨.polynomial 47,[0, 8, 209, 201, 110],⟨areaIndex (1,3,9),true,(36921/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(36921/200000)⟩, ⟨areaIndex (1,2,3),true,(34737/250000)⟩, ⟨areaIndex (5,7,9),true,(168887/500000)⟩,
   ⟨areaIndex (3,8,9),false,(539521/1000000)⟩, ⟨areaIndex (3,4,9),true,(70093/250000)⟩, ⟨areaIndex (0,5,7),true,(331087/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(229277/500000)⟩, ⟨areaIndex (0,2,3),true,(446401/1000000)⟩, ⟨areaIndex (0,1,3),true,(81493/200000)⟩,
   ⟨areaIndex (3,5,9),true,(140523/200000)⟩, ⟨areaIndex (4,8,9),false,(18397/50000)⟩, ⟨areaIndex (3,5,8),true,(19327/125000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 48,[209, 9, 0, 15, 167],⟨areaIndex (3,7,9),true,(95499/1000000)⟩⟩, .regular ⟨.polynomial 49,[12, 0, 10, 26, 4],⟨areaIndex (3,5,7),true,(80599/500000)⟩⟩,
   .regular ⟨.polynomial 50,[219, 6, 218, 14, 12],⟨areaIndex (0,3,4),true,(219219/1000000)⟩⟩, .regular ⟨.polynomial 52,[37, 12, 9, 64, 114],⟨areaIndex (0,5,9),true,(141493/500000)⟩⟩,
   .regular ⟨.polynomial 53,[9, 187, 0, 189, 32],⟨areaIndex (0,5,8),true,(5523/50000)⟩⟩, .regular ⟨.polynomial 10,[215, 188, 210, 16, 119],⟨areaIndex (1,5,8),true,(16757/125000)⟩⟩,
   .regular ⟨.polynomial 12,[210, 189, 67, 17, 120],⟨areaIndex (2,5,8),true,(112881/1000000)⟩⟩, .regular ⟨.polynomial 13,[5, 190, 16, 192, 35],⟨areaIndex (3,5,8),true,(155383/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[220, 17, 213, 210, 174],⟨areaIndex (2,5,9),true,(61669/500000)⟩⟩, .regular ⟨.polynomial 20,[232, 1, 226, 213, 26, 206, 184],⟨areaIndex (2,4,8),true,(176341/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[220, 196, 215, 206, 10, 39, 124],⟨areaIndex (1,4,7),true,(30343/200000)⟩⟩, .regular ⟨.polynomial 55,[215, 197, 2, 207, 213, 40, 125],⟨areaIndex (2,4,7),true,(24253/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(24253/200000)⟩, ⟨areaIndex (1,4,7),true,(30343/200000)⟩, ⟨areaIndex (2,4,8),true,(176341/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(61669/500000)⟩, ⟨areaIndex (3,5,8),true,(155383/1000000)⟩, ⟨areaIndex (2,5,8),true,(112881/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(16757/125000)⟩, ⟨areaIndex (0,5,8),true,(5523/50000)⟩, ⟨areaIndex (0,5,9),true,(141493/500000)⟩,
   ⟨areaIndex (0,3,4),true,(219219/1000000)⟩, ⟨areaIndex (3,5,7),true,(80599/500000)⟩, ⟨areaIndex (3,7,9),true,(95499/1000000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[20, 200, 222, 229, 240, 24, 187],⟨areaIndex (1,4,8),true,(6787/50000)⟩⟩, .regular ⟨.polynomial 56,[21, 15, 222, 9, 232, 218, 127],⟨areaIndex (0,1,7),true,(235573/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[11, 197, 26, 10, 231, 23, 51],⟨areaIndex (0,3,8),true,(50569/250000)⟩⟩, .regular ⟨.polynomial 58,[234, 198, 40, 11, 0, 17, 129],⟨areaIndex (0,7,8),true,(134733/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[23, 18, 22, 39, 50, 15, 127],⟨areaIndex (0,7,9),true,(244693/1000000)⟩⟩, .regular ⟨.polynomial 28,[3, 236, 226],⟨areaIndex (0,1,3),true,(421573/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[237, 1, 17],⟨areaIndex (0,3,9),true,(54149/125000)⟩⟩, .regular ⟨.polynomial 59,[236, 14, 207],⟨areaIndex (0,4,5),true,(14823/50000)⟩⟩,
   .regular ⟨.polynomial 60,[15, 4, 205],⟨areaIndex (0,5,7),true,(338193/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 15, 209],⟨areaIndex (1,4,5),true,(90699/250000)⟩⟩,
   .regular ⟨.polynomial 32,[16, 49, 207],⟨areaIndex (1,5,7),true,(425009/1000000)⟩⟩, .regular ⟨.polynomial 33,[226, 11, 219],⟨areaIndex (2,3,4),true,(61453/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(61453/200000)⟩, ⟨areaIndex (1,5,7),true,(425009/1000000)⟩, ⟨areaIndex (1,4,5),true,(90699/250000)⟩,
   ⟨areaIndex (0,5,7),true,(338193/1000000)⟩, ⟨areaIndex (0,4,5),true,(14823/50000)⟩, ⟨areaIndex (0,3,9),true,(54149/125000)⟩,
   ⟨areaIndex (0,1,3),true,(421573/1000000)⟩, ⟨areaIndex (0,7,9),true,(244693/1000000)⟩, ⟨areaIndex (0,7,8),true,(134733/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(50569/250000)⟩, ⟨areaIndex (0,1,7),true,(235573/1000000)⟩, ⟨areaIndex (1,4,8),true,(6787/50000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 61,[135, 185, 33],⟨areaIndex (2,5,9),false,(591253/1000000)⟩⟩, .regular ⟨.polynomial 34,[18, 51, 210],⟨areaIndex (2,5,7),true,(385247/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[222, 25, 212],⟨areaIndex (3,4,9),true,(281499/1000000)⟩⟩, .regular ⟨.polynomial 64,[19, 141, 210],⟨areaIndex (3,8,9),false,(269377/500000)⟩⟩,
   .regular ⟨.polynomial 37,[1],⟨areaIndex (4,5,9),false,(299319/500000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [15, 60] ⟨areaIndex (0,1,9),true,(2609/25000)⟩,
   .regular ⟨.polynomial 39,[31],⟨areaIndex (1,2,5),true,(34737/250000)⟩⟩, .regular ⟨.polynomial 40,[11],⟨areaIndex (0,2,5),true,(14823/50000)⟩⟩,
   .regular ⟨.polynomial 42,[8],⟨areaIndex (2,4,5),false,(138547/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[215, 242, 252, 19, 3, 207],⟨areaIndex (0,7,9),false,(568621/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[216, 243, 253, 20, 14, 12, 231],⟨areaIndex (4,5,7),true,(77303/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[217, 244, 254, 21, 31, 240, 149],⟨areaIndex (5,7,9),false,(257651/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(257651/500000)⟩, ⟨areaIndex (4,5,7),true,(77303/500000)⟩, ⟨areaIndex (0,7,9),false,(568621/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(138547/200000)⟩, ⟨areaIndex (0,2,5),true,(14823/50000)⟩, ⟨areaIndex (1,2,5),true,(34737/250000)⟩,
   ⟨areaIndex (0,1,9),true,(2609/25000)⟩, ⟨areaIndex (4,5,9),false,(299319/500000)⟩, ⟨areaIndex (3,8,9),false,(269377/500000)⟩,
   ⟨areaIndex (3,4,9),true,(281499/1000000)⟩, ⟨areaIndex (2,5,7),true,(385247/1000000)⟩, ⟨areaIndex (2,5,9),false,(591253/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[209, 224, 31, 253, 18, 247, 246],⟨areaIndex (1,3,8),true,(415737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[210, 225, 32, 254, 23, 26, 14],⟨areaIndex (1,7,8),true,(51807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[211, 226, 33, 255, 56, 26, 12],⟨areaIndex (2,7,8),true,(91961/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[212, 227, 34, 256, 258, 235, 37],⟨areaIndex (3,7,8),true,(259/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[213, 228, 35, 257, 21, 13, 49],⟨areaIndex (3,8,9),true,(92633/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[208, 39, 18, 250, 42, 245],⟨areaIndex (2,3,7),true,(93123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[209, 40, 19, 251, 254, 244, 33],⟨areaIndex (2,7,9),true,(95849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[210, 41, 20, 252, 43, 52],⟨areaIndex (3,7,9),true,(19209/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[211, 36, 38, 7, 256, 246, 35],⟨areaIndex (2,8,9),true,(105737/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[12, 233, 38, 35, 2, 231, 47],⟨areaIndex (7,8,9),true,(155691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,1, false⟩,[160, 48, 2, 44, 28, 274, 16],⟨areaIndex (0,1,7),true,(118161/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[161, 49, 3, 45, 54, 15, 269],⟨areaIndex (0,2,7),true,(67369/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(67369/250000)⟩, ⟨areaIndex (0,1,7),true,(118161/500000)⟩, ⟨areaIndex (7,8,9),true,(155691/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(105737/1000000)⟩, ⟨areaIndex (3,7,9),true,(19209/200000)⟩, ⟨areaIndex (2,7,9),true,(95849/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93123/1000000)⟩, ⟨areaIndex (3,8,9),true,(92633/250000)⟩, ⟨areaIndex (3,7,8),true,(259/2500)⟩,
   ⟨areaIndex (2,7,8),true,(91961/500000)⟩, ⟨areaIndex (1,7,8),true,(51807/250000)⟩, ⟨areaIndex (1,3,8),true,(415737/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[162, 231, 7, 40, 55, 16, 270],⟨areaIndex (0,2,8),true,(230529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[163, 232, 8, 41, 160, 251],⟨areaIndex (2,3,8),false,(150609/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,9, true⟩,[22, 4, 6, 10, 216, 63],⟨areaIndex (1,7,9),false,(141557/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[23, 5, 7, 11, 43, 60],⟨areaIndex (3,5,7),true,(16281/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[16, 6, 235, 237, 31, 48],⟨areaIndex (0,5,8),true,(28027/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[17, 7, 236, 238, 217, 2],⟨areaIndex (1,8,9),false,(86161/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[18, 8, 237, 239, 251, 250, 27],⟨areaIndex (3,4,8),true,(127019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[19, 9, 238, 240, 3, 64],⟨areaIndex (3,5,8),true,(156189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[20, 10, 239, 241, 27, 242],⟨areaIndex (4,8,9),false,(182887/500000)⟩⟩, .regular ⟨.polynomial 43,[17, 242],⟨areaIndex (3,5,9),true,(14069/20000)⟩⟩,
   .regular ⟨.polynomial 0,[11, 277, 267],⟨areaIndex (0,1,3),true,(211161/500000)⟩⟩, .regular ⟨.polynomial 66,[11, 278, 17],⟨areaIndex (0,2,3),true,(455599/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(455599/1000000)⟩, ⟨areaIndex (0,1,3),true,(211161/500000)⟩, ⟨areaIndex (3,5,9),true,(14069/20000)⟩,
   ⟨areaIndex (4,8,9),false,(182887/500000)⟩, ⟨areaIndex (3,5,8),true,(156189/1000000)⟩, ⟨areaIndex (3,4,8),true,(127019/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(86161/125000)⟩, ⟨areaIndex (0,5,8),true,(28027/250000)⟩, ⟨areaIndex (3,5,7),true,(16281/100000)⟩,
   ⟨areaIndex (1,7,9),false,(141557/250000)⟩, ⟨areaIndex (2,3,8),false,(150609/250000)⟩, ⟨areaIndex (0,2,8),true,(230529/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[45, 7, 4],⟨areaIndex (0,3,5),true,(470573/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 45, 246],⟨areaIndex (0,5,7),true,(339841/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[258, 18, 248],⟨areaIndex (3,4,9),true,(56409/200000)⟩⟩, .regular ⟨.polynomial 45,[177, 7, 246],⟨areaIndex (3,8,9),false,(134487/250000)⟩⟩,
   .regular ⟨.polynomial 46,[249, 247, 18],⟨areaIndex (5,7,9),true,(341691/1000000)⟩⟩, .regular ⟨.polynomial 4,[34, 267, 277, 269, 40],⟨areaIndex (1,2,3),true,(139927/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 14, 275, 270, 233],⟨areaIndex (2,3,7),true,(9351/100000)⟩⟩, .regular ⟨.polynomial 47,[1, 9, 277, 269, 178],⟨areaIndex (1,3,9),true,(46373/250000)⟩⟩,
   .regular ⟨.polynomial 48,[277, 10, 0, 16, 235],⟨areaIndex (3,7,9),true,(9657/100000)⟩⟩, .regular ⟨.polynomial 49,[13, 0, 11, 29, 5],⟨areaIndex (3,5,7),true,(163511/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[287, 7, 286, 15, 13],⟨areaIndex (0,3,4),true,(110769/500000)⟩⟩, .regular ⟨.polynomial 52,[39, 13, 10, 62, 182],⟨areaIndex (0,5,9),true,(146959/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(146959/500000)⟩, ⟨areaIndex (0,3,4),true,(110769/500000)⟩, ⟨areaIndex (3,5,7),true,(163511/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(9657/100000)⟩, ⟨areaIndex (1,3,9),true,(46373/250000)⟩, ⟨areaIndex (2,3,7),true,(9351/100000)⟩,
   ⟨areaIndex (1,2,3),true,(139927/1000000)⟩, ⟨areaIndex (5,7,9),true,(341691/1000000)⟩, ⟨areaIndex (3,8,9),false,(134487/250000)⟩,
   ⟨areaIndex (3,4,9),true,(56409/200000)⟩, ⟨areaIndex (0,5,7),true,(339841/1000000)⟩, ⟨areaIndex (0,3,5),true,(470573/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 53,[10, 255, 0, 257, 36],⟨areaIndex (0,5,8),true,(57189/500000)⟩⟩, .regular ⟨.polynomial 10,[283, 256, 278, 17, 187],⟨areaIndex (1,5,8),true,(67259/500000)⟩⟩,
   .regular ⟨.polynomial 12,[278, 257, 65, 18, 188],⟨areaIndex (2,5,8),true,(56581/500000)⟩⟩, .regular ⟨.polynomial 13,[5, 258, 17, 260, 39],⟨areaIndex (3,5,8),true,(78233/500000)⟩⟩,
   .regular ⟨.polynomial 14,[288, 18, 281, 278, 242],⟨areaIndex (2,5,9),true,(15431/125000)⟩⟩, .regular ⟨.polynomial 70,[19, 28, 0, 62, 279, 4, 188],⟨areaIndex (0,8,9),true,(54513/250000)⟩⟩,
   .regular ⟨.polynomial 20,[301, 2, 295, 282, 29, 275, 253],⟨areaIndex (2,4,8),true,(44403/250000)⟩⟩, .regular ⟨.polynomial 21,[296, 21, 1, 276, 295, 3, 254],⟨areaIndex (4,8,9),true,(21759/125000)⟩⟩,
   .regular ⟨.polynomial 54,[290, 266, 285, 276, 12, 45, 194],⟨areaIndex (1,4,7),true,(15241/100000)⟩⟩, .regular ⟨.polynomial 55,[285, 267, 4, 277, 283, 46, 195],⟨areaIndex (2,4,7),true,(6077/50000)⟩⟩,
   .regular ⟨.polynomial 23,[23, 270, 292, 299, 310, 27, 257],⟨areaIndex (1,4,8),true,(137363/1000000)⟩⟩, .regular ⟨.polynomial 56,[24, 18, 292, 11, 302, 288, 197],⟨areaIndex (0,1,7),true,(122671/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122671/500000)⟩, ⟨areaIndex (1,4,8),true,(137363/1000000)⟩, ⟨areaIndex (2,4,7),true,(6077/50000)⟩,
   ⟨areaIndex (1,4,7),true,(15241/100000)⟩, ⟨areaIndex (4,8,9),true,(21759/125000)⟩, ⟨areaIndex (2,4,8),true,(44403/250000)⟩,
   ⟨areaIndex (0,8,9),true,(54513/250000)⟩, ⟨areaIndex (2,5,9),true,(15431/125000)⟩, ⟨areaIndex (3,5,8),true,(78233/500000)⟩,
   ⟨areaIndex (2,5,8),true,(56581/500000)⟩, ⟨areaIndex (1,5,8),true,(67259/500000)⟩, ⟨areaIndex (0,5,8),true,(57189/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[13, 267, 29, 12, 301, 26, 55],⟨areaIndex (0,3,8),true,(103031/500000)⟩⟩, .regular ⟨.polynomial 58,[304, 268, 45, 13, 0, 20, 199],⟨areaIndex (0,7,8),true,(69561/500000)⟩⟩,
   .regular ⟨.polynomial 27,[26, 21, 25, 43, 54, 17, 197],⟨areaIndex (0,7,9),true,(252929/1000000)⟩⟩, .regular ⟨.polynomial 71,[27, 270, 26, 42, 55, 46, 198],⟨areaIndex (0,8,9),true,(44537/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 307, 297],⟨areaIndex (0,1,3),true,(215671/500000)⟩⟩, .regular ⟨.polynomial 72,[41, 308, 22],⟨areaIndex (0,2,3),true,(227993/500000)⟩⟩,
   .regular ⟨.polynomial 30,[309, 3, 21],⟨areaIndex (0,3,9),true,(442499/1000000)⟩⟩, .regular ⟨.polynomial 59,[308, 18, 279],⟨areaIndex (0,4,5),true,(150189/500000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 6, 277],⟨areaIndex (0,5,7),true,(693/2000)⟩⟩, .regular ⟨.polynomial 31,[10, 19, 281],⟨areaIndex (1,4,5),true,(364881/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 56, 279],⟨areaIndex (1,5,7),true,(217373/500000)⟩⟩, .regular ⟨.polynomial 33,[28, 13, 291],⟨areaIndex (2,3,4),true,(6161/20000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(6161/20000)⟩, ⟨areaIndex (1,5,7),true,(217373/500000)⟩, ⟨areaIndex (1,4,5),true,(364881/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(693/2000)⟩, ⟨areaIndex (0,4,5),true,(150189/500000)⟩, ⟨areaIndex (0,3,9),true,(442499/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(227993/500000)⟩, ⟨areaIndex (0,1,3),true,(215671/500000)⟩, ⟨areaIndex (0,8,9),true,(44537/200000)⟩,
   ⟨areaIndex (0,7,9),true,(252929/1000000)⟩, ⟨areaIndex (0,7,8),true,(69561/500000)⟩, ⟨areaIndex (0,3,8),true,(103031/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 61,[207, 257, 38],⟨areaIndex (2,5,9),false,(295209/500000)⟩⟩, .regular ⟨.polynomial 34,[22, 58, 282],⟨areaIndex (2,5,7),true,(97521/250000)⟩⟩,
   .regular ⟨.polynomial 63,[294, 29, 284],⟨areaIndex (3,4,9),true,(28257/100000)⟩⟩, .regular ⟨.polynomial 64,[23, 213, 282],⟨areaIndex (3,8,9),false,(537671/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[288, 20, 283],⟨areaIndex (4,5,9),true,(45009/125000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(597567/1000000)⟩⟩,
   .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 68] ⟨areaIndex (0,1,9),true,(108971/1000000)⟩, .regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(139927/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12],⟨areaIndex (0,2,5),true,(150189/500000)⟩⟩, .regular ⟨.polynomial 42,[9],⟨areaIndex (2,4,5),false,(13839/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[288, 315, 325, 22, 3, 280],⟨areaIndex (0,7,9),false,(568021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[289, 316, 326, 23, 15, 13, 304],⟨areaIndex (4,5,7),true,(155387/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(155387/1000000)⟩, ⟨areaIndex (0,7,9),false,(568021/1000000)⟩, ⟨areaIndex (2,4,5),false,(13839/20000)⟩,
   ⟨areaIndex (0,2,5),true,(150189/500000)⟩, ⟨areaIndex (1,2,5),true,(139927/1000000)⟩, ⟨areaIndex (0,1,9),true,(108971/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(597567/1000000)⟩, ⟨areaIndex (4,5,9),true,(45009/125000)⟩, ⟨areaIndex (3,8,9),false,(537671/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(28257/100000)⟩, ⟨areaIndex (2,5,7),true,(97521/250000)⟩, ⟨areaIndex (2,5,9),false,(295209/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[290, 317, 327, 24, 36, 313, 222],⟨areaIndex (5,7,9),false,(513879/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[282, 297, 36, 326, 20, 320, 319],⟨areaIndex (1,3,8),true,(83451/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[283, 298, 37, 327, 26, 29, 15],⟨areaIndex (1,7,8),true,(105369/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[284, 299, 38, 328, 63, 29, 13],⟨areaIndex (2,7,8),true,(93137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[285, 300, 39, 329, 331, 308, 42],⟨areaIndex (3,7,8),true,(103959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[286, 301, 40, 330, 22, 14, 55],⟨areaIndex (3,8,9),true,(186423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[281, 44, 19, 323, 48, 318],⟨areaIndex (2,3,7),true,(93609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[282, 45, 20, 324, 327, 317, 38],⟨areaIndex (2,7,9),true,(95859/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[283, 46, 21, 325, 48, 58],⟨areaIndex (3,7,9),true,(96701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[284, 41, 43, 7, 329, 319, 40],⟨areaIndex (2,8,9),true,(10583/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[68, 5, 6, 3, 330, 284, 64],⟨areaIndex (1,7,9),false,(564141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 307, 44, 40, 3, 305, 54],⟨areaIndex (7,8,9),true,(157219/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(157219/1000000)⟩, ⟨areaIndex (1,7,9),false,(564141/1000000)⟩, ⟨areaIndex (2,8,9),true,(10583/100000)⟩,
   ⟨areaIndex (3,7,9),true,(96701/1000000)⟩, ⟨areaIndex (2,7,9),true,(95859/1000000)⟩, ⟨areaIndex (2,3,7),true,(93609/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(186423/500000)⟩, ⟨areaIndex (3,7,8),true,(103959/1000000)⟩, ⟨areaIndex (2,7,8),true,(93137/500000)⟩,
   ⟨areaIndex (1,7,8),true,(105369/500000)⟩, ⟨areaIndex (1,3,8),true,(83451/200000)⟩, ⟨areaIndex (5,7,9),false,(513879/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[234, 55, 3, 50, 30, 15, 342],⟨areaIndex (0,2,7),true,(138023/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,2, false⟩,[235, 304, 7, 45, 31, 16, 343],⟨areaIndex (0,2,8),true,(58529/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[236, 305, 8, 46, 233, 324],⟨areaIndex (2,3,8),false,(30053/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[23, 3, 6, 10, 47, 65],⟨areaIndex (3,5,7),true,(164153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[15, 4, 307, 309, 31, 52],⟨areaIndex (0,5,8),true,(1159/10000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[16, 5, 308, 310, 289, 6],⟨areaIndex (1,8,9),false,(27531/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[17, 6, 309, 311, 323, 322, 27],⟨areaIndex (3,4,8),true,(127307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[18, 7, 310, 312, 3, 69],⟨areaIndex (3,5,8),true,(31403/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[19, 8, 311, 313, 20, 27],⟨areaIndex (4,5,8),true,(18657/200000)⟩⟩, .regular ⟨.polynomial 43,[16, 314],⟨areaIndex (3,5,9),true,(703809/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[9, 349, 15],⟨areaIndex (0,2,3),true,(92531/200000)⟩⟩, .regular ⟨.polynomial 44,[46, 6, 3],⟨areaIndex (0,3,5),true,(478977/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(478977/1000000)⟩, ⟨areaIndex (0,2,3),true,(92531/200000)⟩, ⟨areaIndex (3,5,9),true,(703809/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18657/200000)⟩, ⟨areaIndex (3,5,8),true,(31403/200000)⟩, ⟨areaIndex (3,4,8),true,(127307/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(27531/40000)⟩, ⟨areaIndex (0,5,8),true,(1159/10000)⟩, ⟨areaIndex (3,5,7),true,(164153/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(30053/50000)⟩, ⟨areaIndex (0,2,8),true,(58529/250000)⟩, ⟨areaIndex (0,2,7),true,(138023/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 73,[351, 45, 15],⟨areaIndex (0,3,9),true,(44263/100000)⟩⟩, .regular ⟨.polynomial 67,[8, 47, 318],⟨areaIndex (0,5,7),true,(174011/500000)⟩⟩,
   .regular ⟨.polynomial 68,[330, 17, 320],⟨areaIndex (3,4,9),true,(282701/1000000)⟩⟩, .regular ⟨.polynomial 45,[249, 7, 318],⟨areaIndex (3,8,9),false,(268561/500000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 56, 319],⟨areaIndex (4,5,9),true,(360357/1000000)⟩⟩, .regular ⟨.polynomial 46,[322, 320, 17],⟨areaIndex (5,7,9),true,(343219/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[34, 340, 350, 342, 41],⟨areaIndex (1,2,3),true,(140279/1000000)⟩⟩, .regular ⟨.polynomial 75,[7, 4, 6, 336, 253],⟨areaIndex (0,3,4),true,(224321/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 16, 349, 344, 307],⟨areaIndex (2,3,7),true,(93759/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 11, 351, 343, 252],⟨areaIndex (1,3,9),true,(185821/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[351, 12, 0, 18, 309],⟨areaIndex (3,7,9),true,(96909/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 0, 13, 30, 7],⟨areaIndex (3,5,7),true,(3291/20000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(3291/20000)⟩, ⟨areaIndex (3,7,9),true,(96909/1000000)⟩, ⟨areaIndex (1,3,9),true,(185821/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93759/1000000)⟩, ⟨areaIndex (0,3,4),true,(224321/1000000)⟩, ⟨areaIndex (1,2,3),true,(140279/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(343219/1000000)⟩, ⟨areaIndex (4,5,9),true,(360357/1000000)⟩, ⟨areaIndex (3,8,9),false,(268561/500000)⟩,
   ⟨areaIndex (3,4,9),true,(282701/1000000)⟩, ⟨areaIndex (0,5,7),true,(174011/500000)⟩, ⟨areaIndex (0,3,9),true,(44263/100000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 52,[39, 14, 12, 67, 255],⟨areaIndex (0,5,9),true,(298277/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 328, 0, 330, 36],⟨areaIndex (0,5,8),true,(29241/250000)⟩⟩,
   .regular ⟨.polynomial 10,[356, 329, 351, 18, 260],⟨areaIndex (1,5,8),true,(3369/25000)⟩⟩, .regular ⟨.polynomial 12,[351, 330, 70, 19, 261],⟨areaIndex (2,5,8),true,(113313/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 331, 18, 333, 39],⟨areaIndex (3,5,8),true,(4911/31250)⟩⟩, .regular ⟨.polynomial 76,[41, 332, 12, 334, 40],⟨areaIndex (4,5,8),true,(93337/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[362, 20, 355, 352, 316],⟨areaIndex (2,5,9),true,(15437/125000)⟩⟩, .regular ⟨.polynomial 20,[374, 2, 368, 355, 29, 348, 326],⟨areaIndex (2,4,8),true,(35663/200000)⟩⟩,
   .regular ⟨.polynomial 21,[369, 22, 64, 349, 368, 3, 327],⟨areaIndex (4,8,9),true,(21867/125000)⟩⟩, .regular ⟨.polynomial 54,[363, 339, 358, 349, 11, 45, 267],⟨areaIndex (1,4,7),true,(152659/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[358, 340, 3, 350, 356, 46, 268],⟨areaIndex (2,4,7),true,(60819/500000)⟩⟩, .regular ⟨.polynomial 23,[66, 5, 365, 372, 383, 28, 330],⟨areaIndex (1,4,8),true,(8657/62500)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(8657/62500)⟩, ⟨areaIndex (2,4,7),true,(60819/500000)⟩, ⟨areaIndex (1,4,7),true,(152659/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(21867/125000)⟩, ⟨areaIndex (2,4,8),true,(35663/200000)⟩, ⟨areaIndex (2,5,9),true,(15437/125000)⟩,
   ⟨areaIndex (4,5,8),true,(93337/1000000)⟩, ⟨areaIndex (3,5,8),true,(4911/31250)⟩, ⟨areaIndex (2,5,8),true,(113313/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(3369/25000)⟩, ⟨areaIndex (0,5,8),true,(29241/250000)⟩, ⟨areaIndex (0,5,9),true,(298277/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 56,[67, 18, 365, 11, 375, 361, 270],⟨areaIndex (0,1,7),true,(250609/1000000)⟩⟩, .regular ⟨.polynomial 57,[17, 340, 30, 12, 374, 27, 55],⟨areaIndex (0,3,8),true,(207991/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[377, 341, 45, 13, 0, 20, 272],⟨areaIndex (0,7,8),true,(141073/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 21, 27, 43, 54, 16, 270],⟨areaIndex (0,7,9),true,(25779/100000)⟩⟩,
   .regular ⟨.polynomial 71,[29, 343, 28, 42, 55, 46, 271],⟨areaIndex (0,8,9),true,(56701/250000)⟩⟩, .regular ⟨.polynomial 28,[4, 380, 370],⟨areaIndex (0,1,3),true,(436609/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[41, 381, 21],⟨areaIndex (0,2,3),true,(92561/200000)⟩⟩, .regular ⟨.polynomial 30,[382, 3, 20],⟨areaIndex (0,3,9),true,(447699/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[381, 18, 14],⟨areaIndex (0,4,5),true,(303301/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 6, 350],⟨areaIndex (0,5,7),true,(351037/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 19, 16],⟨areaIndex (1,4,5),true,(366609/1000000)⟩⟩, .regular ⟨.polynomial 32,[20, 56, 352],⟨areaIndex (1,5,7),true,(219249/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(219249/500000)⟩, ⟨areaIndex (1,4,5),true,(366609/1000000)⟩, ⟨areaIndex (0,5,7),true,(351037/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(303301/1000000)⟩, ⟨areaIndex (0,3,9),true,(447699/1000000)⟩, ⟨areaIndex (0,2,3),true,(92561/200000)⟩,
   ⟨areaIndex (0,1,3),true,(436609/1000000)⟩, ⟨areaIndex (0,8,9),true,(56701/250000)⟩, ⟨areaIndex (0,7,9),true,(25779/100000)⟩,
   ⟨areaIndex (0,7,8),true,(141073/1000000)⟩, ⟨areaIndex (0,3,8),true,(207991/1000000)⟩, ⟨areaIndex (0,1,7),true,(250609/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 33,[27, 13, 364],⟨areaIndex (2,3,4),true,(308397/1000000)⟩⟩, .regular ⟨.polynomial 61,[280, 330, 39],⟨areaIndex (2,5,9),false,(590059/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 58, 355],⟨areaIndex (2,5,7),true,(392587/1000000)⟩⟩, .regular ⟨.polynomial 63,[367, 28, 357],⟨areaIndex (3,4,9),true,(282909/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[23, 286, 355],⟨areaIndex (3,8,9),false,(107397/200000)⟩⟩, .regular ⟨.polynomial 35,[23, 20, 356],⟨areaIndex (4,5,9),true,(361273/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(149307/250000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 68] ⟨areaIndex (0,1,9),true,(55729/500000)⟩,
   .regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(140279/1000000)⟩⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (0,2,5),true,(303301/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9],⟨areaIndex (2,4,5),false,(691603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[361, 388, 398, 22, 3, 353],⟨areaIndex (0,7,9),false,(567697/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(567697/1000000)⟩, ⟨areaIndex (2,4,5),false,(691603/1000000)⟩, ⟨areaIndex (0,2,5),true,(303301/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(140279/1000000)⟩, ⟨areaIndex (0,1,9),true,(55729/500000)⟩, ⟨areaIndex (4,5,9),false,(149307/250000)⟩,
   ⟨areaIndex (4,5,9),true,(361273/1000000)⟩, ⟨areaIndex (3,8,9),false,(107397/200000)⟩, ⟨areaIndex (3,4,9),true,(282909/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(392587/1000000)⟩, ⟨areaIndex (2,5,9),false,(590059/1000000)⟩, ⟨areaIndex (2,3,4),true,(308397/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[362, 389, 399, 23, 15, 13, 377],⟨areaIndex (4,5,7),true,(155993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[363, 390, 400, 24, 36, 386, 295],⟨areaIndex (5,7,9),false,(16041/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[355, 32, 36, 399, 20, 393, 392],⟨areaIndex (1,3,8),true,(418129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[356, 33, 37, 400, 26, 29, 15],⟨areaIndex (1,7,8),true,(212367/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[357, 34, 38, 401, 63, 29, 13],⟨areaIndex (2,7,8),true,(187839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[358, 35, 39, 402, 404, 381, 41],⟨areaIndex (3,7,8),true,(104121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[359, 36, 40, 403, 22, 14, 56],⟨areaIndex (3,8,9),true,(374037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[354, 43, 19, 396, 48, 391],⟨areaIndex (2,3,7),true,(18763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[355, 44, 20, 397, 400, 390, 37],⟨areaIndex (2,7,9),true,(11983/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[356, 45, 21, 398, 47, 59],⟨areaIndex (3,7,9),true,(12123/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[357, 41, 43, 7, 402, 392, 39],⟨areaIndex (2,8,9),true,(105877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[68, 5, 6, 3, 403, 357, 65],⟨areaIndex (1,7,9),false,(563443/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,9),false,(563443/1000000)⟩, ⟨areaIndex (2,8,9),true,(105877/1000000)⟩, ⟨areaIndex (3,7,9),true,(12123/125000)⟩,
   ⟨areaIndex (2,7,9),true,(11983/125000)⟩, ⟨areaIndex (2,3,7),true,(18763/200000)⟩, ⟨areaIndex (3,8,9),true,(374037/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(104121/1000000)⟩, ⟨areaIndex (2,7,8),true,(187839/1000000)⟩, ⟨areaIndex (1,7,8),true,(212367/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(418129/1000000)⟩, ⟨areaIndex (5,7,9),false,(16041/31250)⟩, ⟨areaIndex (4,5,7),true,(155993/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,7,9, true⟩,[13, 42, 44, 40, 3, 378, 54],⟨areaIndex (7,8,9),true,(1579/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[307, 55, 3, 49, 30, 15, 415],⟨areaIndex (0,2,7),true,(280159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[308, 377, 7, 45, 305, 396],⟨areaIndex (2,3,8),false,(600189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[22, 2, 5, 9, 46, 65],⟨areaIndex (3,5,7),true,(164851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[14, 3, 379, 381, 30, 51],⟨areaIndex (0,5,8),true,(2941/25000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[15, 4, 380, 382, 361, 5],⟨areaIndex (1,8,9),false,(343947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[16, 5, 381, 383, 395, 394, 26],⟨areaIndex (3,4,8),true,(127407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 6, 382, 384, 3, 69],⟨areaIndex (3,5,8),true,(7869/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[18, 7, 383, 385, 19, 26],⟨areaIndex (4,5,8),true,(23429/250000)⟩⟩, .regular ⟨.polynomial 43,[15, 386],⟨areaIndex (3,5,9),true,(703971/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[8, 421, 14],⟨areaIndex (0,2,3),true,(233487/500000)⟩⟩, .regular ⟨.polynomial 44,[45, 6, 3],⟨areaIndex (0,3,5),true,(483011/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(483011/1000000)⟩, ⟨areaIndex (0,2,3),true,(233487/500000)⟩, ⟨areaIndex (3,5,9),true,(703971/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(23429/250000)⟩, ⟨areaIndex (3,5,8),true,(7869/50000)⟩, ⟨areaIndex (3,4,8),true,(127407/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(343947/500000)⟩, ⟨areaIndex (0,5,8),true,(2941/25000)⟩, ⟨areaIndex (3,5,7),true,(164851/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(600189/1000000)⟩, ⟨areaIndex (0,2,7),true,(280159/1000000)⟩, ⟨areaIndex (7,8,9),true,(1579/10000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 73,[423, 44, 14],⟨areaIndex (0,3,9),true,(223887/500000)⟩⟩, .regular ⟨.polynomial 67,[8, 46, 390],⟨areaIndex (0,5,7),true,(351713/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[402, 16, 392],⟨areaIndex (3,4,9),true,(35373/125000)⟩⟩, .regular ⟨.polynomial 45,[321, 7, 390],⟨areaIndex (3,8,9),false,(536757/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[7, 55, 391],⟨areaIndex (4,5,9),true,(90413/250000)⟩⟩, .regular ⟨.polynomial 46,[394, 392, 16],⟨areaIndex (5,7,9),true,(3439/10000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 412, 422, 414, 40],⟨areaIndex (1,2,3),true,(7021/50000)⟩⟩, .regular ⟨.polynomial 75,[7, 4, 6, 408, 325],⟨areaIndex (0,3,4),true,(226551/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 16, 421, 416, 379],⟨areaIndex (2,3,7),true,(93881/1000000)⟩⟩, .regular ⟨.polynomial 47,[2, 11, 423, 415, 324],⟨areaIndex (1,3,9),true,(37191/200000)⟩⟩,
   .regular ⟨.polynomial 48,[423, 12, 0, 18, 381],⟨areaIndex (3,7,9),true,(48539/500000)⟩⟩, .regular ⟨.polynomial 49,[15, 0, 13, 29, 7],⟨areaIndex (3,5,7),true,(165021/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(165021/1000000)⟩, ⟨areaIndex (3,7,9),true,(48539/500000)⟩, ⟨areaIndex (1,3,9),true,(37191/200000)⟩,
   ⟨areaIndex (2,3,7),true,(93881/1000000)⟩, ⟨areaIndex (0,3,4),true,(226551/1000000)⟩, ⟨areaIndex (1,2,3),true,(7021/50000)⟩,
   ⟨areaIndex (5,7,9),true,(3439/10000)⟩, ⟨areaIndex (4,5,9),true,(90413/250000)⟩, ⟨areaIndex (3,8,9),false,(536757/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(35373/125000)⟩, ⟨areaIndex (0,5,7),true,(351713/1000000)⟩, ⟨areaIndex (0,3,9),true,(223887/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 52,[38, 14, 12, 65, 327],⟨areaIndex (0,5,9),true,(150587/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 400, 0, 402, 35],⟨areaIndex (0,5,8),true,(118287/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[428, 401, 423, 18, 332],⟨areaIndex (1,5,8),true,(134867/1000000)⟩⟩, .regular ⟨.polynomial 12,[423, 402, 68, 19, 333],⟨areaIndex (2,5,8),true,(5669/50000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 403, 18, 405, 38],⟨areaIndex (3,5,8),true,(492/3125)⟩⟩, .regular ⟨.polynomial 76,[40, 404, 12, 406, 39],⟨areaIndex (4,5,8),true,(18757/200000)⟩⟩,
   .regular ⟨.polynomial 14,[434, 20, 427, 424, 388],⟨areaIndex (2,5,9),true,(123517/1000000)⟩⟩, .regular ⟨.polynomial 21,[440, 21, 62, 420, 439, 2, 398],⟨areaIndex (4,8,9),true,(175529/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[434, 410, 429, 420, 10, 43, 338],⟨areaIndex (1,4,7),true,(152829/1000000)⟩⟩, .regular ⟨.polynomial 55,[429, 411, 2, 421, 427, 44, 339],⟨areaIndex (2,4,7),true,(7607/62500)⟩⟩,
   .regular ⟨.polynomial 23,[64, 4, 436, 443, 454, 27, 401],⟨areaIndex (1,4,8),true,(139303/1000000)⟩⟩, .regular ⟨.polynomial 56,[65, 17, 436, 10, 446, 432, 341],⟨areaIndex (0,1,7),true,(126813/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(126813/500000)⟩, ⟨areaIndex (1,4,8),true,(139303/1000000)⟩, ⟨areaIndex (2,4,7),true,(7607/62500)⟩,
   ⟨areaIndex (1,4,7),true,(152829/1000000)⟩, ⟨areaIndex (4,8,9),true,(175529/1000000)⟩, ⟨areaIndex (2,5,9),true,(123517/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18757/200000)⟩, ⟨areaIndex (3,5,8),true,(492/3125)⟩, ⟨areaIndex (2,5,8),true,(5669/50000)⟩,
   ⟨areaIndex (1,5,8),true,(134867/1000000)⟩, ⟨areaIndex (0,5,8),true,(118287/1000000)⟩, ⟨areaIndex (0,5,9),true,(150587/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 57,[16, 411, 29, 11, 445, 26, 53],⟨areaIndex (0,3,8),true,(209149/1000000)⟩⟩, .regular ⟨.polynomial 58,[448, 412, 43, 12, 0, 19, 343],⟨areaIndex (0,7,8),true,(142203/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[27, 20, 26, 41, 52, 15, 341],⟨areaIndex (0,7,9),true,(65143/250000)⟩⟩, .regular ⟨.polynomial 71,[28, 414, 27, 40, 53, 44, 342],⟨areaIndex (0,8,9),true,(229343/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 451, 441],⟨areaIndex (0,1,3),true,(219813/500000)⟩⟩, .regular ⟨.polynomial 72,[39, 452, 20],⟨areaIndex (0,2,3),true,(2919/6250)⟩⟩,
   .regular ⟨.polynomial 30,[453, 3, 19],⟨areaIndex (0,3,9),true,(9013/20000)⟩⟩, .regular ⟨.polynomial 59,[452, 17, 13],⟨areaIndex (0,4,5),true,(19067/62500)⟩⟩,
   .regular ⟨.polynomial 60,[18, 6, 421],⟨areaIndex (0,5,7),true,(35349/100000)⟩⟩, .regular ⟨.polynomial 31,[10, 18, 15],⟨areaIndex (1,4,5),true,(73591/200000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 54, 423],⟨areaIndex (1,5,7),true,(220117/500000)⟩⟩, .regular ⟨.polynomial 61,[350, 400, 37],⟨areaIndex (2,5,9),false,(589897/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(589897/1000000)⟩, ⟨areaIndex (1,5,7),true,(220117/500000)⟩, ⟨areaIndex (1,4,5),true,(73591/200000)⟩,
   ⟨areaIndex (0,5,7),true,(35349/100000)⟩, ⟨areaIndex (0,4,5),true,(19067/62500)⟩, ⟨areaIndex (0,3,9),true,(9013/20000)⟩,
   ⟨areaIndex (0,2,3),true,(2919/6250)⟩, ⟨areaIndex (0,1,3),true,(219813/500000)⟩, ⟨areaIndex (0,8,9),true,(229343/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(65143/250000)⟩, ⟨areaIndex (0,7,8),true,(142203/1000000)⟩, ⟨areaIndex (0,3,8),true,(209149/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 34,[20, 55, 425],⟨areaIndex (2,5,7),true,(394219/1000000)⟩⟩, .regular ⟨.polynomial 63,[437, 26, 427],⟨areaIndex (3,4,9),true,(141539/500000)⟩⟩,
   .regular ⟨.polynomial 64,[21, 356, 425],⟨areaIndex (3,8,9),false,(536697/1000000)⟩⟩, .regular ⟨.polynomial 35,[21, 19, 426],⟨areaIndex (4,5,9),true,(181157/500000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(597059/1000000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [17, 65] ⟨areaIndex (0,1,9),true,(1411/12500)⟩,
   .regular ⟨.polynomial 39,[35],⟨areaIndex (1,2,5),true,(7021/50000)⟩⟩, .regular ⟨.polynomial 40,[11],⟨areaIndex (0,2,5),true,(19067/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[430, 457, 467, 20, 2, 422],⟨areaIndex (0,7,9),false,(70939/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[431, 458, 468, 21, 13, 11, 446],⟨areaIndex (4,5,7),true,(78199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[432, 459, 469, 22, 33, 455, 364],⟨areaIndex (5,7,9),false,(102587/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[424, 29, 33, 468, 18, 462, 461],⟨areaIndex (1,3,8),true,(16747/40000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(16747/40000)⟩, ⟨areaIndex (5,7,9),false,(102587/200000)⟩, ⟨areaIndex (4,5,7),true,(78199/500000)⟩,
   ⟨areaIndex (0,7,9),false,(70939/125000)⟩, ⟨areaIndex (0,2,5),true,(19067/62500)⟩, ⟨areaIndex (1,2,5),true,(7021/50000)⟩,
   ⟨areaIndex (0,1,9),true,(1411/12500)⟩, ⟨areaIndex (4,5,9),false,(597059/1000000)⟩, ⟨areaIndex (4,5,9),true,(181157/500000)⟩,
   ⟨areaIndex (3,8,9),false,(536697/1000000)⟩, ⟨areaIndex (3,4,9),true,(141539/500000)⟩, ⟨areaIndex (2,5,7),true,(394219/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[425, 30, 34, 469, 24, 27, 13],⟨areaIndex (1,7,8),true,(2133/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[426, 31, 35, 470, 59, 27, 12],⟨areaIndex (2,7,8),true,(23613/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[427, 32, 36, 471, 473, 450, 38],⟨areaIndex (3,7,8),true,(52097/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[428, 33, 37, 472, 20, 13, 53],⟨areaIndex (3,8,9),true,(93691/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[429, 34, 38, 473, 25, 442, 46],⟨areaIndex (7,8,9),true,(19783/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[424, 41, 18, 466, 46, 461],⟨areaIndex (2,3,7),true,(18781/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[425, 42, 19, 467, 470, 460, 35],⟨areaIndex (2,7,9),true,(47933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[426, 43, 20, 468, 45, 57],⟨areaIndex (3,7,9),true,(9711/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[427, 39, 41, 8, 472, 462, 37],⟨areaIndex (2,8,9),true,(105903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[66, 6, 7, 3, 473, 427, 63],⟨areaIndex (1,7,9),false,(14077/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[376, 52, 2, 46, 28, 14, 484],⟨areaIndex (0,2,7),true,(282581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[377, 446, 7, 42, 374, 465],⟨areaIndex (2,3,8),false,(599823/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(599823/1000000)⟩, ⟨areaIndex (0,2,7),true,(282581/1000000)⟩, ⟨areaIndex (1,7,9),false,(14077/25000)⟩,
   ⟨areaIndex (2,8,9),true,(105903/1000000)⟩, ⟨areaIndex (3,7,9),true,(9711/100000)⟩, ⟨areaIndex (2,7,9),true,(47933/500000)⟩,
   ⟨areaIndex (2,3,7),true,(18781/200000)⟩, ⟨areaIndex (7,8,9),true,(19783/125000)⟩, ⟨areaIndex (3,8,9),true,(93691/250000)⟩,
   ⟨areaIndex (3,7,8),true,(52097/500000)⟩, ⟨areaIndex (2,7,8),true,(23613/125000)⟩, ⟨areaIndex (1,7,8),true,(2133/10000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[21, 7, 4, 9, 43, 62],⟨areaIndex (3,5,7),true,(33031/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[14, 8, 448, 450, 28, 48],⟨areaIndex (0,5,8),true,(14837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[15, 9, 449, 451, 430, 4],⟨areaIndex (1,8,9),false,(687659/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[16, 10, 450, 452, 464, 463, 25],⟨areaIndex (3,4,8),true,(63731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 11, 451, 453, 3, 66],⟨areaIndex (3,5,8),true,(7879/50000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[18, 12, 452, 454, 19, 25],⟨areaIndex (4,5,8),true,(94047/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 455],⟨areaIndex (3,5,9),true,(176011/250000)⟩⟩, .regular ⟨.polynomial 66,[8, 490, 13],⟨areaIndex (0,2,3),true,(234743/500000)⟩⟩,
   .regular ⟨.polynomial 44,[43, 6, 3],⟨areaIndex (0,3,5),true,(19417/40000)⟩⟩, .regular ⟨.polynomial 73,[492, 42, 13],⟨areaIndex (0,3,9),true,(225341/500000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 44, 459],⟨areaIndex (0,5,7),true,(353899/1000000)⟩⟩, .regular ⟨.polynomial 68,[471, 15, 461],⟨areaIndex (3,4,9),true,(28311/100000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(28311/100000)⟩, ⟨areaIndex (0,5,7),true,(353899/1000000)⟩, ⟨areaIndex (0,3,9),true,(225341/500000)⟩,
   ⟨areaIndex (0,3,5),true,(19417/40000)⟩, ⟨areaIndex (0,2,3),true,(234743/500000)⟩, ⟨areaIndex (3,5,9),true,(176011/250000)⟩,
   ⟨areaIndex (4,5,8),true,(94047/1000000)⟩, ⟨areaIndex (3,5,8),true,(7879/50000)⟩, ⟨areaIndex (3,4,8),true,(63731/500000)⟩,
   ⟨areaIndex (1,8,9),false,(687659/1000000)⟩, ⟨areaIndex (0,5,8),true,(14837/125000)⟩, ⟨areaIndex (3,5,7),true,(33031/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 45,[390, 7, 459],⟨areaIndex (3,8,9),false,(536557/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 53, 460],⟨areaIndex (4,5,9),true,(22661/62500)⟩⟩,
   .regular ⟨.polynomial 46,[463, 461, 21],⟨areaIndex (5,7,9),true,(43033/125000)⟩⟩, .regular ⟨.polynomial 4,[32, 481, 491, 483, 39],⟨areaIndex (1,2,3),true,(439/3125)⟩⟩,
   .regular ⟨.polynomial 75,[7, 4, 6, 477, 394],⟨areaIndex (0,3,4),true,(227841/1000000)⟩⟩, .regular ⟨.polynomial 69,[1, 16, 490, 485, 448],⟨areaIndex (2,3,7),true,(46967/500000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 11, 492, 484, 393],⟨areaIndex (1,3,9),true,(186013/1000000)⟩⟩, .regular ⟨.polynomial 48,[492, 12, 0, 18, 450],⟨areaIndex (3,7,9),true,(1518/15625)⟩⟩,
   .regular ⟨.polynomial 49,[15, 0, 13, 29, 7],⟨areaIndex (3,5,7),true,(661/4000)⟩⟩, .regular ⟨.polynomial 52,[37, 14, 12, 62, 396],⟨areaIndex (0,5,9),true,(302913/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 469, 0, 471, 35],⟨areaIndex (0,5,8),true,(59543/500000)⟩⟩, .regular ⟨.polynomial 10,[497, 470, 492, 18, 401],⟨areaIndex (1,5,8),true,(67463/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(67463/500000)⟩, ⟨areaIndex (0,5,8),true,(59543/500000)⟩, ⟨areaIndex (0,5,9),true,(302913/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(661/4000)⟩, ⟨areaIndex (3,7,9),true,(1518/15625)⟩, ⟨areaIndex (1,3,9),true,(186013/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(46967/500000)⟩, ⟨areaIndex (0,3,4),true,(227841/1000000)⟩, ⟨areaIndex (1,2,3),true,(439/3125)⟩,
   ⟨areaIndex (5,7,9),true,(43033/125000)⟩, ⟨areaIndex (4,5,9),true,(22661/62500)⟩, ⟨areaIndex (3,8,9),false,(536557/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 12,[492, 471, 65, 19, 402],⟨areaIndex (2,5,8),true,(14177/125000)⟩⟩, .regular ⟨.polynomial 13,[4, 472, 18, 474, 38],⟨areaIndex (3,5,8),true,(157611/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[40, 473, 12, 475, 39],⟨areaIndex (4,5,8),true,(47047/500000)⟩⟩, .regular ⟨.polynomial 14,[503, 20, 496, 493, 457],⟨areaIndex (2,5,9),true,(123527/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[509, 21, 60, 489, 508, 2, 467],⟨areaIndex (4,8,9),true,(175889/1000000)⟩⟩, .regular ⟨.polynomial 54,[503, 479, 498, 489, 10, 43, 407],⟨areaIndex (1,4,7),true,(19117/125000)⟩⟩,
   .regular ⟨.polynomial 55,[498, 480, 2, 490, 496, 44, 408],⟨areaIndex (2,4,7),true,(121761/1000000)⟩⟩, .regular ⟨.polynomial 23,[62, 4, 505, 512, 523, 27, 470],⟨areaIndex (1,4,8),true,(27957/200000)⟩⟩,
   .regular ⟨.polynomial 56,[63, 17, 505, 10, 515, 501, 410],⟨areaIndex (0,1,7),true,(255353/1000000)⟩⟩, .regular ⟨.polynomial 57,[16, 480, 29, 11, 514, 26, 52],⟨areaIndex (0,3,8),true,(10491/50000)⟩⟩,
   .regular ⟨.polynomial 58,[517, 481, 43, 12, 0, 19, 412],⟨areaIndex (0,7,8),true,(35713/250000)⟩⟩, .regular ⟨.polynomial 27,[27, 20, 26, 40, 51, 15, 410],⟨areaIndex (0,7,9),true,(32773/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(32773/125000)⟩, ⟨areaIndex (0,7,8),true,(35713/250000)⟩, ⟨areaIndex (0,3,8),true,(10491/50000)⟩,
   ⟨areaIndex (0,1,7),true,(255353/1000000)⟩, ⟨areaIndex (1,4,8),true,(27957/200000)⟩, ⟨areaIndex (2,4,7),true,(121761/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(19117/125000)⟩, ⟨areaIndex (4,8,9),true,(175889/1000000)⟩, ⟨areaIndex (2,5,9),true,(123527/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(47047/500000)⟩, ⟨areaIndex (3,5,8),true,(157611/1000000)⟩, ⟨areaIndex (2,5,8),true,(14177/125000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 71,[28, 483, 27, 39, 52, 44, 411],⟨areaIndex (0,8,9),true,(230871/1000000)⟩⟩, .regular ⟨.polynomial 28,[4, 520, 510],⟨areaIndex (0,1,3),true,(441353/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[39, 521, 20],⟨areaIndex (0,2,3),true,(93903/200000)⟩⟩, .regular ⟨.polynomial 30,[522, 3, 19],⟨areaIndex (0,3,9),true,(28271/62500)⟩⟩,
   .regular ⟨.polynomial 59,[521, 17, 13],⟨areaIndex (0,4,5),true,(15309/50000)⟩⟩, .regular ⟨.polynomial 60,[18, 6, 490],⟨areaIndex (0,5,7),true,(177469/500000)⟩⟩,
   .regular ⟨.polynomial 77,[515, 12, 502],⟨areaIndex (1,3,4),true,(42367/125000)⟩⟩, .regular ⟨.polynomial 31,[11, 19, 16],⟨areaIndex (1,4,5),true,(73761/200000)⟩⟩,
   .regular ⟨.polynomial 32,[20, 55, 493],⟨areaIndex (1,5,7),true,(220613/500000)⟩⟩, .regular ⟨.polynomial 61,[420, 470, 38],⟨areaIndex (2,5,9),false,(9216/15625)⟩⟩,
   .regular ⟨.polynomial 34,[21, 56, 495],⟨areaIndex (2,5,7),true,(9883/25000)⟩⟩, .regular ⟨.polynomial 63,[507, 27, 497],⟨areaIndex (3,4,9),true,(17697/62500)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(17697/62500)⟩, ⟨areaIndex (2,5,7),true,(9883/25000)⟩, ⟨areaIndex (2,5,9),false,(9216/15625)⟩,
   ⟨areaIndex (1,5,7),true,(220613/500000)⟩, ⟨areaIndex (1,4,5),true,(73761/200000)⟩, ⟨areaIndex (1,3,4),true,(42367/125000)⟩,
   ⟨areaIndex (0,5,7),true,(177469/500000)⟩, ⟨areaIndex (0,4,5),true,(15309/50000)⟩, ⟨areaIndex (0,3,9),true,(28271/62500)⟩,
   ⟨areaIndex (0,2,3),true,(93903/200000)⟩, ⟨areaIndex (0,1,3),true,(441353/1000000)⟩, ⟨areaIndex (0,8,9),true,(230871/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 64,[22, 426, 495],⟨areaIndex (3,8,9),false,(268263/500000)⟩⟩, .regular ⟨.polynomial 35,[22, 20, 496],⟨areaIndex (4,5,9),true,(362983/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(119397/200000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 66] ⟨areaIndex (0,1,9),true,(22739/200000)⟩,
   .regular ⟨.polynomial 39,[36],⟨areaIndex (1,2,5),true,(439/3125)⟩⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (0,2,5),true,(15309/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[500, 527, 537, 21, 2, 492],⟨areaIndex (0,7,9),false,(283703/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[501, 528, 538, 22, 14, 11, 516],⟨areaIndex (4,5,7),true,(156653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[502, 529, 539, 23, 34, 525, 434],⟨areaIndex (5,7,9),false,(128177/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[495, 37, 21, 540, 538, 53, 28],⟨areaIndex (4,7,8),true,(3571/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[495, 31, 35, 539, 20, 15, 532],⟨areaIndex (1,3,8),true,(83807/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[496, 32, 36, 540, 26, 29, 14],⟨areaIndex (1,7,8),true,(213851/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(213851/1000000)⟩, ⟨areaIndex (1,3,8),true,(83807/200000)⟩, ⟨areaIndex (4,7,8),true,(3571/31250)⟩,
   ⟨areaIndex (5,7,9),false,(128177/250000)⟩, ⟨areaIndex (4,5,7),true,(156653/1000000)⟩, ⟨areaIndex (0,7,9),false,(283703/500000)⟩,
   ⟨areaIndex (0,2,5),true,(15309/50000)⟩, ⟨areaIndex (1,2,5),true,(439/3125)⟩, ⟨areaIndex (0,1,9),true,(22739/200000)⟩,
   ⟨areaIndex (4,5,9),false,(119397/200000)⟩, ⟨areaIndex (4,5,9),true,(362983/1000000)⟩, ⟨areaIndex (3,8,9),false,(268263/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[497, 33, 37, 541, 61, 29, 13],⟨areaIndex (2,7,8),true,(189571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[498, 34, 38, 542, 544, 521, 40],⟨areaIndex (3,7,8),true,(10423/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[499, 35, 39, 543, 22, 14, 55],⟨areaIndex (3,8,9),true,(187589/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[500, 36, 40, 544, 27, 513, 48],⟨areaIndex (7,8,9),true,(7933/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[495, 43, 19, 537, 48, 532],⟨areaIndex (2,3,7),true,(93947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[496, 44, 20, 538, 541, 531, 37],⟨areaIndex (2,7,9),true,(95867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[497, 45, 21, 539, 47, 59],⟨areaIndex (3,7,9),true,(97169/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[498, 41, 43, 8, 543, 533, 39],⟨areaIndex (2,8,9),true,(52959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[68, 6, 7, 3, 544, 498, 65],⟨areaIndex (1,7,9),false,(140727/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[447, 54, 2, 48, 30, 15, 555],⟨areaIndex (0,2,7),true,(283989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[448, 517, 7, 44, 445, 536],⟨areaIndex (2,3,8),false,(119921/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[22, 7, 4, 9, 45, 64],⟨areaIndex (3,5,7),true,(82659/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(82659/500000)⟩, ⟨areaIndex (2,3,8),false,(119921/200000)⟩, ⟨areaIndex (0,2,7),true,(283989/1000000)⟩,
   ⟨areaIndex (1,7,9),false,(140727/250000)⟩, ⟨areaIndex (2,8,9),true,(52959/500000)⟩, ⟨areaIndex (3,7,9),true,(97169/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(95867/1000000)⟩, ⟨areaIndex (2,3,7),true,(93947/1000000)⟩, ⟨areaIndex (7,8,9),true,(7933/50000)⟩,
   ⟨areaIndex (3,8,9),true,(187589/500000)⟩, ⟨areaIndex (3,7,8),true,(10423/100000)⟩, ⟨areaIndex (2,7,8),true,(189571/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[15, 8, 519, 521, 30, 50],⟨areaIndex (0,5,8),true,(119327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[16, 9, 520, 522, 501, 4],⟨areaIndex (1,8,9),false,(27501/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[17, 10, 521, 523, 535, 534, 26],⟨areaIndex (3,4,8),true,(127491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[18, 11, 522, 524, 3, 68],⟨areaIndex (3,5,8),true,(157693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[19, 12, 523, 525, 20, 26],⟨areaIndex (4,5,8),true,(5891/62500)⟩⟩, .regular ⟨.polynomial 43,[15, 526],⟨areaIndex (3,5,9),true,(8801/12500)⟩⟩,
   .regular ⟨.polynomial 66,[8, 561, 13],⟨areaIndex (0,2,3),true,(58867/125000)⟩⟩, .regular ⟨.polynomial 44,[45, 6, 3],⟨areaIndex (0,3,5),true,(12171/25000)⟩⟩,
   .regular ⟨.polynomial 73,[563, 44, 13],⟨areaIndex (0,3,9),true,(452353/1000000)⟩⟩, .regular ⟨.polynomial 67,[8, 46, 530],⟨areaIndex (0,5,7),true,(355179/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[542, 15, 532],⟨areaIndex (3,4,9),true,(283169/1000000)⟩⟩, .regular ⟨.polynomial 45,[461, 7, 530],⟨areaIndex (3,8,9),false,(134111/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(134111/250000)⟩, ⟨areaIndex (3,4,9),true,(283169/1000000)⟩, ⟨areaIndex (0,5,7),true,(355179/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(452353/1000000)⟩, ⟨areaIndex (0,3,5),true,(12171/25000)⟩, ⟨areaIndex (0,2,3),true,(58867/125000)⟩,
   ⟨areaIndex (3,5,9),true,(8801/12500)⟩, ⟨areaIndex (4,5,8),true,(5891/62500)⟩, ⟨areaIndex (3,5,8),true,(157693/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(127491/1000000)⟩, ⟨areaIndex (1,8,9),false,(27501/40000)⟩, ⟨areaIndex (0,5,8),true,(119327/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 74,[7, 55, 531],⟨areaIndex (4,5,9),true,(72629/200000)⟩⟩, .regular ⟨.polynomial 46,[534, 532, 21],⟨areaIndex (5,7,9),true,(17233/50000)⟩⟩,
   .regular ⟨.polynomial 4,[33, 552, 562, 554, 40],⟨areaIndex (1,2,3),true,(140507/1000000)⟩⟩, .regular ⟨.polynomial 75,[7, 4, 6, 548, 465],⟨areaIndex (0,3,4),true,(228583/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 16, 561, 556, 519],⟨areaIndex (2,3,7),true,(46981/500000)⟩⟩, .regular ⟨.polynomial 47,[2, 11, 563, 555, 464],⟨areaIndex (1,3,9),true,(4651/25000)⟩⟩,
   .regular ⟨.polynomial 48,[563, 12, 0, 18, 521],⟨areaIndex (3,7,9),true,(9719/100000)⟩⟩, .regular ⟨.polynomial 49,[15, 0, 13, 29, 7],⟨areaIndex (3,5,7),true,(165371/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[38, 14, 12, 64, 467],⟨areaIndex (0,5,9),true,(303983/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 540, 0, 542, 36],⟨areaIndex (0,5,8),true,(23913/200000)⟩⟩,
   .regular ⟨.polynomial 10,[568, 541, 563, 18, 472],⟨areaIndex (1,5,8),true,(134959/1000000)⟩⟩, .regular ⟨.polynomial 12,[563, 542, 67, 19, 473],⟨areaIndex (2,5,8),true,(22687/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(22687/200000)⟩, ⟨areaIndex (1,5,8),true,(134959/1000000)⟩, ⟨areaIndex (0,5,8),true,(23913/200000)⟩,
   ⟨areaIndex (0,5,9),true,(303983/1000000)⟩, ⟨areaIndex (3,5,7),true,(165371/1000000)⟩, ⟨areaIndex (3,7,9),true,(9719/100000)⟩,
   ⟨areaIndex (1,3,9),true,(4651/25000)⟩, ⟨areaIndex (2,3,7),true,(46981/500000)⟩, ⟨areaIndex (0,3,4),true,(228583/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(140507/1000000)⟩, ⟨areaIndex (5,7,9),true,(17233/50000)⟩, ⟨areaIndex (4,5,9),true,(72629/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 13,[4, 543, 18, 545, 39],⟨areaIndex (3,5,8),true,(157709/1000000)⟩⟩, .regular ⟨.polynomial 76,[41, 544, 12, 546, 40],⟨areaIndex (4,5,8),true,(47143/500000)⟩⟩,
   .regular ⟨.polynomial 14,[574, 20, 567, 564, 528],⟨areaIndex (2,5,9),true,(30883/250000)⟩⟩, .regular ⟨.polynomial 78,[560, 63, 14, 582, 16, 17, 477],⟨areaIndex (0,4,7),true,(25207/125000)⟩⟩,
   .regular ⟨.polynomial 21,[581, 22, 63, 561, 580, 3, 539],⟨areaIndex (4,8,9),true,(88051/500000)⟩⟩, .regular ⟨.polynomial 54,[575, 551, 570, 561, 11, 45, 479],⟨areaIndex (1,4,7),true,(76501/500000)⟩⟩,
   .regular ⟨.polynomial 55,[570, 552, 3, 562, 568, 46, 480],⟨areaIndex (2,4,7),true,(1903/15625)⟩⟩, .regular ⟨.polynomial 23,[65, 5, 577, 584, 595, 28, 542],⟨areaIndex (1,4,8),true,(140069/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[66, 18, 577, 11, 587, 573, 482],⟨areaIndex (0,1,7),true,(256457/1000000)⟩⟩, .regular ⟨.polynomial 57,[17, 552, 30, 12, 586, 27, 54],⟨areaIndex (0,3,8),true,(21021/100000)⟩⟩,
   .regular ⟨.polynomial 79,[6, 553, 48, 13, 587, 20, 55],⟨areaIndex (0,7,8),true,(143293/1000000)⟩⟩, .regular ⟨.polynomial 27,[28, 21, 27, 41, 53, 16, 482],⟨areaIndex (0,7,9),true,(263221/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(263221/1000000)⟩, ⟨areaIndex (0,7,8),true,(143293/1000000)⟩, ⟨areaIndex (0,3,8),true,(21021/100000)⟩,
   ⟨areaIndex (0,1,7),true,(256457/1000000)⟩, ⟨areaIndex (1,4,8),true,(140069/1000000)⟩, ⟨areaIndex (2,4,7),true,(1903/15625)⟩,
   ⟨areaIndex (1,4,7),true,(76501/500000)⟩, ⟨areaIndex (4,8,9),true,(88051/500000)⟩, ⟨areaIndex (0,4,7),true,(25207/125000)⟩,
   ⟨areaIndex (2,5,9),true,(30883/250000)⟩, ⟨areaIndex (4,5,8),true,(47143/500000)⟩, ⟨areaIndex (3,5,8),true,(157709/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 71,[29, 555, 28, 40, 54, 45, 483],⟨areaIndex (0,8,9),true,(23179/100000)⟩⟩, .regular ⟨.polynomial 28,[4, 592, 582],⟨areaIndex (0,1,3),true,(442457/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[40, 593, 21],⟨areaIndex (0,2,3),true,(470951/1000000)⟩⟩, .regular ⟨.polynomial 30,[594, 3, 20],⟨areaIndex (0,3,9),true,(453411/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[593, 18, 14],⟨areaIndex (0,4,5),true,(306851/1000000)⟩⟩, .regular ⟨.polynomial 60,[19, 6, 562],⟨areaIndex (0,5,7),true,(177929/500000)⟩⟩,
   .regular ⟨.polynomial 77,[587, 12, 574],⟨areaIndex (1,3,4),true,(169501/500000)⟩⟩, .regular ⟨.polynomial 31,[11, 20, 17],⟨areaIndex (1,4,5),true,(184657/500000)⟩⟩,
   .regular ⟨.polynomial 32,[21, 56, 565],⟨areaIndex (1,5,7),true,(44181/100000)⟩⟩, .regular ⟨.polynomial 61,[492, 542, 39],⟨areaIndex (2,5,9),false,(147447/250000)⟩⟩,
   .regular ⟨.polynomial 34,[22, 57, 567],⟨areaIndex (2,5,7),true,(198003/500000)⟩⟩, .regular ⟨.polynomial 63,[579, 28, 569],⟨areaIndex (3,4,9),true,(28319/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(28319/100000)⟩, ⟨areaIndex (2,5,7),true,(198003/500000)⟩, ⟨areaIndex (2,5,9),false,(147447/250000)⟩,
   ⟨areaIndex (1,5,7),true,(44181/100000)⟩, ⟨areaIndex (1,4,5),true,(184657/500000)⟩, ⟨areaIndex (1,3,4),true,(169501/500000)⟩,
   ⟨areaIndex (0,5,7),true,(177929/500000)⟩, ⟨areaIndex (0,4,5),true,(306851/1000000)⟩, ⟨areaIndex (0,3,9),true,(453411/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(470951/1000000)⟩, ⟨areaIndex (0,1,3),true,(442457/1000000)⟩, ⟨areaIndex (0,8,9),true,(23179/100000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 64,[23, 498, 567],⟨areaIndex (3,8,9),false,(134107/250000)⟩⟩, .regular ⟨.polynomial 35,[23, 20, 568],⟨areaIndex (4,5,9),true,(90847/250000)⟩⟩,
   .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(596947/1000000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 68] ⟨areaIndex (0,1,9),true,(114213/1000000)⟩,
   .regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(140507/1000000)⟩⟩, .regular ⟨.polynomial 40,[12],⟨areaIndex (0,2,5),true,(306851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[572, 599, 609, 21, 2, 564],⟨areaIndex (0,7,9),false,(567339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[573, 600, 610, 22, 14, 11, 588],⟨areaIndex (4,5,7),true,(156807/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[574, 601, 611, 23, 35, 597, 506],⟨areaIndex (5,7,9),false,(512569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[567, 38, 21, 612, 610, 54, 28],⟨areaIndex (4,7,8),true,(7147/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[567, 32, 36, 611, 20, 15, 604],⟨areaIndex (1,3,8),true,(419287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[568, 33, 37, 612, 26, 29, 14],⟨areaIndex (1,7,8),true,(107097/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(107097/500000)⟩, ⟨areaIndex (1,3,8),true,(419287/1000000)⟩, ⟨areaIndex (4,7,8),true,(7147/62500)⟩,
   ⟨areaIndex (5,7,9),false,(512569/1000000)⟩, ⟨areaIndex (4,5,7),true,(156807/1000000)⟩, ⟨areaIndex (0,7,9),false,(567339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(306851/1000000)⟩, ⟨areaIndex (1,2,5),true,(140507/1000000)⟩, ⟨areaIndex (0,1,9),true,(114213/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(596947/1000000)⟩, ⟨areaIndex (4,5,9),true,(90847/250000)⟩, ⟨areaIndex (3,8,9),false,(134107/250000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[569, 34, 38, 613, 62, 29, 13],⟨areaIndex (2,7,8),true,(189973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[570, 35, 39, 614, 616, 593, 41],⟨areaIndex (3,7,8),true,(13031/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[571, 36, 40, 615, 22, 14, 56],⟨areaIndex (3,8,9),true,(375433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[572, 37, 41, 616, 27, 585, 49],⟨areaIndex (7,8,9),true,(158939/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[567, 44, 19, 609, 49, 604],⟨areaIndex (2,3,7),true,(93969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[568, 45, 20, 610, 47, 59],⟨areaIndex (3,7,9),true,(243/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[569, 41, 43, 7, 614, 604, 39],⟨areaIndex (2,8,9),true,(13241/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[68, 5, 6, 2, 615, 569, 65],⟨areaIndex (1,7,9),false,(562811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[518, 54, 2, 48, 29, 14, 626],⟨areaIndex (0,2,7),true,(284899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[519, 588, 6, 44, 516, 607],⟨areaIndex (2,3,8),false,(599481/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[21, 6, 4, 8, 45, 64],⟨areaIndex (3,5,7),true,(33081/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[14, 7, 590, 592, 29, 50],⟨areaIndex (0,5,8),true,(2993/25000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(2993/25000)⟩, ⟨areaIndex (3,5,7),true,(33081/200000)⟩, ⟨areaIndex (2,3,8),false,(599481/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(284899/1000000)⟩, ⟨areaIndex (1,7,9),false,(562811/1000000)⟩, ⟨areaIndex (2,8,9),true,(13241/125000)⟩,
   ⟨areaIndex (3,7,9),true,(243/2500)⟩, ⟨areaIndex (2,3,7),true,(93969/1000000)⟩, ⟨areaIndex (7,8,9),true,(158939/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(375433/1000000)⟩, ⟨areaIndex (3,7,8),true,(13031/125000)⟩, ⟨areaIndex (2,7,8),true,(189973/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[15, 8, 591, 593, 572, 4],⟨areaIndex (1,8,9),false,(137489/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[16, 9, 592, 594, 606, 605, 25],⟨areaIndex (3,4,8),true,(127507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[17, 10, 593, 595, 3, 68],⟨areaIndex (3,5,8),true,(78879/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[18, 11, 594, 596, 19, 25],⟨areaIndex (4,5,8),true,(94383/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[14, 597],⟨areaIndex (3,5,9),true,(352049/500000)⟩⟩, .regular ⟨.polynomial 66,[8, 632, 12],⟨areaIndex (0,2,3),true,(117967/250000)⟩⟩,
   .regular ⟨.polynomial 44,[44, 6, 3],⟨areaIndex (0,3,5),true,(60961/125000)⟩⟩, .regular ⟨.polynomial 73,[634, 43, 13],⟨areaIndex (0,3,9),true,(453421/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 45, 601],⟨areaIndex (0,5,7),true,(356013/1000000)⟩⟩, .regular ⟨.polynomial 68,[613, 15, 603],⟨areaIndex (3,4,9),true,(177/625)⟩⟩,
   .regular ⟨.polynomial 45,[532, 7, 601],⟨areaIndex (3,8,9),false,(536379/1000000)⟩⟩, .regular ⟨.polynomial 74,[7, 54, 602],⟨areaIndex (4,5,9),true,(72697/200000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(72697/200000)⟩, ⟨areaIndex (3,8,9),false,(536379/1000000)⟩, ⟨areaIndex (3,4,9),true,(177/625)⟩,
   ⟨areaIndex (0,5,7),true,(356013/1000000)⟩, ⟨areaIndex (0,3,9),true,(453421/1000000)⟩, ⟨areaIndex (0,3,5),true,(60961/125000)⟩,
   ⟨areaIndex (0,2,3),true,(117967/250000)⟩, ⟨areaIndex (3,5,9),true,(352049/500000)⟩, ⟨areaIndex (4,5,8),true,(94383/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(78879/500000)⟩, ⟨areaIndex (3,4,8),true,(127507/1000000)⟩, ⟨areaIndex (1,8,9),false,(137489/200000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 46,[605, 603, 20],⟨areaIndex (5,7,9),true,(344939/1000000)⟩⟩, .regular ⟨.polynomial 4,[32, 623, 633, 625, 39],⟨areaIndex (1,2,3),true,(3513/25000)⟩⟩,
   .regular ⟨.polynomial 75,[7, 4, 6, 619, 536],⟨areaIndex (0,3,4),true,(114517/500000)⟩⟩, .regular ⟨.polynomial 69,[1, 16, 632, 627, 590],⟨areaIndex (2,3,7),true,(11747/125000)⟩⟩,
   .regular ⟨.polynomial 47,[2, 11, 634, 626, 535],⟨areaIndex (1,3,9),true,(46513/250000)⟩⟩, .regular ⟨.polynomial 48,[634, 12, 0, 18, 592],⟨areaIndex (3,7,9),true,(9721/100000)⟩⟩,
   .regular ⟨.polynomial 49,[15, 0, 13, 28, 7],⟨areaIndex (3,5,7),true,(41359/250000)⟩⟩, .regular ⟨.polynomial 52,[37, 14, 12, 64, 538],⟨areaIndex (0,5,9),true,(76157/250000)⟩⟩,
   .regular ⟨.polynomial 53,[11, 611, 0, 613, 35],⟨areaIndex (0,5,8),true,(59933/500000)⟩⟩, .regular ⟨.polynomial 10,[639, 612, 634, 18, 543],⟨areaIndex (1,5,8),true,(67489/500000)⟩⟩,
   .regular ⟨.polynomial 12,[634, 613, 67, 19, 544],⟨areaIndex (2,5,8),true,(113447/1000000)⟩⟩, .regular ⟨.polynomial 13,[4, 614, 18, 616, 38],⟨areaIndex (3,5,8),true,(157767/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(157767/1000000)⟩, ⟨areaIndex (2,5,8),true,(113447/1000000)⟩, ⟨areaIndex (1,5,8),true,(67489/500000)⟩,
   ⟨areaIndex (0,5,8),true,(59933/500000)⟩, ⟨areaIndex (0,5,9),true,(76157/250000)⟩, ⟨areaIndex (3,5,7),true,(41359/250000)⟩,
   ⟨areaIndex (3,7,9),true,(9721/100000)⟩, ⟨areaIndex (1,3,9),true,(46513/250000)⟩, ⟨areaIndex (2,3,7),true,(11747/125000)⟩,
   ⟨areaIndex (0,3,4),true,(114517/500000)⟩, ⟨areaIndex (1,2,3),true,(3513/25000)⟩, ⟨areaIndex (5,7,9),true,(344939/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 76,[40, 615, 12, 617, 39],⟨areaIndex (4,5,8),true,(94401/1000000)⟩⟩, .regular ⟨.polynomial 14,[645, 20, 638, 635, 599],⟨areaIndex (2,5,9),true,(61767/500000)⟩⟩,
   .regular ⟨.polynomial 78,[631, 62, 14, 653, 16, 17, 548],⟨areaIndex (0,4,7),true,(202133/1000000)⟩⟩, .regular ⟨.polynomial 21,[652, 22, 62, 632, 651, 3, 610],⟨areaIndex (4,8,9),true,(17623/100000)⟩⟩,
   .regular ⟨.polynomial 54,[646, 622, 641, 632, 11, 44, 550],⟨areaIndex (1,4,7),true,(153041/1000000)⟩⟩, .regular ⟨.polynomial 55,[641, 623, 3, 633, 639, 45, 551],⟨areaIndex (2,4,7),true,(12181/100000)⟩⟩,
   .regular ⟨.polynomial 23,[64, 5, 648, 655, 666, 28, 613],⟨areaIndex (1,4,8),true,(140247/1000000)⟩⟩, .regular ⟨.polynomial 56,[65, 18, 648, 11, 658, 644, 553],⟨areaIndex (0,1,7),true,(257173/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 623, 30, 12, 657, 27, 53],⟨areaIndex (0,3,8),true,(210443/1000000)⟩⟩, .regular ⟨.polynomial 79,[6, 624, 47, 13, 658, 20, 54],⟨areaIndex (0,7,8),true,(4487/31250)⟩⟩,
   .regular ⟨.polynomial 27,[28, 21, 27, 112, 52, 16, 553],⟨areaIndex (0,7,9),true,(263889/1000000)⟩⟩, .regular ⟨.polynomial 71,[29, 626, 28, 40, 53, 44, 554],⟨areaIndex (0,8,9),true,(116177/500000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(116177/500000)⟩, ⟨areaIndex (0,7,9),true,(263889/1000000)⟩, ⟨areaIndex (0,7,8),true,(4487/31250)⟩,
   ⟨areaIndex (0,3,8),true,(210443/1000000)⟩, ⟨areaIndex (0,1,7),true,(257173/1000000)⟩, ⟨areaIndex (1,4,8),true,(140247/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(12181/100000)⟩, ⟨areaIndex (1,4,7),true,(153041/1000000)⟩, ⟨areaIndex (4,8,9),true,(17623/100000)⟩,
   ⟨areaIndex (0,4,7),true,(202133/1000000)⟩, ⟨areaIndex (2,5,9),true,(61767/500000)⟩, ⟨areaIndex (4,5,8),true,(94401/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 28,[4, 663, 653],⟨areaIndex (0,1,3),true,(443173/1000000)⟩⟩, .regular ⟨.polynomial 72,[40, 664, 21],⟨areaIndex (0,2,3),true,(151/320)⟩⟩,
   .regular ⟨.polynomial 30,[665, 3, 20],⟨areaIndex (0,3,9),true,(454099/1000000)⟩⟩, .regular ⟨.polynomial 59,[664, 18, 14],⟨areaIndex (0,4,5),true,(307267/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 6, 633],⟨areaIndex (0,5,7),true,(7129/20000)⟩⟩, .regular ⟨.polynomial 77,[658, 12, 645],⟨areaIndex (1,3,4),true,(339041/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[11, 20, 17],⟨areaIndex (1,4,5),true,(184813/500000)⟩⟩, .regular ⟨.polynomial 32,[21, 55, 636],⟨areaIndex (1,5,7),true,(110543/250000)⟩⟩,
   .regular ⟨.polynomial 61,[563, 613, 39],⟨areaIndex (2,5,9),false,(58977/100000)⟩⟩, .regular ⟨.polynomial 34,[22, 56, 638],⟨areaIndex (2,5,7),true,(19821/50000)⟩⟩,
   .regular ⟨.polynomial 63,[650, 28, 640],⟨areaIndex (3,4,9),true,(28321/100000)⟩⟩, .regular ⟨.polynomial 64,[23, 569, 638],⟨areaIndex (3,8,9),false,(53637/100000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(53637/100000)⟩, ⟨areaIndex (3,4,9),true,(28321/100000)⟩, ⟨areaIndex (2,5,7),true,(19821/50000)⟩,
   ⟨areaIndex (2,5,9),false,(58977/100000)⟩, ⟨areaIndex (1,5,7),true,(110543/250000)⟩, ⟨areaIndex (1,4,5),true,(184813/500000)⟩,
   ⟨areaIndex (1,3,4),true,(339041/1000000)⟩, ⟨areaIndex (0,5,7),true,(7129/20000)⟩, ⟨areaIndex (0,4,5),true,(307267/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(454099/1000000)⟩, ⟨areaIndex (0,2,3),true,(151/320)⟩, ⟨areaIndex (0,1,3),true,(443173/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 35,[23, 20, 639],⟨areaIndex (4,5,9),true,(363631/1000000)⟩⟩, .regular ⟨.polynomial 37,[2],⟨areaIndex (4,5,9),false,(596927/1000000)⟩⟩,
   .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [18, 67] ⟨areaIndex (0,1,9),true,(114549/1000000)⟩, .regular ⟨.polynomial 39,[37],⟨areaIndex (1,2,5),true,(3513/25000)⟩⟩,
   .regular ⟨.polynomial 40,[12],⟨areaIndex (0,2,5),true,(307267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,9, true⟩,[643, 670, 680, 21, 2, 635],⟨areaIndex (0,7,9),false,(113459/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[644, 671, 681, 22, 14, 11, 659],⟨areaIndex (4,5,7),true,(78451/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[645, 672, 682, 23, 35, 668, 577],⟨areaIndex (5,7,9),false,(102497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,8, false⟩,[638, 38, 21, 683, 681, 54, 28],⟨areaIndex (4,7,8),true,(57201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[638, 32, 36, 682, 20, 15, 675],⟨areaIndex (1,3,8),true,(419447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[639, 33, 37, 683, 26, 29, 14],⟨areaIndex (1,7,8),true,(21441/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[640, 34, 38, 684, 62, 29, 13],⟨areaIndex (2,7,8),true,(11889/62500)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(11889/62500)⟩, ⟨areaIndex (1,7,8),true,(21441/100000)⟩, ⟨areaIndex (1,3,8),true,(419447/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(57201/500000)⟩, ⟨areaIndex (5,7,9),false,(102497/200000)⟩, ⟨areaIndex (4,5,7),true,(78451/500000)⟩,
   ⟨areaIndex (0,7,9),false,(113459/200000)⟩, ⟨areaIndex (0,2,5),true,(307267/1000000)⟩, ⟨areaIndex (1,2,5),true,(3513/25000)⟩,
   ⟨areaIndex (0,1,9),true,(114549/1000000)⟩, ⟨areaIndex (4,5,9),false,(596927/1000000)⟩, ⟨areaIndex (4,5,9),true,(363631/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[641, 35, 39, 685, 687, 664, 41],⟨areaIndex (3,7,8),true,(52129/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[642, 36, 40, 686, 22, 14, 56],⟨areaIndex (3,8,9),true,(375591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[643, 37, 41, 687, 27, 656, 49],⟨areaIndex (7,8,9),true,(159121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[638, 44, 19, 680, 49, 675],⟨areaIndex (2,3,7),true,(93981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[639, 45, 20, 681, 47, 59],⟨areaIndex (3,7,9),true,(1519/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[640, 41, 43, 7, 685, 675, 39],⟨areaIndex (2,8,9),true,(52967/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[68, 5, 6, 2, 686, 640, 65],⟨areaIndex (1,7,9),false,(140689/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[589, 54, 2, 48, 29, 14, 697],⟨areaIndex (0,2,7),true,(285493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[590, 55, 3, 49, 54, 16, 688],⟨areaIndex (1,2,7),true,(119693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[591, 660, 7, 45, 644, 52],⟨areaIndex (1,3,8),false,(637431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[592, 661, 8, 46, 688, 683],⟨areaIndex (1,5,8),true,(134981/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[593, 662, 9, 47, 590, 681],⟨areaIndex (2,3,8),false,(599407/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(599407/1000000)⟩, ⟨areaIndex (1,5,8),true,(134981/1000000)⟩, ⟨areaIndex (1,3,8),false,(637431/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(119693/1000000)⟩, ⟨areaIndex (0,2,7),true,(285493/1000000)⟩, ⟨areaIndex (1,7,9),false,(140689/250000)⟩,
   ⟨areaIndex (2,8,9),true,(52967/500000)⟩, ⟨areaIndex (3,7,9),true,(1519/15625)⟩, ⟨areaIndex (2,3,7),true,(93981/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(159121/1000000)⟩, ⟨areaIndex (3,8,9),true,(375591/1000000)⟩, ⟨areaIndex (3,7,8),true,(52129/500000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[24, 9, 7, 11, 48, 67],⟨areaIndex (3,5,7),true,(33091/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[17, 10, 664, 666, 32, 53],⟨areaIndex (0,5,8),true,(29991/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,9, true⟩,[18, 11, 665, 667, 646, 7],⟨areaIndex (1,8,9),false,(687397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[19, 12, 666, 668, 680, 679, 28],⟨areaIndex (3,4,8),true,(127517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[20, 13, 667, 669, 3, 71],⟨areaIndex (3,5,8),true,(39449/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[21, 14, 668, 670, 22, 28],⟨areaIndex (4,5,8),true,(4723/50000)⟩⟩,
   .regular ⟨.polynomial 43,[17, 671],⟨areaIndex (3,5,9),true,(176027/250000)⟩⟩, .regular ⟨.polynomial 66,[11, 706, 15],⟨areaIndex (0,2,3),true,(236237/500000)⟩⟩,
   .regular ⟨.polynomial 44,[47, 6, 3],⟨areaIndex (0,3,5),true,(488203/1000000)⟩⟩, .regular ⟨.polynomial 73,[708, 46, 16],⟨areaIndex (0,3,9),true,(90821/200000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 48, 675],⟨areaIndex (0,5,7),true,(89137/250000)⟩⟩, .regular ⟨.polynomial 80,[12, 24, 676],⟨areaIndex (1,5,7),true,(442391/1000000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(442391/1000000)⟩, ⟨areaIndex (0,5,7),true,(89137/250000)⟩, ⟨areaIndex (0,3,9),true,(90821/200000)⟩,
   ⟨areaIndex (0,3,5),true,(488203/1000000)⟩, ⟨areaIndex (0,2,3),true,(236237/500000)⟩, ⟨areaIndex (3,5,9),true,(176027/250000)⟩,
   ⟨areaIndex (4,5,8),true,(4723/50000)⟩, ⟨areaIndex (3,5,8),true,(39449/250000)⟩, ⟨areaIndex (3,4,8),true,(127517/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(687397/1000000)⟩, ⟨areaIndex (0,5,8),true,(29991/250000)⟩, ⟨areaIndex (3,5,7),true,(33091/200000)⟩] ++ state52

theorem steps53_checked : replay facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 68,[688, 19, 678],⟨areaIndex (3,4,9),true,(17701/62500)⟩⟩, .regular ⟨.polynomial 45,[607, 8, 676],⟨areaIndex (3,8,9),false,(536341/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[8, 58, 677],⟨areaIndex (4,5,9),true,(36369/100000)⟩⟩, .regular ⟨.polynomial 46,[680, 678, 24],⟨areaIndex (5,7,9),true,(345121/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[36, 698, 708, 700, 43],⟨areaIndex (1,2,3),true,(70263/500000)⟩⟩, .regular ⟨.polynomial 75,[8, 4, 7, 694, 611],⟨areaIndex (0,3,4),true,(22931/100000)⟩⟩,
   .regular ⟨.polynomial 69,[1, 17, 707, 702, 665],⟨areaIndex (2,3,7),true,(2937/31250)⟩⟩, .regular ⟨.polynomial 47,[2, 12, 709, 701, 610],⟨areaIndex (1,3,9),true,(186059/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[709, 13, 0, 19, 667],⟨areaIndex (3,7,9),true,(48611/500000)⟩⟩, .regular ⟨.polynomial 49,[16, 0, 14, 32, 7],⟨areaIndex (3,5,7),true,(165473/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[41, 15, 13, 68, 613],⟨areaIndex (0,5,9),true,(152513/500000)⟩⟩, .regular ⟨.polynomial 53,[12, 686, 0, 688, 39],⟨areaIndex (0,5,8),true,(60027/500000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(60027/500000)⟩, ⟨areaIndex (0,5,9),true,(152513/500000)⟩, ⟨areaIndex (3,5,7),true,(165473/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(48611/500000)⟩, ⟨areaIndex (1,3,9),true,(186059/1000000)⟩, ⟨areaIndex (2,3,7),true,(2937/31250)⟩,
   ⟨areaIndex (0,3,4),true,(22931/100000)⟩, ⟨areaIndex (1,2,3),true,(70263/500000)⟩, ⟨areaIndex (5,7,9),true,(345121/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(36369/100000)⟩, ⟨areaIndex (3,8,9),false,(536341/1000000)⟩, ⟨areaIndex (3,4,9),true,(17701/62500)⟩] ++ state53

theorem steps54_checked : replay facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 10,[714, 687, 709, 19, 618],⟨areaIndex (1,5,8),true,(13499/100000)⟩⟩, .regular ⟨.polynomial 12,[709, 688, 71, 20, 619],⟨areaIndex (2,5,8),true,(113453/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[4, 689, 19, 691, 42],⟨areaIndex (3,5,8),true,(157801/1000000)⟩⟩, .regular ⟨.polynomial 76,[44, 690, 12, 692, 43],⟨areaIndex (4,5,8),true,(94471/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[720, 21, 713, 710, 674],⟨areaIndex (2,5,9),true,(24707/200000)⟩⟩, .regular ⟨.polynomial 78,[706, 66, 14, 728, 16, 18, 623],⟨areaIndex (0,4,7),true,(50609/250000)⟩⟩,
   .regular ⟨.polynomial 81,[23, 33, 1, 719, 712, 18, 621],⟨areaIndex (1,7,9),true,(30189/200000)⟩⟩, .regular ⟨.polynomial 21,[728, 24, 67, 708, 727, 4, 686],⟨areaIndex (4,8,9),true,(176307/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[722, 698, 717, 708, 12, 49, 626],⟨areaIndex (1,4,7),true,(19133/125000)⟩⟩, .regular ⟨.polynomial 55,[717, 699, 4, 709, 715, 50, 627],⟨areaIndex (2,4,7),true,(60911/500000)⟩⟩,
   .regular ⟨.polynomial 23,[69, 6, 724, 731, 742, 30, 689],⟨areaIndex (1,4,8),true,(3509/25000)⟩⟩, .regular ⟨.polynomial 56,[70, 19, 724, 12, 734, 720, 629],⟨areaIndex (0,1,7),true,(64409/250000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(64409/250000)⟩, ⟨areaIndex (1,4,8),true,(3509/25000)⟩, ⟨areaIndex (2,4,7),true,(60911/500000)⟩,
   ⟨areaIndex (1,4,7),true,(19133/125000)⟩, ⟨areaIndex (4,8,9),true,(176307/1000000)⟩, ⟨areaIndex (1,7,9),true,(30189/200000)⟩,
   ⟨areaIndex (0,4,7),true,(50609/250000)⟩, ⟨areaIndex (2,5,9),true,(24707/200000)⟩, ⟨areaIndex (4,5,8),true,(94471/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(157801/1000000)⟩, ⟨areaIndex (2,5,8),true,(113453/1000000)⟩, ⟨areaIndex (1,5,8),true,(13499/100000)⟩] ++ state54

theorem steps55_checked : replay facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 57,[18, 699, 32, 13, 733, 29, 58],⟨areaIndex (0,3,8),true,(42117/200000)⟩⟩, .regular ⟨.polynomial 79,[7, 700, 52, 14, 734, 21, 59],⟨areaIndex (0,7,8),true,(71883/500000)⟩⟩,
   .regular ⟨.polynomial 27,[30, 22, 29, 188, 57, 17, 629],⟨areaIndex (0,7,9),true,(264317/1000000)⟩⟩, .regular ⟨.polynomial 71,[31, 702, 30, 45, 58, 49, 630],⟨areaIndex (0,8,9),true,(46541/200000)⟩⟩,
   .regular ⟨.polynomial 28,[4, 739, 729],⟨areaIndex (0,1,3),true,(110909/250000)⟩⟩, .regular ⟨.polynomial 72,[45, 740, 22],⟨areaIndex (0,2,3),true,(472477/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 18, 15],⟨areaIndex (0,3,5),true,(12211/25000)⟩⟩, .regular ⟨.polynomial 30,[742, 4, 22],⟨areaIndex (0,3,9),true,(454539/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[741, 20, 16],⟨areaIndex (0,4,5),true,(12301/40000)⟩⟩, .regular ⟨.polynomial 60,[21, 7, 710],⟨areaIndex (0,5,7),true,(17841/50000)⟩⟩,
   .regular ⟨.polynomial 77,[735, 13, 722],⟨areaIndex (1,3,4),true,(42383/125000)⟩⟩, .regular ⟨.polynomial 31,[12, 22, 19],⟨areaIndex (1,4,5),true,(369821/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(369821/1000000)⟩, ⟨areaIndex (1,3,4),true,(42383/125000)⟩, ⟨areaIndex (0,5,7),true,(17841/50000)⟩,
   ⟨areaIndex (0,4,5),true,(12301/40000)⟩, ⟨areaIndex (0,3,9),true,(454539/1000000)⟩, ⟨areaIndex (0,3,5),true,(12211/25000)⟩,
   ⟨areaIndex (0,2,3),true,(472477/1000000)⟩, ⟨areaIndex (0,1,3),true,(110909/250000)⟩, ⟨areaIndex (0,8,9),true,(46541/200000)⟩,
   ⟨areaIndex (0,7,9),true,(264317/1000000)⟩, ⟨areaIndex (0,7,8),true,(71883/500000)⟩, ⟨areaIndex (0,3,8),true,(42117/200000)⟩] ++ state55

theorem steps56_checked : replay facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 32,[23, 61, 713],⟨areaIndex (1,5,7),true,(553/1250)⟩⟩, .regular ⟨.polynomial 34,[23, 61, 714],⟨areaIndex (2,5,7),true,(396677/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[726, 29, 716],⟨areaIndex (3,4,9),true,(141611/500000)⟩⟩, .regular ⟨.polynomial 64,[24, 645, 714],⟨areaIndex (3,8,9),false,(33521/62500)⟩⟩,
   .regular ⟨.polynomial 35,[24, 20, 715],⟨areaIndex (4,5,9),true,(181889/500000)⟩⟩, .regular ⟨.polynomial 82,[12],⟨areaIndex (0,3,4),false,(139091/250000)⟩⟩,
   .regular ⟨.polynomial 37,[1],⟨areaIndex (3,4,9),false,(516359/1000000)⟩⟩, .regular ⟨.polynomial 37,[4],⟨areaIndex (4,5,9),false,(119383/200000)⟩⟩,
   .regular ⟨.polynomial 38,[49],⟨areaIndex (3,4,5),false,(176029/1000000)⟩⟩, .support 65 ⟨areaIndex (0,1,7), areaIndex (0,7,9), areaIndex (0,1,9), (1023/1000)⟩ [21, 75] ⟨areaIndex (0,1,9),true,(57383/500000)⟩,
   .regular ⟨.polynomial 39,[41],⟨areaIndex (1,2,5),true,(70263/500000)⟩⟩, .regular ⟨.polynomial 40,[14],⟨areaIndex (0,2,5),true,(12301/40000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(12301/40000)⟩, ⟨areaIndex (1,2,5),true,(70263/500000)⟩, ⟨areaIndex (0,1,9),true,(57383/500000)⟩,
   ⟨areaIndex (3,4,5),false,(176029/1000000)⟩, ⟨areaIndex (4,5,9),false,(119383/200000)⟩, ⟨areaIndex (3,4,9),false,(516359/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(139091/250000)⟩, ⟨areaIndex (4,5,9),true,(181889/500000)⟩, ⟨areaIndex (3,8,9),false,(33521/62500)⟩,
   ⟨areaIndex (3,4,9),true,(141611/500000)⟩, ⟨areaIndex (2,5,7),true,(396677/1000000)⟩, ⟨areaIndex (1,5,7),true,(553/1250)⟩] ++ state56

theorem steps57_checked : replay facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[722, 749, 759, 24, 0, 1, 651],⟨areaIndex (2,5,7),false,(306269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[723, 750, 760, 25, 16, 13, 738],⟨areaIndex (4,5,7),true,(156961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,5,9, true⟩,[724, 751, 761, 26, 39, 747, 656],⟨areaIndex (5,7,9),false,(512433/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[716, 35, 39, 760, 22, 16, 753],⟨areaIndex (1,3,8),true,(104887/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[717, 36, 40, 761, 28, 31, 15],⟨areaIndex (1,7,8),true,(214547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,7, false⟩,[718, 37, 41, 762, 69, 31, 15],⟨areaIndex (2,7,8),true,(38077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[719, 38, 42, 763, 765, 742, 44],⟨areaIndex (3,7,8),true,(13033/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[720, 39, 43, 764, 23, 16, 60],⟨areaIndex (3,8,9),true,(37569/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, true⟩,[721, 40, 44, 765, 29, 734, 52],⟨areaIndex (7,8,9),true,(159237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[716, 47, 20, 758, 52, 753],⟨areaIndex (2,3,7),true,(93987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,3,9, true⟩,[717, 48, 21, 759, 50, 63],⟨areaIndex (3,7,9),true,(3889/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, false⟩,[73, 4, 6, 760, 732, 17, 768],⟨areaIndex (0,4,7),false,(477393/1000000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(477393/1000000)⟩, ⟨areaIndex (3,7,9),true,(3889/40000)⟩, ⟨areaIndex (2,3,7),true,(93987/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(159237/1000000)⟩, ⟨areaIndex (3,8,9),true,(37569/100000)⟩, ⟨areaIndex (3,7,8),true,(13033/125000)⟩,
   ⟨areaIndex (2,7,8),true,(38077/200000)⟩, ⟨areaIndex (1,7,8),true,(214547/1000000)⟩, ⟨areaIndex (1,3,8),true,(104887/250000)⟩,
   ⟨areaIndex (5,7,9),false,(512433/1000000)⟩, ⟨areaIndex (4,5,7),true,(156961/1000000)⟩, ⟨areaIndex (2,5,7),false,(306269/500000)⟩] ++ state57

theorem steps58_checked : replay facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,9, true⟩,[72, 5, 6, 2, 764, 718, 69],⟨areaIndex (1,7,9),false,(562723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,2,5, false⟩,[12, 738, 7, 47, 12],⟨areaIndex (2,5,8),false,(329153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,4, true⟩,[668, 58, 3, 52, 17, 19],⟨areaIndex (3,4,7),false,(9917/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,1, false⟩,[669, 738, 7, 48, 34, 783, 17],⟨areaIndex (0,1,8),true,(138791/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[670, 739, 8, 49, 723, 56],⟨areaIndex (1,3,8),false,(318689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[671, 740, 9, 50, 668, 759],⟨areaIndex (2,3,8),false,(149841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[672, 741, 10, 51, 762, 49],⟨areaIndex (2,5,8),true,(56727/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,4, true⟩,[673, 742, 11, 52, 22, 24],⟨areaIndex (3,4,8),false,(292917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,3,5, true⟩,[674, 743, 12, 53, 674],⟨areaIndex (3,5,8),false,(318447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,4,5, true⟩,[675, 744, 13, 54, 24, 25],⟨areaIndex (4,5,8),false,(16393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,8,9), 7,1,3, true⟩,[30, 13, 11, 15, 5, 62],⟨areaIndex (1,3,7),false,(144033/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,8,9), 7,2,3, true⟩,[31, 14, 12, 16, 5, 765],⟨areaIndex (2,3,7),false,(286819/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (2,3,7),false,(286819/1000000)⟩, ⟨areaIndex (1,3,7),false,(144033/500000)⟩, ⟨areaIndex (4,5,8),false,(16393/62500)⟩,
   ⟨areaIndex (3,5,8),false,(318447/1000000)⟩, ⟨areaIndex (3,4,8),false,(292917/1000000)⟩, ⟨areaIndex (2,5,8),true,(56727/500000)⟩,
   ⟨areaIndex (2,3,8),false,(149841/250000)⟩, ⟨areaIndex (1,3,8),false,(318689/500000)⟩, ⟨areaIndex (0,1,8),true,(138791/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(9917/40000)⟩, ⟨areaIndex (2,5,8),false,(329153/1000000)⟩, ⟨areaIndex (1,7,9),false,(562723/1000000)⟩] ++ state58

theorem steps59_checked : replay facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(3,8,9), 7,3,5, false⟩,[32, 15, 13, 17, 57, 77],⟨areaIndex (3,5,7),true,(41371/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,0,5, true⟩,[22, 16, 748, 750, 39, 62],⟨areaIndex (0,5,8),true,(30029/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,1,4, true⟩,[23, 17, 749, 751, 731, 53, 773],⟨areaIndex (1,4,8),false,(185869/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,2,7, true⟩,[24, 18, 750, 752, 26, 237],⟨areaIndex (2,7,8),false,(93201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,3,4, false⟩,[25, 19, 751, 753, 765, 764, 37],⟨areaIndex (3,4,8),true,(63761/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,3,5, false⟩,[26, 20, 752, 754, 4, 82],⟨areaIndex (3,5,8),true,(157819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,4,5, false⟩,[27, 21, 753, 755, 28, 37],⟨areaIndex (4,5,8),true,(94507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,7), 8,4,9, false⟩,[28, 22, 754, 756, 35, 757],⟨areaIndex (4,8,9),false,(90843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,7), 8,7,9, false⟩,[29, 23, 755, 757, 29],⟨areaIndex (7,8,9),false,(326433/1000000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(326433/1000000)⟩, ⟨areaIndex (4,8,9),false,(90843/250000)⟩, ⟨areaIndex (4,5,8),true,(94507/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(157819/1000000)⟩, ⟨areaIndex (3,4,8),true,(63761/500000)⟩, ⟨areaIndex (2,7,8),false,(93201/250000)⟩,
   ⟨areaIndex (1,4,8),false,(185869/500000)⟩, ⟨areaIndex (0,5,8),true,(30029/250000)⟩, ⟨areaIndex (3,5,7),true,(41371/250000)⟩] ++ state59

theorem steps60_checked : replay facts clauses state59 steps60 = some state60 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(110909/250000)⟩, ⟨areaIndex (0,1,3),false,(35721115007/50000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),false,(421373509983/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(64409/250000)⟩, ⟨areaIndex (0,1,7),false,(528423/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(138791/1000000)⟩, ⟨areaIndex (0,1,8),false,(397970406819/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(472477/1000000)⟩,
   ⟨areaIndex (0,2,3),false,(43162371921/50000000000)⟩, ⟨areaIndex (0,2,4),true,(4158975457/10000000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩,
   ⟨areaIndex (0,2,5),true,(12301/40000)⟩, ⟨areaIndex (0,3,4),true,(22931/100000)⟩, ⟨areaIndex (0,3,5),true,(12211/25000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(42117/200000)⟩,
   ⟨areaIndex (0,3,9),true,(454539/1000000)⟩, ⟨areaIndex (0,4,5),true,(12301/40000)⟩, ⟨areaIndex (0,4,7),true,(50609/250000)⟩,
   ⟨areaIndex (0,4,7),false,(477393/1000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(215726782703/500000000000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),true,(30029/250000)⟩, ⟨areaIndex (0,5,9),true,(152513/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,8,9),true,(46541/200000)⟩, ⟨areaIndex (1,2,3),true,(70263/500000)⟩,
   ⟨areaIndex (1,2,5),true,(70263/500000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(42383/125000)⟩, ⟨areaIndex (1,3,4),false,(721263601619/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(750647/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,7),false,(144033/500000)⟩,
   ⟨areaIndex (1,3,8),true,(104887/250000)⟩, ⟨areaIndex (1,3,8),false,(318689/500000)⟩, ⟨areaIndex (1,3,9),true,(186059/1000000)⟩,
   ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,4,5),false,(135963/200000)⟩, ⟨areaIndex (1,4,8),true,(3509/25000)⟩,
   ⟨areaIndex (1,4,8),false,(185869/500000)⟩, ⟨areaIndex (1,4,9),true,(5775706191/31250000000)⟩, ⟨areaIndex (1,5,7),true,(553/1250)⟩,
   ⟨areaIndex (1,5,7),false,(360137/500000)⟩, ⟨areaIndex (1,5,9),true,(14435365809/62500000000)⟩, ⟨areaIndex (1,7,9),true,(30189/200000)⟩,
   ⟨areaIndex (1,7,9),false,(562723/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),false,(286819/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(149841/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(396677/1000000)⟩, ⟨areaIndex (2,5,7),false,(306269/500000)⟩, ⟨areaIndex (2,5,8),true,(56727/500000)⟩,
   ⟨areaIndex (2,5,8),false,(329153/1000000)⟩, ⟨areaIndex (2,7,8),true,(38077/200000)⟩, ⟨areaIndex (2,7,8),false,(93201/250000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),false,(9917/40000)⟩, ⟨areaIndex (3,4,8),true,(63761/500000)⟩,
   ⟨areaIndex (3,4,8),false,(292917/1000000)⟩, ⟨areaIndex (3,4,9),true,(141611/500000)⟩, ⟨areaIndex (3,5,8),true,(157819/1000000)⟩,
   ⟨areaIndex (3,5,8),false,(318447/1000000)⟩, ⟨areaIndex (3,5,9),true,(176027/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(94507/1000000)⟩, ⟨areaIndex (4,5,8),false,(16393/62500)⟩, ⟨areaIndex (4,5,9),true,(181889/500000)⟩,
   ⟨areaIndex (4,5,9),false,(119383/200000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(176307/1000000)⟩,
   ⟨areaIndex (4,8,9),false,(90843/250000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(345121/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(512433/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(159237/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(326433/1000000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb57 := replay_sound hs hx hr hb56 steps56_checked
  have hb58 := replay_sound hs hx hr hb57 steps57_checked
  have hb59 := replay_sound hs hx hr hb58 steps58_checked
  have hb60 := replay_sound hs hx hr hb59 steps59_checked
  have hb61 := replay_sound hs hx hr hb60 steps60_checked
  have hsub : exported.all (state60.contains) = true := by decide +kernel
  intro e he
  exact hb61 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.SEHA.RmpppmmmStage1
