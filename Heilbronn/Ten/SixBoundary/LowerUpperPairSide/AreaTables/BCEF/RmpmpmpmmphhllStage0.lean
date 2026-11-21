module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhllStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(358691/1000000)), ((21139/200000),(201211/500000)), ((519591/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((606061/1000000),(1606061/2000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(32847/62500)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true, Bracket.fact (4,7,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (5,8,9) false,
   Bracket.fact (2,6,7) false, Bracket.fact (2,6,8) false, Bracket.fact (4,6,8) true,
   Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true, Bracket.fact (6,8,9) false,
   Bracket.fact (0,2,6) true, Bracket.fact (1,5,6) false, Bracket.fact (0,3,6) false,
   Bracket.fact (0,6,9) true, Bracket.fact (1,6,8) false, Bracket.fact (0,4,6) false,
   Bracket.fact (0,6,8) true, Bracket.fact (0,6,7) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (4,6,7) true,
   Bracket.fact (6,7,8) true, Bracket.fact (6,7,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(70292596961/200000000000)⟩, ⟨areaIndex (2,3,4),false,(148862313/250000000)⟩, ⟨areaIndex (1,5,7),false,(227774216663/400000000000)⟩,
   ⟨areaIndex (1,2,8),false,(63237098587/100000000000)⟩, ⟨areaIndex (1,2,7),false,(12742698027/31250000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,8,9),false,(173793/250000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(273267/400000)⟩, ⟨areaIndex (0,2,9),false,(476179648367/1000000000000)⟩, ⟨areaIndex (0,2,8),false,(11369298617/15625000000)⟩,
   ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(842067603293/1000000000000)⟩, ⟨areaIndex (0,1,8),false,(63621950271/125000000000)⟩,
   ⟨areaIndex (0,1,7),false,(41824913459/125000000000)⟩, ⟨areaIndex (0,1,3),false,(289671302199/500000000000)⟩, ⟨areaIndex (6,8,9),true,(279/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(208868911751/500000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,6,8),true,(93/1000)⟩,
   ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13983543533/50000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,6,9),true,(93/1000)⟩, ⟨areaIndex (0,6,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(279/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (70292596961/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (148862313/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false false
      [((1),[1, 9]), ((1),[5, 8]), ((-1),[1, 5])] (227774216663/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (63237098587/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,7) true false
      [((1),[2, 9]), ((-1),[1, 9])] (12742698027/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (173793/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (273267/400000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (476179648367/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (11369298617/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (842067603293/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (63621950271/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true false
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (41824913459/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (289671302199/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (208868911751/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13983543533/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [6, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,8)]), ((-1),[(0,6,7)]), ((-1),[(6,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 8 0 6 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,8) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,2,8) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (0,3,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,2,6,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨1,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨1,0,4,5,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨6,0,3,7,8⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨6,1,3,7,8⟩

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨7,0,1,3,4⟩

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨7,0,1,3,8⟩

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨8,0,4,6,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨8,1,4,6,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 0 2 1 3 7 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 0 3 1 6 7 8

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 1 3 0 2 4 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 0 2 6 9

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 1 3 0 2 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 1 3 0 6 7 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 1 7 0 2 3 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 8 0 2 4 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 1 8 0 2 6 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 8 0 1 3 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 8 0 2 6 9

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 6 7 0 2 3 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 6 8 0 1 3 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .affine (0,1,3,7)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (0,3,6,7)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (0,3,6,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 44],⟨areaIndex (6,7,8),false,(63893/500000)⟩⟩, .regular ⟨.polynomial 1,[15, 56, 36],⟨areaIndex (0,6,8),false,(10093/31250)⟩⟩,
   .regular ⟨.polynomial 2,[14, 50, 31],⟨areaIndex (0,4,7),false,(242697/500000)⟩⟩, .regular ⟨.polynomial 3,[14, 51, 30],⟨areaIndex (0,7,8),false,(88909/250000)⟩⟩,
   .regular ⟨.polynomial 4,[13, 49, 27],⟨areaIndex (0,5,8),false,(31073/62500)⟩⟩, .regular ⟨.polynomial 5,[18, 1, 53, 50, 52],⟨areaIndex (0,3,7),false,(3153/8000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 48, 53, 49, 4],⟨areaIndex (0,2,9),true,(70043/250000)⟩⟩, .regular ⟨.polynomial 6,[56, 49, 54, 50, 17],⟨areaIndex (0,6,8),true,(190031/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[65, 47, 62, 49, 24],⟨areaIndex (1,4,7),true,(47277/250000)⟩⟩, .regular ⟨.polynomial 8,[65, 48, 63, 49, 11],⟨areaIndex (0,1,3),true,(17761/50000)⟩⟩,
   .regular ⟨.polynomial 9,[66, 1, 64, 47, 12],⟨areaIndex (0,1,4),true,(20989/125000)⟩⟩, .regular ⟨.polynomial 10,[63, 40, 59, 44, 23],⟨areaIndex (2,3,7),true,(10379/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(10379/62500)⟩, ⟨areaIndex (0,1,4),true,(20989/125000)⟩, ⟨areaIndex (0,1,3),true,(17761/50000)⟩,
   ⟨areaIndex (1,4,7),true,(47277/250000)⟩, ⟨areaIndex (0,6,8),true,(190031/1000000)⟩, ⟨areaIndex (0,2,9),true,(70043/250000)⟩,
   ⟨areaIndex (0,3,7),false,(3153/8000)⟩, ⟨areaIndex (0,5,8),false,(31073/62500)⟩, ⟨areaIndex (0,7,8),false,(88909/250000)⟩,
   ⟨areaIndex (0,4,7),false,(242697/500000)⟩, ⟨areaIndex (0,6,8),false,(10093/31250)⟩, ⟨areaIndex (6,7,8),false,(63893/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[63, 43, 5, 45, 25],⟨areaIndex (2,4,9),true,(6779/40000)⟩⟩, .regular ⟨.polynomial 12,[63, 41, 60, 43, 25],⟨areaIndex (2,5,8),true,(46049/125000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 42, 61, 43, 26],⟨areaIndex (2,7,8),true,(105539/1000000)⟩⟩, .regular ⟨.polynomial 14,[5, 38, 60, 55, 24],⟨areaIndex (1,3,8),true,(14283/100000)⟩⟩,
   .regular ⟨.polynomial 15,[68, 39, 61, 48, 25],⟨areaIndex (2,3,8),true,(188949/1000000)⟩⟩, .regular ⟨.polynomial 16,[0, 41, 48, 42, 18],⟨areaIndex (3,8,9),true,(103057/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15, 23, 7, 47, 69],⟨areaIndex (1,4,7),false,(520163/1000000)⟩⟩, .regular ⟨.polynomial 18,[70, 44, 65, 47, 20],⟨areaIndex (0,4,8),true,(151967/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 38, 0, 7, 28],⟨areaIndex (2,4,8),true,(102593/1000000)⟩⟩, .regular ⟨.polynomial 20,[65, 42, 13, 43, 20],⟨areaIndex (0,3,6),true,(6437/31250)⟩⟩,
   .regular ⟨.polynomial 21,[58, 43, 57, 44, 21],⟨areaIndex (1,3,6),true,(67683/500000)⟩⟩, .regular ⟨.polynomial 22,[77, 11, 71, 62, 17],⟨areaIndex (1,2,7),true,(18339/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(18339/100000)⟩, ⟨areaIndex (1,3,6),true,(67683/500000)⟩, ⟨areaIndex (0,3,6),true,(6437/31250)⟩,
   ⟨areaIndex (2,4,8),true,(102593/1000000)⟩, ⟨areaIndex (0,4,8),true,(151967/1000000)⟩, ⟨areaIndex (1,4,7),false,(520163/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(103057/1000000)⟩, ⟨areaIndex (2,3,8),true,(188949/1000000)⟩, ⟨areaIndex (1,3,8),true,(14283/100000)⟩,
   ⟨areaIndex (2,7,8),true,(105539/1000000)⟩, ⟨areaIndex (2,5,8),true,(46049/125000)⟩, ⟨areaIndex (2,4,9),true,(6779/40000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[78, 53, 72, 15, 28],⟨areaIndex (0,4,7),true,(96511/500000)⟩⟩, .regular ⟨.polynomial 24,[79, 10, 73, 59, 29],⟨areaIndex (0,7,8),true,(135843/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[80, 52, 1, 65, 7],⟨areaIndex (0,3,7),true,(184157/1000000)⟩⟩, .regular ⟨.polynomial 26,[81, 47, 1, 66, 21],⟨areaIndex (1,7,8),true,(3059/31250)⟩⟩,
   .regular ⟨.polynomial 27,[75, 53, 73, 7, 28],⟨areaIndex (0,4,8),true,(42157/200000)⟩⟩, .regular ⟨.polynomial 28,[76, 52, 74, 15, 24],⟨areaIndex (2,3,8),true,(19873/100000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 47, 22, 48, 37],⟨areaIndex (4,6,8),true,(55009/500000)⟩⟩, .regular ⟨.polynomial 30,[66, 50, 3, 0, 30],⟨areaIndex (1,4,8),true,(3799/25000)⟩⟩,
   .regular ⟨.polynomial 31,[71, 79, 52, 90, 16, 80, 45],⟨areaIndex (1,7,8),true,(134241/1000000)⟩⟩, .regular ⟨.polynomial 32,[69, 78, 0, 11, 68, 6, 32],⟨areaIndex (0,1,3),true,(209049/500000)⟩⟩,
   .regular ⟨.polynomial 33,[85, 73, 63, 0, 82, 75, 31],⟨areaIndex (1,2,3),true,(205971/500000)⟩⟩, .regular ⟨.polynomial 34,[84, 73, 78, 0, 28, 12, 51],⟨areaIndex (2,6,9),true,(88189/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,6,9),true,(88189/500000)⟩, ⟨areaIndex (1,2,3),true,(205971/500000)⟩, ⟨areaIndex (0,1,3),true,(209049/500000)⟩,
   ⟨areaIndex (1,7,8),true,(134241/1000000)⟩, ⟨areaIndex (1,4,8),true,(3799/25000)⟩, ⟨areaIndex (4,6,8),true,(55009/500000)⟩,
   ⟨areaIndex (2,3,8),true,(19873/100000)⟩, ⟨areaIndex (0,4,8),true,(42157/200000)⟩, ⟨areaIndex (1,7,8),true,(3059/31250)⟩,
   ⟨areaIndex (0,3,7),true,(184157/1000000)⟩, ⟨areaIndex (0,7,8),true,(135843/1000000)⟩, ⟨areaIndex (0,4,7),true,(96511/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[84, 20, 21, 2, 83, 75, 42],⟨areaIndex (0,7,8),true,(214001/1000000)⟩⟩, .regular ⟨.polynomial 36,[81, 21, 0, 14, 29, 76, 36],⟨areaIndex (0,1,3),true,(29309/62500)⟩⟩,
   .regular ⟨.polynomial 37,[8, 92, 83, 14, 85, 77, 51],⟨areaIndex (1,7,8),true,(32549/200000)⟩⟩, .regular ⟨.polynomial 38,[90, 0, 68, 92, 87, 7, 36],⟨areaIndex (1,2,8),true,(23343/62500)⟩⟩,
   .regular ⟨.polynomial 39,[89, 1, 84, 0, 88, 75, 54],⟨areaIndex (2,6,7),true,(148959/1000000)⟩⟩, .regular ⟨.polynomial 40,[3, 26, 80, 88, 95, 11, 44],⟨areaIndex (0,3,7),true,(134003/500000)⟩⟩,
   .regular ⟨.polynomial 41,[91, 24, 6, 87, 85, 12, 52],⟨areaIndex (3,6,8),true,(93387/1000000)⟩⟩, .regular ⟨.polynomial 42,[56, 42, 13, 87, 88, 2, 90],⟨areaIndex (3,6,7),false,(54229/500000)⟩⟩,
   .regular ⟨.polynomial 43,[83, 36, 2, 79, 98, 1, 43],⟨areaIndex (0,1,3),true,(107449/200000)⟩⟩, .regular ⟨.polynomial 43,[61, 44, 3, 80, 99, 2, 84],⟨areaIndex (0,6,8),false,(1983/8000)⟩⟩,
   .regular ⟨.polynomial 43,[62, 45, 85, 38, 4, 81, 100],⟨areaIndex (3,6,8),false,(112669/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 62, 86],⟨areaIndex (0,3,7),true,(59129/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(59129/200000)⟩, ⟨areaIndex (3,6,8),false,(112669/1000000)⟩, ⟨areaIndex (0,6,8),false,(1983/8000)⟩,
   ⟨areaIndex (0,1,3),true,(107449/200000)⟩, ⟨areaIndex (3,6,7),false,(54229/500000)⟩, ⟨areaIndex (3,6,8),true,(93387/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(134003/500000)⟩, ⟨areaIndex (2,6,7),true,(148959/1000000)⟩, ⟨areaIndex (1,2,8),true,(23343/62500)⟩,
   ⟨areaIndex (1,7,8),true,(32549/200000)⟩, ⟨areaIndex (0,1,3),true,(29309/62500)⟩, ⟨areaIndex (0,7,8),true,(214001/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 45,[0, 92, 4],⟨areaIndex (0,3,6),true,(280187/1000000)⟩⟩, .regular ⟨.polynomial 46,[94, 3, 2],⟨areaIndex (0,3,6),false,(33443/125000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,6),false,(33443/125000)⟩, ⟨areaIndex (0,3,6),true,(280187/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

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
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (0,3,6)) (low := (280187/1000000))
    (high := (33443/125000)) hb5
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhllStage0
