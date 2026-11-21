module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLHm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(358691/1000000)), ((21139/200000),(201211/500000)), ((135501/250000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((1606061/2000000),(1)), ((21133/200000),(551277/1000000)), ((150401/1000000),(774649/1000000)), ((209057/500000),(74563/100000)), ((212863/1000000),(523401/1000000)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   Bracket.fact (0,4,6) false, Bracket.fact (1,3,6) true, Bracket.fact (1,6,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,3,8) true, Bracket.fact (1,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (2,6,8) false, Bracket.fact (3,5,6) true, Bracket.fact (4,6,8) true,
   Bracket.fact (4,6,9) true, Bracket.fact (1,7,9) false, Bracket.fact (5,6,8) true,
   Bracket.fact (5,6,9) true, Bracket.fact (4,7,9) true, Bracket.fact (2,4,6) true,
   Bracket.fact (5,8,9) false, Bracket.fact (6,8,9) false, Bracket.fact (2,6,7) false,
   Bracket.fact (5,6,7) true, Bracket.fact (0,2,6) true, Bracket.fact (0,3,6) false,
   Bracket.fact (1,6,8) false, Bracket.fact (0,6,8) true, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (3,6,8) false, Bracket.fact (6,7,8) true,
   Bracket.fact (4,6,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(719555960259/1000000000000)⟩, ⟨areaIndex (2,3,8),false,(70292596961/200000000000)⟩, ⟨areaIndex (2,3,5),false,(237398407/250000000)⟩,
   ⟨areaIndex (2,3,4),false,(593364843/1000000000)⟩, ⟨areaIndex (1,2,8),false,(63237098587/100000000000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,8,9),false,(173793/250000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,9),false,(476179648367/1000000000000)⟩,
   ⟨areaIndex (0,2,8),false,(11369298617/15625000000)⟩, ⟨areaIndex (0,2,4),false,(428696600697/500000000000)⟩, ⟨areaIndex (0,2,3),false,(842067603293/1000000000000)⟩,
   ⟨areaIndex (0,1,8),false,(63621950271/125000000000)⟩, ⟨areaIndex (0,1,7),false,(6674673959/20000000000)⟩, ⟨areaIndex (0,1,4),false,(501920372563/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(289671302199/500000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,6,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,9),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(279/1000)⟩,
   ⟨areaIndex (2,6,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,6,8),true,(93/1000)⟩, ⟨areaIndex (1,6,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(723765639871/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,6,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(185784565703/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(69806624129/400000000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (100991001513/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (95125324113/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (719555960259/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (70292596961/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (237398407/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (593364843/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (68918030451/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[1, 9]), ((-1),[0, 1]), ((1),[0, 8])] (6674673959/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (501920372563/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (723765639871/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (345982549/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (185784565703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true true
      [((-1),[4, 5]), ((1),[0, 4])] (69806624129/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 6

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,2,8) 6

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,6,7,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨8,0,2,3,5⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨8,2,3,5,6⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 2 1 3 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 2 1 3 4 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 2 1 3 6 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 3 2 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 3 2 4 6 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 2 5 7 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 6 0 2 3 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 3 5 1 4 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 3 7 0 1 2 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 3 8 2 5 6 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 4 8 2 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,1,3,6)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,3,4,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,2,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,3,4,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,6,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,4,6,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,6,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (3,5,7,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (3,5,8,9)

def clause36 : Clause := [(relation36.index facts false).getD []]

def terms37 : SignedPoly := [((1),[(0,3,4),(3,4,7)]), ((-105741/100000),[(0,3,4)]), ((-105741/100000),[(0,4,7)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 4 0 1 7 3 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((1),[(0,2,8),(0,2,9)]), ((-105741/100000),[(0,2,8)]), ((-105741/100000),[(0,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 2 9 3 8 0 6 7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms39 : SignedPoly := [((1),[(0,1,8),(0,1,7)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 8) (c := 3) (d := 7) (e := 1) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms40 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms41 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation45 : Relation := .fan (0,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,8) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,3,4) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,6,8) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,6) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,2,3,6,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 7 0 2 3 4

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 7 0 2 3 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 2 4 3 5 6 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 3 5 1 2 4 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (0,2,4,8)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (0,2,5,8)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (0,3,5,8)

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,7,9)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (1,2,7,8)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (2,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,4,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def terms65 : SignedPoly := [((1),[(0,3,5),(3,5,7)]), ((-105741/100000),[(0,3,5)]), ((-105741/100000),[(0,5,7)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := (pentagon_occupancy_of_signs S.domain hs 5 0 1 7 3 6 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).2
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation66 : Relation := .fan (3,4,7) 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (3,5,9) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 2 5 1 3 4 7

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .six 4 7 2 3 5 9

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨8,2,3,4,6⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,3,4,8)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (3,4,6,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,2,3) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,3,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[17, 68, 65],⟨areaIndex (2,3,6),false,(164017/250000)⟩⟩, .regular ⟨.polynomial 1,[16, 69, 62],⟨areaIndex (2,6,8),false,(135409/250000)⟩⟩,
   .regular ⟨.polynomial 2,[15, 66, 33],⟨areaIndex (0,4,8),false,(503181/1000000)⟩⟩, .regular ⟨.polynomial 3,[78, 37, 70, 60, 10],⟨areaIndex (0,2,9),true,(5787/50000)⟩⟩,
   .regular ⟨.polynomial 4,[73, 47, 71, 50, 20],⟨areaIndex (2,5,8),true,(34817/100000)⟩⟩, .regular ⟨.polynomial 5,[73, 41, 72, 44, 3],⟨areaIndex (0,2,7),true,(135129/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 47, 54, 50, 9],⟨areaIndex (2,3,7),true,(31439/250000)⟩⟩, .regular ⟨.polynomial 7,[56, 47, 54, 53, 12],⟨areaIndex (2,4,9),true,(60219/500000)⟩⟩,
   .regular ⟨.polynomial 8,[82, 37, 72, 63, 20],⟨areaIndex (1,3,8),true,(105957/1000000)⟩⟩, .regular ⟨.polynomial 9,[80, 38, 73, 57, 21],⟨areaIndex (2,3,8),true,(146663/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[80, 41, 76, 53, 16],⟨areaIndex (0,4,8),true,(152501/1000000)⟩⟩, .regular ⟨.polynomial 11,[81, 34, 0, 3, 22],⟨areaIndex (2,4,8),true,(471/5000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(471/5000)⟩, ⟨areaIndex (0,4,8),true,(152501/1000000)⟩, ⟨areaIndex (2,3,8),true,(146663/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(105957/1000000)⟩, ⟨areaIndex (2,4,9),true,(60219/500000)⟩, ⟨areaIndex (2,3,7),true,(31439/250000)⟩,
   ⟨areaIndex (0,2,7),true,(135129/1000000)⟩, ⟨areaIndex (2,5,8),true,(34817/100000)⟩, ⟨areaIndex (0,2,9),true,(5787/50000)⟩,
   ⟨areaIndex (0,4,8),false,(503181/1000000)⟩, ⟨areaIndex (2,6,8),false,(135409/250000)⟩, ⟨areaIndex (2,3,6),false,(164017/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[79, 43, 76, 0, 16],⟨areaIndex (0,4,8),true,(52141/250000)⟩⟩, .regular ⟨.polynomial 13,[80, 42, 77, 8, 17],⟨areaIndex (0,5,8),true,(137883/500000)⟩⟩,
   .regular ⟨.polynomial 14,[9, 41, 52, 43, 18],⟨areaIndex (5,6,8),true,(82977/500000)⟩⟩, .regular ⟨.polynomial 15,[71, 9, 47, 90, 69, 85, 32],⟨areaIndex (1,4,7),true,(162981/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[72, 12, 46, 91, 69, 86, 33],⟨areaIndex (1,4,9),true,(77077/250000)⟩⟩, .regular ⟨.polynomial 17,[44, 92, 68, 88, 8, 85, 32],⟨areaIndex (1,3,6),true,(11413/100000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 72, 59, 74, 62, 73, 26],⟨areaIndex (4,5,7),true,(195983/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 73, 58, 75, 63, 1, 27],⟨areaIndex (4,6,7),true,(19809/200000)⟩⟩,
   .regular ⟨.polynomial 20,[61, 11, 56, 75, 15, 74, 28],⟨areaIndex (5,7,8),true,(39461/250000)⟩⟩, .regular ⟨.polynomial 21,[92, 72, 11, 94, 85, 80, 36],⟨areaIndex (1,3,6),true,(29833/250000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 77, 72, 55, 5, 51, 22],⟨areaIndex (1,4,8),true,(149771/1000000)⟩⟩, .regular ⟨.polynomial 23,[98, 49, 90, 77, 95, 16, 30],⟨areaIndex (0,3,7),true,(171223/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(171223/1000000)⟩, ⟨areaIndex (1,4,8),true,(149771/1000000)⟩, ⟨areaIndex (1,3,6),true,(29833/250000)⟩,
   ⟨areaIndex (5,7,8),true,(39461/250000)⟩, ⟨areaIndex (4,6,7),true,(19809/200000)⟩, ⟨areaIndex (4,5,7),true,(195983/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(11413/100000)⟩, ⟨areaIndex (1,4,9),true,(77077/250000)⟩, ⟨areaIndex (1,4,7),true,(162981/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(82977/500000)⟩, ⟨areaIndex (0,5,8),true,(137883/500000)⟩, ⟨areaIndex (0,4,8),true,(52141/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[66, 49, 61, 53, 64, 51, 28],⟨areaIndex (5,6,9),true,(61521/500000)⟩⟩, .regular ⟨.polynomial 25,[73, 48, 65, 56, 72, 49, 25],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩,
   .regular ⟨.polynomial 26,[59, 60, 72, 51, 74, 49, 32],⟨areaIndex (5,8,9),true,(92453/500000)⟩⟩, .regular ⟨.polynomial 27,[100, 92, 5],⟨areaIndex (0,1,3),true,(76333/250000)⟩⟩,
   .regular ⟨.polynomial 28,[92, 15, 59],⟨areaIndex (0,3,4),true,(98641/250000)⟩⟩, .regular ⟨.polynomial 29,[87, 83, 22],⟨areaIndex (1,2,3),true,(77939/250000)⟩⟩,
   .regular ⟨.polynomial 30,[88, 14, 74],⟨areaIndex (1,2,4),true,(348981/1000000)⟩⟩, .regular ⟨.polynomial 31,[21, 5, 62],⟨areaIndex (2,3,4),true,(180719/500000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 71, 60],⟨areaIndex (2,3,6),true,(77939/250000)⟩⟩, .regular ⟨.polynomial 33,[77, 72, 13],⟨areaIndex (2,4,6),true,(57009/200000)⟩⟩,
   .regular ⟨.polynomial 34,[63, 61, 19],⟨areaIndex (3,5,6),true,(175977/500000)⟩⟩, .regular ⟨.polynomial 35,[64, 61, 14],⟨areaIndex (3,5,7),true,(85961/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(85961/250000)⟩, ⟨areaIndex (3,5,6),true,(175977/500000)⟩, ⟨areaIndex (2,4,6),true,(57009/200000)⟩,
   ⟨areaIndex (2,3,6),true,(77939/250000)⟩, ⟨areaIndex (2,3,4),true,(180719/500000)⟩, ⟨areaIndex (1,2,4),true,(348981/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(77939/250000)⟩, ⟨areaIndex (0,3,4),true,(98641/250000)⟩, ⟨areaIndex (0,1,3),true,(76333/250000)⟩,
   ⟨areaIndex (5,8,9),true,(92453/500000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (5,6,9),true,(61521/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[65, 61, 9],⟨areaIndex (3,5,9),true,(185453/500000)⟩⟩, .support 37 ⟨areaIndex (0,3,4), areaIndex (3,4,7), areaIndex (0,4,7), (105741/100000)⟩ [8, 39] ⟨areaIndex (0,4,7),true,(217087/1000000)⟩,
   .support 38 ⟨areaIndex (0,2,8), areaIndex (0,2,9), areaIndex (0,8,9), (105741/100000)⟩ [105, 52] ⟨areaIndex (0,8,9),true,(381473/1000000)⟩, .support 39 ⟨areaIndex (0,1,8), areaIndex (0,1,7), areaIndex (0,7,8), (1023/1000)⟩ [111, 58] ⟨areaIndex (0,7,8),true,(187981/1000000)⟩,
   .support 40 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [72, 41] ⟨areaIndex (4,7,9),true,(35321/250000)⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (1,2,5),true,(77939/250000)⟩⟩,
   .regular ⟨.polynomial 42,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 42,[91],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 43,[12],⟨areaIndex (2,4,5),false,(319281/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[63, 96, 106, 118, 21, 99, 71],⟨areaIndex (3,6,7),true,(26823/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,4, true⟩,[63, 13, 111, 114, 116, 17],⟨areaIndex (0,4,6),true,(120223/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 6,3,5, true⟩,[63, 13, 0, 115, 59, 4, 80],⟨areaIndex (3,5,6),false,(789601/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,6),false,(789601/1000000)⟩, ⟨areaIndex (0,4,6),true,(120223/1000000)⟩, ⟨areaIndex (3,6,7),true,(26823/250000)⟩,
   ⟨areaIndex (2,4,5),false,(319281/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(77939/250000)⟩, ⟨areaIndex (4,7,9),true,(35321/250000)⟩, ⟨areaIndex (0,7,8),true,(187981/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(381473/1000000)⟩, ⟨areaIndex (0,4,7),true,(217087/1000000)⟩, ⟨areaIndex (3,5,9),true,(185453/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,2,3, false⟩,[64, 92, 10, 42, 119, 16],⟨areaIndex (2,3,7),true,(132241/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,2,8, false⟩,[65, 93, 11, 43, 116, 23],⟨areaIndex (2,7,8),true,(94469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[66, 94, 12, 44, 11, 84, 73],⟨areaIndex (7,8,9),true,(12429/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[66, 89, 112, 119, 114, 97, 75],⟨areaIndex (4,5,6),true,(20321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,0,4, true⟩,[67, 2, 12, 46, 122, 39],⟨areaIndex (0,4,7),true,(218023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, true⟩,[66, 84, 40, 117, 74, 73],⟨areaIndex (0,1,8),false,(490717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[66, 83, 40, 118, 26, 109],⟨areaIndex (1,3,8),true,(108739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[66, 14, 115, 2, 130, 24, 112],⟨areaIndex (1,2,7),true,(7503/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[66, 78, 116, 118, 43, 80, 79],⟨areaIndex (4,7,8),true,(105211/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[65, 8, 111, 1, 129, 124, 121],⟨areaIndex (0,7,8),true,(208979/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[66, 9, 112, 2, 109, 96, 85],⟨areaIndex (6,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[65, 90, 33, 49, 76, 75],⟨areaIndex (0,2,8),false,(359933/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(359933/500000)⟩, ⟨areaIndex (6,7,8),true,(4717/40000)⟩, ⟨areaIndex (0,7,8),true,(208979/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(105211/1000000)⟩, ⟨areaIndex (1,2,7),true,(7503/62500)⟩, ⟨areaIndex (1,3,8),true,(108739/1000000)⟩,
   ⟨areaIndex (0,1,8),false,(490717/1000000)⟩, ⟨areaIndex (0,4,7),true,(218023/1000000)⟩, ⟨areaIndex (4,5,6),true,(20321/125000)⟩,
   ⟨areaIndex (7,8,9),true,(12429/100000)⟩, ⟨areaIndex (2,7,8),true,(94469/1000000)⟩, ⟨areaIndex (2,3,7),true,(132241/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[17, 24, 101, 11, 18, 115],⟨areaIndex (1,5,7),true,(96199/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[18, 90, 56, 51, 18],⟨areaIndex (2,5,8),false,(667337/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[17, 43, 103, 106, 132, 131],⟨areaIndex (0,2,7),true,(141707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[18, 44, 104, 107, 31, 111],⟨areaIndex (2,3,7),true,(153713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[19, 45, 105, 108, 70, 20],⟨areaIndex (3,4,7),false,(58137/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[20, 46, 106, 109, 22, 98],⟨areaIndex (3,5,7),false,(314633/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[21, 47, 107, 110, 113, 96, 29],⟨areaIndex (3,7,9),true,(160563/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[65, 8, 17, 106, 142, 140, 139],⟨areaIndex (0,1,7),true,(15617/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[66, 9, 18, 107, 138, 21, 55],⟨areaIndex (0,4,7),true,(130157/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[4, 12, 95, 100, 75, 113],⟨areaIndex (2,4,8),false,(5273/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[71, 93, 95, 101, 118, 116, 110],⟨areaIndex (2,5,8),true,(376383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[72, 94, 96, 102, 7, 115, 106],⟨areaIndex (2,7,8),true,(104181/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(104181/1000000)⟩, ⟨areaIndex (2,5,8),true,(376383/1000000)⟩, ⟨areaIndex (2,4,8),false,(5273/15625)⟩,
   ⟨areaIndex (0,4,7),true,(130157/500000)⟩, ⟨areaIndex (0,1,7),true,(15617/125000)⟩, ⟨areaIndex (3,7,9),true,(160563/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(314633/500000)⟩, ⟨areaIndex (3,4,7),false,(58137/125000)⟩, ⟨areaIndex (2,3,7),true,(153713/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(141707/1000000)⟩, ⟨areaIndex (2,5,8),false,(667337/1000000)⟩, ⟨areaIndex (1,5,7),true,(96199/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[73, 95, 97, 103, 37, 20, 47],⟨areaIndex (5,6,8),true,(172481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[74, 96, 98, 104, 37, 54, 95],⟨areaIndex (5,7,8),true,(79083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,6), 8,1,7, false⟩,[26, 1, 101, 103, 128, 13, 126],⟨areaIndex (1,7,8),true,(104707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[9, 1, 101, 104, 122, 115, 110],⟨areaIndex (2,8,9),true,(120489/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 102],⟨areaIndex (2,3,5),true,(704031/1000000)⟩⟩, .regular ⟨.polynomial 1,[17, 145, 138],⟨areaIndex (2,6,8),false,(266933/500000)⟩⟩,
   .regular ⟨.polynomial 45,[20, 138, 27],⟨areaIndex (0,8,9),true,(426269/1000000)⟩⟩, .regular ⟨.polynomial 46,[23, 63, 123],⟨areaIndex (1,2,4),true,(376029/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 5, 8],⟨areaIndex (1,2,8),true,(41117/125000)⟩⟩, .regular ⟨.polynomial 48,[26, 58, 112],⟨areaIndex (1,3,4),true,(35151/100000)⟩⟩,
   .regular ⟨.polynomial 49,[121, 10, 23],⟨areaIndex (2,6,8),true,(157553/500000)⟩⟩, .regular ⟨.polynomial 50,[112, 110, 10],⟨areaIndex (3,5,6),true,(358481/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(358481/1000000)⟩, ⟨areaIndex (2,6,8),true,(157553/500000)⟩, ⟨areaIndex (1,3,4),true,(35151/100000)⟩,
   ⟨areaIndex (1,2,8),true,(41117/125000)⟩, ⟨areaIndex (1,2,4),true,(376029/1000000)⟩, ⟨areaIndex (0,8,9),true,(426269/1000000)⟩,
   ⟨areaIndex (2,6,8),false,(266933/500000)⟩, ⟨areaIndex (2,3,5),true,(704031/1000000)⟩, ⟨areaIndex (2,8,9),true,(120489/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(104707/1000000)⟩, ⟨areaIndex (5,7,8),true,(79083/500000)⟩, ⟨areaIndex (5,6,8),true,(172481/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[52, 125, 7, 128, 39],⟨areaIndex (2,3,7),true,(77587/500000)⟩⟩, .regular ⟨.polynomial 51,[127, 48, 125, 1, 42],⟨areaIndex (5,6,9),true,(74151/500000)⟩⟩,
   .regular ⟨.polynomial 12,[153, 117, 150, 60, 90],⟨areaIndex (0,4,8),true,(10793/50000)⟩⟩, .regular ⟨.polynomial 12,[154, 118, 151, 61, 84],⟨areaIndex (2,3,8),true,(75387/500000)⟩⟩,
   .regular ⟨.polynomial 13,[155, 117, 152, 17, 92],⟨areaIndex (0,5,8),true,(8851/31250)⟩⟩, .regular ⟨.polynomial 52,[156, 112, 2, 13, 98],⟨areaIndex (2,4,8),true,(8141/62500)⟩⟩,
   .regular ⟨.polynomial 53,[154, 113, 11, 121, 87],⟨areaIndex (3,8,9),true,(95973/1000000)⟩⟩, .regular ⟨.polynomial 18,[137, 145, 132, 9, 135, 146, 99],⟨areaIndex (4,5,7),true,(49181/250000)⟩⟩,
   .regular ⟨.polynomial 20,[133, 37, 20, 147, 21, 146, 100],⟨areaIndex (5,7,8),true,(86829/500000)⟩⟩, .regular ⟨.polynomial 21,[164, 144, 5, 166, 157, 152, 33],⟨areaIndex (1,3,6),true,(121151/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[62, 26, 65, 38, 164, 148, 111],⟨areaIndex (1,4,7),true,(186523/1000000)⟩⟩, .regular ⟨.polynomial 55,[7, 27, 159, 39, 162, 149, 112],⟨areaIndex (1,7,8),true,(4491/40000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(4491/40000)⟩, ⟨areaIndex (1,4,7),true,(186523/1000000)⟩, ⟨areaIndex (1,3,6),true,(121151/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(86829/500000)⟩, ⟨areaIndex (4,5,7),true,(49181/250000)⟩, ⟨areaIndex (3,8,9),true,(95973/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(8141/62500)⟩, ⟨areaIndex (0,5,8),true,(8851/31250)⟩, ⟨areaIndex (2,3,8),true,(75387/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10793/50000)⟩, ⟨areaIndex (5,6,9),true,(74151/500000)⟩, ⟨areaIndex (2,3,7),true,(77587/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 56,[12, 6, 123, 142, 125, 62, 102],⟨areaIndex (5,6,8),true,(184927/1000000)⟩⟩, .regular ⟨.polynomial 57,[17, 126, 7, 152, 16, 130, 54],⟨areaIndex (1,4,8),true,(7049/40000)⟩⟩,
   .regular ⟨.polynomial 23,[173, 124, 165, 152, 170, 13, 105],⟨areaIndex (0,3,7),true,(92101/500000)⟩⟩, .regular ⟨.polynomial 26,[132, 23, 145, 8, 22, 122, 105],⟨areaIndex (5,8,9),true,(38551/200000)⟩⟩,
   .regular ⟨.polynomial 27,[173, 165, 6],⟨areaIndex (0,1,3),true,(307151/1000000)⟩⟩, .regular ⟨.polynomial 58,[117, 168, 31],⟨areaIndex (0,4,8),false,(250433/500000)⟩⟩,
   .regular ⟨.polynomial 59,[169, 13, 40],⟨areaIndex (0,2,5),true,(61979/200000)⟩⟩, .regular ⟨.polynomial 28,[167, 16, 134],⟨areaIndex (0,3,4),true,(20093/50000)⟩⟩,
   .regular ⟨.polynomial 60,[168, 15, 133],⟨areaIndex (0,3,5),true,(29327/62500)⟩⟩, .regular ⟨.polynomial 61,[6, 165, 38],⟨areaIndex (0,3,9),true,(87553/200000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 160, 21],⟨areaIndex (1,2,3),true,(184111/500000)⟩⟩, .regular ⟨.polynomial 62,[51, 11, 35],⟨areaIndex (1,2,8),true,(42063/125000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(42063/125000)⟩, ⟨areaIndex (1,2,3),true,(184111/500000)⟩, ⟨areaIndex (0,3,9),true,(87553/200000)⟩,
   ⟨areaIndex (0,3,5),true,(29327/62500)⟩, ⟨areaIndex (0,3,4),true,(20093/50000)⟩, ⟨areaIndex (0,2,5),true,(61979/200000)⟩,
   ⟨areaIndex (0,4,8),false,(250433/500000)⟩, ⟨areaIndex (0,1,3),true,(307151/1000000)⟩, ⟨areaIndex (5,8,9),true,(38551/200000)⟩,
   ⟨areaIndex (0,3,7),true,(92101/500000)⟩, ⟨areaIndex (1,4,8),true,(7049/40000)⟩, ⟨areaIndex (5,6,8),true,(184927/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[20, 18, 139],⟨areaIndex (2,3,4),true,(37403/100000)⟩⟩, .regular ⟨.polynomial 63,[66, 21, 138],⟨areaIndex (2,5,8),false,(331613/500000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 149, 64],⟨areaIndex (2,3,6),true,(177733/500000)⟩⟩, .regular ⟨.polynomial 64,[142, 20, 134],⟨areaIndex (3,4,9),true,(281973/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[141, 139, 15],⟨areaIndex (3,5,6),true,(370927/1000000)⟩⟩, .support 65 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (105741/100000)⟩ [8, 47] ⟨areaIndex (0,5,7),true,(189991/1000000)⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (1,2,5),true,(184111/500000)⟩⟩, .regular ⟨.polynomial 42,[38],⟨areaIndex (3,4,5),false,(295969/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (2,4,5),false,(62597/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[63, 168, 178, 190, 18, 171, 143],⟨areaIndex (3,6,7),true,(27571/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,4, true⟩,[135, 7, 183, 186, 188, 14],⟨areaIndex (0,4,6),true,(121029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[135, 163, 50, 56, 40, 43, 142],⟨areaIndex (7,8,9),true,(27499/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(27499/200000)⟩, ⟨areaIndex (0,4,6),true,(121029/1000000)⟩, ⟨areaIndex (3,6,7),true,(27571/250000)⟩,
   ⟨areaIndex (2,4,5),false,(62597/100000)⟩, ⟨areaIndex (3,4,5),false,(295969/1000000)⟩, ⟨areaIndex (1,2,5),true,(184111/500000)⟩,
   ⟨areaIndex (0,5,7),true,(189991/1000000)⟩, ⟨areaIndex (3,5,6),true,(370927/1000000)⟩, ⟨areaIndex (3,4,9),true,(281973/1000000)⟩,
   ⟨areaIndex (2,3,6),true,(177733/500000)⟩, ⟨areaIndex (2,5,8),false,(331613/500000)⟩, ⟨areaIndex (2,3,4),true,(37403/100000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[60, 37, 181, 188, 183, 166, 144],⟨areaIndex (4,5,6),true,(167407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[134, 152, 34, 185, 15, 9],⟨areaIndex (3,8,9),true,(97123/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[134, 151, 33, 186, 21, 177],⟨areaIndex (1,3,8),true,(27233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[133, 145, 183, 9, 36, 147, 146],⟨areaIndex (4,7,8),true,(52991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,1,2, false⟩,[133, 4, 184, 66, 199, 16, 181],⟨areaIndex (1,2,7),true,(5023/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[133, 40, 179, 0, 197, 192, 189],⟨areaIndex (0,7,8),true,(1721/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[134, 41, 180, 1, 177, 43, 153],⟨areaIndex (6,7,8),true,(122763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[133, 158, 37, 39, 144, 143],⟨areaIndex (0,2,8),false,(719647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[11, 36, 169, 172, 198, 25],⟨areaIndex (0,2,7),true,(37287/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[12, 37, 170, 173, 20, 52],⟨areaIndex (2,3,7),true,(80083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[13, 38, 171, 174, 136, 14],⟨areaIndex (3,4,7),false,(230513/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 39, 172, 175, 88, 164],⟨areaIndex (3,5,7),false,(623679/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(623679/1000000)⟩, ⟨areaIndex (3,4,7),false,(230513/500000)⟩, ⟨areaIndex (2,3,7),true,(80083/500000)⟩,
   ⟨areaIndex (0,2,7),true,(37287/250000)⟩, ⟨areaIndex (0,2,8),false,(719647/1000000)⟩, ⟨areaIndex (6,7,8),true,(122763/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1721/8000)⟩, ⟨areaIndex (1,2,7),true,(5023/40000)⟩, ⟨areaIndex (4,7,8),true,(52991/500000)⟩,
   ⟨areaIndex (1,3,8),true,(27233/250000)⟩, ⟨areaIndex (3,8,9),true,(97123/1000000)⟩, ⟨areaIndex (4,5,6),true,(167407/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[54, 5, 60, 171, 207, 205, 204],⟨areaIndex (0,1,7),true,(125401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[55, 6, 61, 172, 203, 14, 46],⟨areaIndex (0,4,7),true,(269303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[3, 10, 160, 165, 140, 178],⟨areaIndex (2,4,8),false,(335213/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[136, 158, 13, 166, 58, 181, 175],⟨areaIndex (2,5,8),true,(379159/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[137, 159, 14, 167, 6, 180, 171],⟨areaIndex (2,7,8),true,(10537/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[138, 160, 15, 168, 24, 16, 51],⟨areaIndex (5,6,8),true,(96489/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 45, 164, 167, 185, 178, 173],⟨areaIndex (2,8,9),true,(24147/200000)⟩⟩, .regular ⟨.polynomial 44,[2, 165],⟨areaIndex (2,3,5),true,(35261/50000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 208, 201],⟨areaIndex (2,6,8),false,(533647/1000000)⟩⟩, .regular ⟨.polynomial 45,[15, 201, 21],⟨areaIndex (0,8,9),true,(22281/50000)⟩⟩,
   .regular ⟨.polynomial 46,[17, 47, 186],⟨areaIndex (1,2,4),true,(202549/500000)⟩⟩, .regular ⟨.polynomial 47,[18, 47, 6],⟨areaIndex (1,2,8),true,(17161/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(17161/50000)⟩, ⟨areaIndex (1,2,4),true,(202549/500000)⟩, ⟨areaIndex (0,8,9),true,(22281/50000)⟩,
   ⟨areaIndex (2,6,8),false,(533647/1000000)⟩, ⟨areaIndex (2,3,5),true,(35261/50000)⟩, ⟨areaIndex (2,8,9),true,(24147/200000)⟩,
   ⟨areaIndex (5,6,8),true,(96489/500000)⟩, ⟨areaIndex (2,7,8),true,(10537/100000)⟩, ⟨areaIndex (2,5,8),true,(379159/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(335213/1000000)⟩, ⟨areaIndex (0,4,7),true,(269303/1000000)⟩, ⟨areaIndex (0,1,7),true,(125401/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 48,[21, 46, 175],⟨areaIndex (1,3,4),true,(378157/1000000)⟩⟩, .regular ⟨.polynomial 49,[184, 8, 18],⟨areaIndex (2,6,8),true,(321133/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[177, 172, 22],⟨areaIndex (3,4,7),true,(145991/500000)⟩⟩, .regular ⟨.polynomial 50,[176, 174, 9],⟨areaIndex (3,5,6),true,(189489/500000)⟩⟩,
   .regular ⟨.polynomial 67,[177, 26, 48],⟨areaIndex (3,5,9),true,(191439/500000)⟩⟩, .regular ⟨.polynomial 6,[40, 190, 9, 193, 32],⟨areaIndex (2,3,7),true,(160343/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[192, 1, 190, 2, 107],⟨areaIndex (5,6,9),true,(31167/200000)⟩⟩, .regular ⟨.polynomial 12,[218, 182, 215, 61, 155],⟨areaIndex (0,4,8),true,(27263/125000)⟩⟩,
   .regular ⟨.polynomial 12,[219, 183, 216, 62, 50],⟨areaIndex (2,3,8),true,(76523/500000)⟩⟩, .regular ⟨.polynomial 13,[220, 182, 217, 17, 157],⟨areaIndex (0,5,8),true,(141983/500000)⟩⟩,
   .regular ⟨.polynomial 52,[221, 177, 2, 15, 163],⟨areaIndex (2,4,8),true,(65361/500000)⟩⟩, .regular ⟨.polynomial 53,[219, 178, 13, 186, 53],⟨areaIndex (3,8,9),true,(10001/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(10001/100000)⟩, ⟨areaIndex (2,4,8),true,(65361/500000)⟩, ⟨areaIndex (0,5,8),true,(141983/500000)⟩,
   ⟨areaIndex (2,3,8),true,(76523/500000)⟩, ⟨areaIndex (0,4,8),true,(27263/125000)⟩, ⟨areaIndex (5,6,9),true,(31167/200000)⟩,
   ⟨areaIndex (2,3,7),true,(160343/1000000)⟩, ⟨areaIndex (3,5,9),true,(191439/500000)⟩, ⟨areaIndex (3,5,6),true,(189489/500000)⟩,
   ⟨areaIndex (3,4,7),true,(145991/500000)⟩, ⟨areaIndex (2,6,8),true,(321133/1000000)⟩, ⟨areaIndex (1,3,4),true,(378157/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 18,[202, 210, 197, 11, 200, 211, 164],⟨areaIndex (4,5,7),true,(40059/200000)⟩⟩, .regular ⟨.polynomial 20,[198, 34, 20, 212, 21, 211, 165],⟨areaIndex (5,7,8),true,(2739/15625)⟩⟩,
   .regular ⟨.polynomial 21,[229, 209, 5, 231, 222, 217, 30],⟨areaIndex (1,3,6),true,(60741/500000)⟩⟩, .regular ⟨.polynomial 55,[6, 26, 223, 34, 226, 213, 176],⟨areaIndex (1,7,8),true,(113307/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 201, 13, 45, 214, 206, 117],⟨areaIndex (1,4,7),true,(12349/62500)⟩⟩, .regular ⟨.polynomial 57,[18, 190, 6, 216, 17, 194, 118],⟨areaIndex (1,4,8),true,(90521/500000)⟩⟩,
   .regular ⟨.polynomial 23,[237, 188, 229, 216, 234, 12, 169],⟨areaIndex (0,3,7),true,(186483/1000000)⟩⟩, .regular ⟨.polynomial 69,[14, 207, 203, 16, 210, 6, 120],⟨areaIndex (4,7,9),true,(149611/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[197, 25, 210, 8, 24, 187, 170],⟨areaIndex (5,8,9),true,(48913/250000)⟩⟩, .regular ⟨.polynomial 27,[238, 230, 6],⟨areaIndex (0,1,3),true,(153741/500000)⟩⟩,
   .regular ⟨.polynomial 58,[182, 233, 31],⟨areaIndex (0,4,8),false,(498607/1000000)⟩⟩, .regular ⟨.polynomial 59,[234, 13, 57],⟨areaIndex (0,2,5),true,(15737/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(15737/50000)⟩, ⟨areaIndex (0,4,8),false,(498607/1000000)⟩, ⟨areaIndex (0,1,3),true,(153741/500000)⟩,
   ⟨areaIndex (5,8,9),true,(48913/250000)⟩, ⟨areaIndex (4,7,9),true,(149611/1000000)⟩, ⟨areaIndex (0,3,7),true,(186483/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(90521/500000)⟩, ⟨areaIndex (1,4,7),true,(12349/62500)⟩, ⟨areaIndex (1,7,8),true,(113307/1000000)⟩,
   ⟨areaIndex (1,3,6),true,(60741/500000)⟩, ⟨areaIndex (5,7,8),true,(2739/15625)⟩, ⟨areaIndex (4,5,7),true,(40059/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 28,[232, 16, 199],⟨areaIndex (0,3,4),true,(50513/125000)⟩⟩, .regular ⟨.polynomial 60,[233, 15, 198],⟨areaIndex (0,3,5),true,(234983/500000)⟩⟩,
   .regular ⟨.polynomial 29,[45, 224, 20],⟨areaIndex (1,2,3),true,(189459/500000)⟩⟩, .regular ⟨.polynomial 30,[46, 10, 215],⟨areaIndex (1,2,4),true,(416159/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[19, 17, 203],⟨areaIndex (2,3,4),true,(5887/15625)⟩⟩, .regular ⟨.polynomial 63,[130, 20, 202],⟨areaIndex (2,5,8),false,(330477/500000)⟩⟩,
   .regular ⟨.polynomial 32,[24, 213, 56],⟨areaIndex (2,3,6),true,(363627/1000000)⟩⟩, .regular ⟨.polynomial 36,[204, 19, 10],⟨areaIndex (3,5,9),true,(194331/500000)⟩⟩,
   .support 65 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (105741/100000)⟩ [6, 44] ⟨areaIndex (0,5,7),true,(192771/1000000)⟩, .regular ⟨.polynomial 41,[6],⟨areaIndex (1,2,5),true,(189459/500000)⟩⟩,
   .regular ⟨.polynomial 42,[38],⟨areaIndex (3,4,5),false,(14739/50000)⟩⟩, .regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(9738/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(9738/15625)⟩, ⟨areaIndex (3,4,5),false,(14739/50000)⟩, ⟨areaIndex (1,2,5),true,(189459/500000)⟩,
   ⟨areaIndex (0,5,7),true,(192771/1000000)⟩, ⟨areaIndex (3,5,9),true,(194331/500000)⟩, ⟨areaIndex (2,3,6),true,(363627/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(330477/500000)⟩, ⟨areaIndex (2,3,4),true,(5887/15625)⟩, ⟨areaIndex (1,2,4),true,(416159/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(189459/500000)⟩, ⟨areaIndex (0,3,5),true,(234983/500000)⟩, ⟨areaIndex (0,3,4),true,(50513/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[126, 231, 241, 253, 17, 234, 206],⟨areaIndex (3,6,7),true,(27679/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,4, true⟩,[198, 6, 246, 249, 251, 12],⟨areaIndex (0,4,6),true,(121277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[198, 226, 48, 53, 40, 43, 205],⟨areaIndex (7,8,9),true,(139959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[55, 37, 244, 251, 246, 229, 207],⟨areaIndex (4,5,6),true,(168113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[196, 213, 30, 248, 18, 239],⟨areaIndex (1,3,8),true,(108967/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[196, 21, 245, 51, 260, 13, 242],⟨areaIndex (1,2,7),true,(63573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[196, 208, 246, 9, 34, 210, 209],⟨areaIndex (4,7,8),true,(106219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[195, 37, 241, 1, 259, 254, 251],⟨areaIndex (0,7,8),true,(216511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[196, 38, 242, 2, 239, 42, 215],⟨areaIndex (6,7,8),true,(123571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[195, 220, 34, 36, 206, 205],⟨areaIndex (0,2,8),false,(143927/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 33, 231, 234, 260, 22],⟨areaIndex (0,2,7),true,(75263/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 34, 232, 235, 18, 51],⟨areaIndex (2,3,7),true,(10091/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(10091/62500)⟩, ⟨areaIndex (0,2,7),true,(75263/500000)⟩, ⟨areaIndex (0,2,8),false,(143927/200000)⟩,
   ⟨areaIndex (6,7,8),true,(123571/1000000)⟩, ⟨areaIndex (0,7,8),true,(216511/1000000)⟩, ⟨areaIndex (4,7,8),true,(106219/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(63573/500000)⟩, ⟨areaIndex (1,3,8),true,(108967/1000000)⟩, ⟨areaIndex (4,5,6),true,(168113/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(139959/1000000)⟩, ⟨areaIndex (0,4,6),true,(121277/1000000)⟩, ⟨areaIndex (3,6,7),true,(27679/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 35, 233, 236, 198, 13],⟨areaIndex (3,4,7),false,(460267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 36, 234, 237, 150, 226],⟨areaIndex (3,5,7),false,(311217/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[53, 5, 57, 233, 269, 267, 266],⟨areaIndex (0,1,7),true,(62707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[54, 6, 58, 234, 265, 13, 43],⟨areaIndex (0,4,7),true,(27077/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[3, 9, 222, 227, 202, 240],⟨areaIndex (2,4,8),false,(334787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[198, 220, 41, 228, 57, 243, 237],⟨areaIndex (2,5,8),true,(95007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[199, 221, 42, 229, 6, 242, 233],⟨areaIndex (2,7,8),true,(105607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[200, 222, 43, 230, 51, 15, 48],⟨areaIndex (5,6,8),true,(49841/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 42, 226, 229, 247, 240, 235],⟨areaIndex (2,8,9),true,(12079/100000)⟩⟩, .regular ⟨.polynomial 44,[2, 227],⟨areaIndex (2,3,5),true,(705457/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[12, 270, 263],⟨areaIndex (2,6,8),false,(106727/200000)⟩⟩, .regular ⟨.polynomial 45,[15, 263, 20],⟨areaIndex (0,8,9),true,(44947/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(44947/100000)⟩, ⟨areaIndex (2,6,8),false,(106727/200000)⟩, ⟨areaIndex (2,3,5),true,(705457/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(12079/100000)⟩, ⟨areaIndex (5,6,8),true,(49841/250000)⟩, ⟨areaIndex (2,7,8),true,(105607/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(95007/250000)⟩, ⟨areaIndex (2,4,8),false,(334787/1000000)⟩, ⟨areaIndex (0,4,7),true,(27077/100000)⟩,
   ⟨areaIndex (0,1,7),true,(62707/500000)⟩, ⟨areaIndex (3,5,7),false,(311217/500000)⟩, ⟨areaIndex (3,4,7),false,(460267/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 46,[18, 43, 248],⟨areaIndex (1,2,4),true,(41773/100000)⟩⟩, .regular ⟨.polynomial 47,[19, 45, 6],⟨areaIndex (1,2,8),true,(17303/50000)⟩⟩,
   .regular ⟨.polynomial 48,[21, 44, 237],⟨areaIndex (1,3,4),true,(383009/1000000)⟩⟩, .regular ⟨.polynomial 49,[246, 8, 18],⟨areaIndex (2,6,8),true,(161089/500000)⟩⟩,
   .regular ⟨.polynomial 66,[239, 234, 21],⟨areaIndex (3,4,7),true,(292219/1000000)⟩⟩, .regular ⟨.polynomial 50,[238, 236, 9],⟨areaIndex (3,5,6),true,(96341/250000)⟩⟩,
   .regular ⟨.polynomial 6,[37, 251, 8, 254, 30],⟨areaIndex (2,3,7),true,(161491/1000000)⟩⟩, .regular ⟨.polynomial 51,[253, 35, 251, 1, 168],⟨areaIndex (5,6,9),true,(19799/125000)⟩⟩,
   .regular ⟨.polynomial 12,[279, 243, 276, 57, 216],⟨areaIndex (0,4,8),true,(54557/250000)⟩⟩, .regular ⟨.polynomial 12,[280, 244, 277, 58, 46],⟨areaIndex (2,3,8),true,(76913/500000)⟩⟩,
   .regular ⟨.polynomial 13,[281, 243, 278, 16, 218],⟨areaIndex (0,5,8),true,(71049/250000)⟩⟩, .regular ⟨.polynomial 52,[282, 238, 2, 14, 224],⟨areaIndex (2,4,8),true,(130761/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(130761/1000000)⟩, ⟨areaIndex (0,5,8),true,(71049/250000)⟩, ⟨areaIndex (2,3,8),true,(76913/500000)⟩,
   ⟨areaIndex (0,4,8),true,(54557/250000)⟩, ⟨areaIndex (5,6,9),true,(19799/125000)⟩, ⟨areaIndex (2,3,7),true,(161491/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(96341/250000)⟩, ⟨areaIndex (3,4,7),true,(292219/1000000)⟩, ⟨areaIndex (2,6,8),true,(161089/500000)⟩,
   ⟨areaIndex (1,3,4),true,(383009/1000000)⟩, ⟨areaIndex (1,2,8),true,(17303/50000)⟩, ⟨areaIndex (1,2,4),true,(41773/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 53,[280, 239, 12, 247, 49],⟨areaIndex (3,8,9),true,(101181/1000000)⟩⟩, .regular ⟨.polynomial 18,[263, 271, 258, 10, 261, 272, 225],⟨areaIndex (4,5,7),true,(40189/200000)⟩⟩,
   .regular ⟨.polynomial 20,[259, 33, 19, 273, 20, 272, 226],⟨areaIndex (5,7,8),true,(10979/62500)⟩⟩, .regular ⟨.polynomial 21,[290, 270, 5, 292, 283, 278, 29],⟨areaIndex (1,3,6),true,(7599/62500)⟩⟩,
   .regular ⟨.polynomial 55,[6, 25, 284, 34, 287, 274, 237],⟨areaIndex (1,7,8),true,(113599/1000000)⟩⟩, .regular ⟨.polynomial 68,[14, 262, 12, 43, 275, 267, 178],⟨areaIndex (1,4,7),true,(25203/125000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 251, 6, 277, 16, 255, 179],⟨areaIndex (1,4,8),true,(9133/50000)⟩⟩, .regular ⟨.polynomial 23,[298, 249, 290, 277, 295, 12, 230],⟨areaIndex (0,3,7),true,(186989/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[48, 268, 264, 15, 271, 6, 181],⟨areaIndex (4,7,9),true,(18793/125000)⟩⟩, .regular ⟨.polynomial 26,[258, 24, 271, 8, 23, 248, 231],⟨areaIndex (5,8,9),true,(196473/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[299, 291, 6],⟨areaIndex (0,1,3),true,(4806/15625)⟩⟩, .regular ⟨.polynomial 58,[243, 294, 30],⟨areaIndex (0,4,8),false,(498181/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(498181/1000000)⟩, ⟨areaIndex (0,1,3),true,(4806/15625)⟩, ⟨areaIndex (5,8,9),true,(196473/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(18793/125000)⟩, ⟨areaIndex (0,3,7),true,(186989/1000000)⟩, ⟨areaIndex (1,4,8),true,(9133/50000)⟩,
   ⟨areaIndex (1,4,7),true,(25203/125000)⟩, ⟨areaIndex (1,7,8),true,(113599/1000000)⟩, ⟨areaIndex (1,3,6),true,(7599/62500)⟩,
   ⟨areaIndex (5,7,8),true,(10979/62500)⟩, ⟨areaIndex (4,5,7),true,(40189/200000)⟩, ⟨areaIndex (3,8,9),true,(101181/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 59,[295, 13, 54],⟨areaIndex (0,2,5),true,(158621/500000)⟩⟩, .regular ⟨.polynomial 28,[293, 16, 260],⟨areaIndex (0,3,4),true,(101057/250000)⟩⟩,
   .regular ⟨.polynomial 60,[294, 15, 259],⟨areaIndex (0,3,5),true,(117549/250000)⟩⟩, .regular ⟨.polynomial 29,[45, 285, 20],⟨areaIndex (1,2,3),true,(381637/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[46, 10, 276],⟨areaIndex (1,2,4),true,(42177/100000)⟩⟩, .regular ⟨.polynomial 31,[19, 17, 264],⟨areaIndex (2,3,4),true,(377587/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[191, 20, 263],⟨areaIndex (2,5,8),false,(330087/500000)⟩⟩, .regular ⟨.polynomial 32,[24, 274, 54],⟨areaIndex (2,3,6),true,(365207/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[265, 19, 10],⟨areaIndex (3,5,9),true,(195327/500000)⟩⟩, .support 65 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (105741/100000)⟩ [6, 43] ⟨areaIndex (0,5,7),true,(193419/1000000)⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (1,2,5),true,(381637/1000000)⟩⟩, .regular ⟨.polynomial 42,[37],⟨areaIndex (3,4,5),false,(294543/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(294543/1000000)⟩, ⟨areaIndex (1,2,5),true,(381637/1000000)⟩, ⟨areaIndex (0,5,7),true,(193419/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(195327/500000)⟩, ⟨areaIndex (2,3,6),true,(365207/1000000)⟩, ⟨areaIndex (2,5,8),false,(330087/500000)⟩,
   ⟨areaIndex (2,3,4),true,(377587/1000000)⟩, ⟨areaIndex (1,2,4),true,(42177/100000)⟩, ⟨areaIndex (1,2,3),true,(381637/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(117549/250000)⟩, ⟨areaIndex (0,3,4),true,(101057/250000)⟩, ⟨areaIndex (0,2,5),true,(158621/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(622413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 6,3,7, true⟩,[187, 292, 302, 314, 17, 295, 267],⟨areaIndex (3,6,7),true,(27703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 6,0,4, true⟩,[259, 6, 307, 310, 312, 12],⟨areaIndex (0,4,6),true,(12129/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[259, 287, 47, 52, 39, 42, 266],⟨areaIndex (7,8,9),true,(140441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[54, 36, 305, 312, 307, 290, 268],⟨areaIndex (4,5,6),true,(21029/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[257, 274, 30, 309, 18, 300],⟨areaIndex (1,3,8),true,(108977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[257, 21, 306, 50, 321, 13, 303],⟨areaIndex (1,2,7),true,(127739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[257, 269, 307, 9, 34, 271, 270],⟨areaIndex (4,7,8),true,(13279/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[256, 37, 302, 1, 320, 315, 312],⟨areaIndex (0,7,8),true,(108409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[257, 38, 303, 2, 300, 41, 276],⟨areaIndex (6,7,8),true,(123711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[256, 281, 34, 36, 267, 266],⟨areaIndex (0,2,8),false,(359817/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[10, 33, 292, 295, 321, 22],⟨areaIndex (0,2,7),true,(75549/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(75549/500000)⟩, ⟨areaIndex (0,2,8),false,(359817/500000)⟩, ⟨areaIndex (6,7,8),true,(123711/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(108409/500000)⟩, ⟨areaIndex (4,7,8),true,(13279/125000)⟩, ⟨areaIndex (1,2,7),true,(127739/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(108977/1000000)⟩, ⟨areaIndex (4,5,6),true,(21029/125000)⟩, ⟨areaIndex (7,8,9),true,(140441/1000000)⟩,
   ⟨areaIndex (0,4,6),true,(12129/100000)⟩, ⟨areaIndex (3,6,7),true,(27703/250000)⟩, ⟨areaIndex (2,4,5),false,(622413/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 34, 293, 296, 18, 50],⟨areaIndex (2,3,7),true,(80913/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 35, 294, 297, 259, 13],⟨areaIndex (3,4,7),false,(57507/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 36, 295, 298, 211, 287],⟨areaIndex (3,5,7),false,(622059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,1, false⟩,[52, 5, 56, 294, 330, 328, 327],⟨areaIndex (0,1,7),true,(25083/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[53, 6, 57, 295, 326, 13, 43],⟨areaIndex (0,4,7),true,(270953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[3, 9, 283, 288, 263, 301],⟨areaIndex (2,4,8),false,(334669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[259, 281, 41, 289, 56, 304, 298],⟨areaIndex (2,5,8),true,(23771/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[260, 282, 42, 290, 6, 303, 294],⟨areaIndex (2,7,8),true,(26419/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[261, 283, 43, 291, 50, 15, 48],⟨areaIndex (5,6,8),true,(101083/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 42, 287, 290, 308, 301, 296],⟨areaIndex (2,8,9),true,(120807/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 288],⟨areaIndex (2,3,5),true,(352763/500000)⟩⟩, .regular ⟨.polynomial 1,[12, 331, 324],⟨areaIndex (2,6,8),false,(266817/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,6,8),false,(266817/500000)⟩, ⟨areaIndex (2,3,5),true,(352763/500000)⟩, ⟨areaIndex (2,8,9),true,(120807/1000000)⟩,
   ⟨areaIndex (5,6,8),true,(101083/500000)⟩, ⟨areaIndex (2,7,8),true,(26419/250000)⟩, ⟨areaIndex (2,5,8),true,(23771/62500)⟩,
   ⟨areaIndex (2,4,8),false,(334669/1000000)⟩, ⟨areaIndex (0,4,7),true,(270953/1000000)⟩, ⟨areaIndex (0,1,7),true,(25083/200000)⟩,
   ⟨areaIndex (3,5,7),false,(622059/1000000)⟩, ⟨areaIndex (3,4,7),false,(57507/125000)⟩, ⟨areaIndex (2,3,7),true,(80913/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[15, 324, 20],⟨areaIndex (0,8,9),true,(450259/1000000)⟩⟩, .regular ⟨.polynomial 46,[18, 43, 309],⟨areaIndex (1,2,4),true,(422363/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[19, 45, 6],⟨areaIndex (1,2,8),true,(173507/500000)⟩⟩, .regular ⟨.polynomial 48,[21, 44, 298],⟨areaIndex (1,3,4),true,(384637/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[307, 8, 18],⟨areaIndex (2,6,8),true,(322387/1000000)⟩⟩, .regular ⟨.polynomial 66,[300, 295, 21],⟨areaIndex (3,4,7),true,(36529/125000)⟩⟩,
   .regular ⟨.polynomial 50,[299, 297, 9],⟨areaIndex (3,5,6),true,(194083/500000)⟩⟩, .regular ⟨.polynomial 6,[37, 312, 8, 315, 30],⟨areaIndex (2,3,7),true,(161837/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[314, 35, 312, 1, 229],⟨areaIndex (5,6,9),true,(79729/500000)⟩⟩, .regular ⟨.polynomial 12,[340, 304, 337, 57, 277],⟨areaIndex (0,4,8),true,(109119/500000)⟩⟩,
   .regular ⟨.polynomial 12,[341, 305, 338, 58, 46],⟨areaIndex (2,3,8),true,(30793/200000)⟩⟩, .regular ⟨.polynomial 13,[342, 304, 339, 16, 279],⟨areaIndex (0,5,8),true,(142139/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(142139/500000)⟩, ⟨areaIndex (2,3,8),true,(30793/200000)⟩, ⟨areaIndex (0,4,8),true,(109119/500000)⟩,
   ⟨areaIndex (5,6,9),true,(79729/500000)⟩, ⟨areaIndex (2,3,7),true,(161837/1000000)⟩, ⟨areaIndex (3,5,6),true,(194083/500000)⟩,
   ⟨areaIndex (3,4,7),true,(36529/125000)⟩, ⟨areaIndex (2,6,8),true,(322387/1000000)⟩, ⟨areaIndex (1,3,4),true,(384637/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(173507/500000)⟩, ⟨areaIndex (1,2,4),true,(422363/1000000)⟩, ⟨areaIndex (0,8,9),true,(450259/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 52,[343, 299, 2, 14, 285],⟨areaIndex (2,4,8),true,(8173/62500)⟩⟩, .regular ⟨.polynomial 53,[341, 300, 12, 308, 49],⟨areaIndex (3,8,9),true,(20283/200000)⟩⟩,
   .regular ⟨.polynomial 18,[324, 332, 319, 10, 322, 333, 286],⟨areaIndex (4,5,7),true,(201163/1000000)⟩⟩, .regular ⟨.polynomial 20,[320, 33, 19, 334, 20, 333, 287],⟨areaIndex (5,7,8),true,(175779/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[351, 331, 5, 353, 344, 339, 29],⟨areaIndex (1,3,6),true,(121603/1000000)⟩⟩, .regular ⟨.polynomial 55,[6, 25, 345, 34, 348, 335, 298],⟨areaIndex (1,7,8),true,(22737/200000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 323, 12, 43, 336, 328, 239],⟨areaIndex (1,4,7),true,(12667/62500)⟩⟩, .regular ⟨.polynomial 57,[17, 312, 6, 338, 16, 316, 240],⟨areaIndex (1,4,8),true,(91619/500000)⟩⟩,
   .regular ⟨.polynomial 69,[47, 328, 324, 14, 331, 5, 241],⟨areaIndex (4,7,9),true,(6023/40000)⟩⟩, .regular ⟨.polynomial 26,[318, 23, 331, 7, 22, 308, 291],⟨areaIndex (5,8,9),true,(196641/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[359, 351, 5],⟨areaIndex (0,1,3),true,(307603/1000000)⟩⟩, .regular ⟨.polynomial 58,[303, 354, 29],⟨areaIndex (0,4,8),false,(498063/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(498063/1000000)⟩, ⟨areaIndex (0,1,3),true,(307603/1000000)⟩, ⟨areaIndex (5,8,9),true,(196641/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(6023/40000)⟩, ⟨areaIndex (1,4,8),true,(91619/500000)⟩, ⟨areaIndex (1,4,7),true,(12667/62500)⟩,
   ⟨areaIndex (1,7,8),true,(22737/200000)⟩, ⟨areaIndex (1,3,6),true,(121603/1000000)⟩, ⟨areaIndex (5,7,8),true,(175779/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(201163/1000000)⟩, ⟨areaIndex (3,8,9),true,(20283/200000)⟩, ⟨areaIndex (2,4,8),true,(8173/62500)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 59,[355, 12, 53],⟨areaIndex (0,2,5),true,(39763/125000)⟩⟩, .regular ⟨.polynomial 28,[353, 15, 320],⟨areaIndex (0,3,4),true,(202119/500000)⟩⟩,
   .regular ⟨.polynomial 60,[354, 14, 319],⟨areaIndex (0,3,5),true,(235139/500000)⟩⟩, .regular ⟨.polynomial 29,[44, 345, 19],⟨areaIndex (1,2,3),true,(23911/62500)⟩⟩,
   .regular ⟨.polynomial 30,[45, 9, 336],⟨areaIndex (1,2,4),true,(423411/1000000)⟩⟩, .regular ⟨.polynomial 31,[18, 16, 324],⟨areaIndex (2,3,4),true,(377733/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[251, 19, 323],⟨areaIndex (2,5,8),false,(132007/200000)⟩⟩, .regular ⟨.polynomial 32,[23, 334, 53],⟨areaIndex (2,3,6),true,(365649/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[325, 18, 10],⟨areaIndex (3,5,9),true,(24441/62500)⟩⟩, .support 65 ⟨areaIndex (0,3,5), areaIndex (3,5,7), areaIndex (0,5,7), (105741/100000)⟩ [6, 42] ⟨areaIndex (0,5,7),true,(9681/50000)⟩,
   .regular ⟨.polynomial 41,[6],⟨areaIndex (1,2,5),true,(23911/62500)⟩⟩, .regular ⟨.polynomial 42,[36],⟨areaIndex (3,4,5),false,(147237/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(147237/500000)⟩, ⟨areaIndex (1,2,5),true,(23911/62500)⟩, ⟨areaIndex (0,5,7),true,(9681/50000)⟩,
   ⟨areaIndex (3,5,9),true,(24441/62500)⟩, ⟨areaIndex (2,3,6),true,(365649/1000000)⟩, ⟨areaIndex (2,5,8),false,(132007/200000)⟩,
   ⟨areaIndex (2,3,4),true,(377733/1000000)⟩, ⟨areaIndex (1,2,4),true,(423411/1000000)⟩, ⟨areaIndex (1,2,3),true,(23911/62500)⟩,
   ⟨areaIndex (0,3,5),true,(235139/500000)⟩, ⟨areaIndex (0,3,4),true,(202119/500000)⟩, ⟨areaIndex (0,2,5),true,(39763/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 43,[6],⟨areaIndex (2,4,5),false,(622267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 6,0,4, true⟩,[318, 5, 366, 369, 371, 11],⟨areaIndex (0,4,6),true,(30323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[318, 346, 45, 50, 37, 40, 325],⟨areaIndex (7,8,9),true,(70269/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[52, 34, 364, 371, 366, 349, 327],⟨areaIndex (4,5,6),true,(2629/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[316, 333, 28, 368, 17, 359],⟨areaIndex (1,3,8),true,(108979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[316, 20, 365, 48, 380, 12, 362],⟨areaIndex (1,2,7),true,(15989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[316, 328, 366, 8, 32, 330, 329],⟨areaIndex (4,7,8),true,(106233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[315, 35, 361, 1, 379, 374, 371],⟨areaIndex (0,7,8),true,(216911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[316, 36, 362, 2, 359, 39, 335],⟨areaIndex (6,7,8),true,(123739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[8, 30, 350, 353, 379, 20],⟨areaIndex (0,2,7),true,(75631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 31, 351, 354, 16, 47],⟨areaIndex (2,3,7),true,(20237/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[10, 32, 352, 355, 317, 11],⟨areaIndex (3,4,7),false,(92003/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(92003/200000)⟩, ⟨areaIndex (2,3,7),true,(20237/125000)⟩, ⟨areaIndex (0,2,7),true,(75631/500000)⟩,
   ⟨areaIndex (6,7,8),true,(123739/1000000)⟩, ⟨areaIndex (0,7,8),true,(216911/1000000)⟩, ⟨areaIndex (4,7,8),true,(106233/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(15989/125000)⟩, ⟨areaIndex (1,3,8),true,(108979/1000000)⟩, ⟨areaIndex (4,5,6),true,(2629/15625)⟩,
   ⟨areaIndex (7,8,9),true,(70269/500000)⟩, ⟨areaIndex (0,4,6),true,(30323/250000)⟩, ⟨areaIndex (2,4,5),false,(622267/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 33, 353, 356, 269, 345],⟨areaIndex (3,5,7),false,(621993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[49, 4, 53, 352, 383, 11, 39],⟨areaIndex (0,4,7),true,(135493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[2, 7, 340, 345, 320, 358],⟨areaIndex (2,4,8),false,(167323/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[316, 338, 37, 346, 52, 361, 355],⟨areaIndex (2,5,8),true,(380401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[317, 339, 38, 347, 5, 360, 351],⟨areaIndex (2,7,8),true,(13211/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[318, 340, 39, 348, 46, 13, 44],⟨areaIndex (5,6,8),true,(203347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 38, 344, 347, 365, 358, 353],⟨areaIndex (2,8,9),true,(12081/100000)⟩⟩, .regular ⟨.polynomial 44,[2, 345],⟨areaIndex (2,3,5),true,(352769/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 380, 17],⟨areaIndex (0,8,9),true,(450449/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 38, 365],⟨areaIndex (1,2,4),true,(13237/31250)⟩⟩,
   .regular ⟨.polynomial 47,[16, 40, 5],⟨areaIndex (1,2,8),true,(69457/200000)⟩⟩, .regular ⟨.polynomial 48,[18, 39, 354],⟨areaIndex (1,3,4),true,(385217/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(385217/1000000)⟩, ⟨areaIndex (1,2,8),true,(69457/200000)⟩, ⟨areaIndex (1,2,4),true,(13237/31250)⟩,
   ⟨areaIndex (0,8,9),true,(450449/1000000)⟩, ⟨areaIndex (2,3,5),true,(352769/500000)⟩, ⟨areaIndex (2,8,9),true,(12081/100000)⟩,
   ⟨areaIndex (5,6,8),true,(203347/1000000)⟩, ⟨areaIndex (2,7,8),true,(13211/125000)⟩, ⟨areaIndex (2,5,8),true,(380401/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(167323/500000)⟩, ⟨areaIndex (0,4,7),true,(135493/500000)⟩, ⟨areaIndex (3,5,7),false,(621993/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 49,[363, 7, 15],⟨areaIndex (2,6,8),true,(322427/1000000)⟩⟩, .regular ⟨.polynomial 66,[356, 351, 18],⟨areaIndex (3,4,7),true,(292233/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[355, 353, 8],⟨areaIndex (3,5,6),true,(389347/1000000)⟩⟩, .regular ⟨.polynomial 6,[33, 368, 7, 371, 26],⟨areaIndex (2,3,7),true,(80949/500000)⟩⟩,
   .regular ⟨.polynomial 51,[370, 31, 368, 1, 285],⟨areaIndex (5,6,9),true,(159863/1000000)⟩⟩, .regular ⟨.polynomial 12,[396, 360, 393, 52, 333],⟨areaIndex (0,4,8),true,(682/3125)⟩⟩,
   .regular ⟨.polynomial 12,[397, 361, 394, 53, 42],⟨areaIndex (2,3,8),true,(154003/1000000)⟩⟩, .regular ⟨.polynomial 13,[398, 360, 395, 15, 335],⟨areaIndex (0,5,8),true,(56859/200000)⟩⟩,
   .regular ⟨.polynomial 52,[399, 355, 2, 13, 341],⟨areaIndex (2,4,8),true,(130769/1000000)⟩⟩, .regular ⟨.polynomial 53,[397, 356, 12, 364, 45],⟨areaIndex (3,8,9),true,(50737/500000)⟩⟩,
   .regular ⟨.polynomial 18,[380, 388, 375, 10, 378, 389, 342],⟨areaIndex (4,5,7),true,(201241/1000000)⟩⟩, .regular ⟨.polynomial 20,[376, 30, 18, 390, 19, 389, 343],⟨areaIndex (5,7,8),true,(879/5000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(879/5000)⟩, ⟨areaIndex (4,5,7),true,(201241/1000000)⟩, ⟨areaIndex (3,8,9),true,(50737/500000)⟩,
   ⟨areaIndex (2,4,8),true,(130769/1000000)⟩, ⟨areaIndex (0,5,8),true,(56859/200000)⟩, ⟨areaIndex (2,3,8),true,(154003/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(682/3125)⟩, ⟨areaIndex (5,6,9),true,(159863/1000000)⟩, ⟨areaIndex (2,3,7),true,(80949/500000)⟩,
   ⟨areaIndex (3,5,6),true,(389347/1000000)⟩, ⟨areaIndex (3,4,7),true,(292233/1000000)⟩, ⟨areaIndex (2,6,8),true,(322427/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[407, 387, 5, 409, 400, 395, 85],⟨areaIndex (1,3,6),true,(15201/125000)⟩⟩, .regular ⟨.polynomial 55,[6, 81, 401, 31, 404, 391, 354],⟨areaIndex (1,7,8),true,(11371/100000)⟩⟩,
   .regular ⟨.polynomial 68,[14, 379, 12, 39, 392, 384, 295],⟨areaIndex (1,4,7),true,(101517/500000)⟩⟩, .regular ⟨.polynomial 57,[17, 368, 6, 394, 16, 372, 296],⟨areaIndex (1,4,8),true,(5731/31250)⟩⟩,
   .regular ⟨.polynomial 69,[43, 384, 380, 14, 387, 5, 297],⟨areaIndex (4,7,9),true,(4707/31250)⟩⟩, .regular ⟨.polynomial 26,[374, 22, 387, 7, 21, 364, 347],⟨areaIndex (5,8,9),true,(196683/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[415, 407, 5],⟨areaIndex (0,1,3),true,(38451/125000)⟩⟩, .regular ⟨.polynomial 58,[359, 410, 28],⟨areaIndex (0,4,8),false,(12451/25000)⟩⟩,
   .regular ⟨.polynomial 59,[411, 12, 49],⟨areaIndex (0,2,5),true,(15913/50000)⟩⟩, .regular ⟨.polynomial 29,[39, 399, 17],⟨areaIndex (1,2,3),true,(38281/100000)⟩⟩,
   .regular ⟨.polynomial 30,[40, 7, 390],⟨areaIndex (1,2,4),true,(211973/500000)⟩⟩, .regular ⟨.polynomial 31,[16, 14, 378],⟨areaIndex (2,3,4),true,(94443/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(94443/250000)⟩, ⟨areaIndex (1,2,4),true,(211973/500000)⟩, ⟨areaIndex (1,2,3),true,(38281/100000)⟩,
   ⟨areaIndex (0,2,5),true,(15913/50000)⟩, ⟨areaIndex (0,4,8),false,(12451/25000)⟩, ⟨areaIndex (0,1,3),true,(38451/125000)⟩,
   ⟨areaIndex (5,8,9),true,(196683/1000000)⟩, ⟨areaIndex (4,7,9),true,(4707/31250)⟩, ⟨areaIndex (1,4,8),true,(5731/31250)⟩,
   ⟨areaIndex (1,4,7),true,(101517/500000)⟩, ⟨areaIndex (1,7,8),true,(11371/100000)⟩, ⟨areaIndex (1,3,6),true,(15201/125000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 63,[305, 17, 377],⟨areaIndex (2,5,8),false,(659997/1000000)⟩⟩, .regular ⟨.polynomial 36,[378, 15, 7],⟨areaIndex (3,5,9),true,(391157/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[4],⟨areaIndex (1,2,5),true,(38281/100000)⟩⟩, .regular ⟨.polynomial 42,[31],⟨areaIndex (3,4,5),false,(147231/500000)⟩⟩,
   .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,5),false,(155557/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[369, 397, 39, 43, 32, 34, 376],⟨areaIndex (7,8,9),true,(140561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[103, 29, 415, 422, 417, 400, 378],⟨areaIndex (4,5,6),true,(8413/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,3, false⟩,[367, 384, 23, 419, 12, 410],⟨areaIndex (1,3,8),true,(5449/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[367, 15, 416, 42, 431, 9, 413],⟨areaIndex (1,2,7),true,(127969/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[365, 29, 411, 0, 429, 424, 421],⟨areaIndex (0,7,8),true,(216927/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[366, 30, 412, 1, 409, 33, 385],⟨areaIndex (6,7,8),true,(3867/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[6, 24, 400, 403, 429, 14],⟨areaIndex (0,2,7),true,(30259/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(30259/200000)⟩, ⟨areaIndex (6,7,8),true,(3867/31250)⟩, ⟨areaIndex (0,7,8),true,(216927/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(127969/1000000)⟩, ⟨areaIndex (1,3,8),true,(5449/50000)⟩, ⟨areaIndex (4,5,6),true,(8413/50000)⟩,
   ⟨areaIndex (7,8,9),true,(140561/1000000)⟩, ⟨areaIndex (2,4,5),false,(155557/250000)⟩, ⟨areaIndex (3,4,5),false,(147231/500000)⟩,
   ⟨areaIndex (1,2,5),true,(38281/100000)⟩, ⟨areaIndex (3,5,9),true,(391157/1000000)⟩, ⟨areaIndex (2,5,8),false,(659997/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 25, 401, 404, 12, 40],⟨areaIndex (2,3,7),true,(80957/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[8, 26, 402, 405, 367, 9],⟨areaIndex (3,4,7),false,(115001/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 27, 403, 406, 319, 395],⟨areaIndex (3,5,7),false,(24879/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[99, 4, 46, 402, 433, 61, 33],⟨areaIndex (0,4,7),true,(16937/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[2, 57, 390, 395, 370, 408],⟨areaIndex (2,4,8),false,(4183/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[366, 388, 31, 396, 45, 411, 405],⟨areaIndex (2,5,8),true,(380417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[367, 389, 32, 397, 5, 410, 401],⟨areaIndex (2,7,8),true,(26423/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[368, 390, 33, 398, 40, 12, 38],⟨areaIndex (5,6,8),true,(40763/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 32, 394, 397, 415, 408, 403],⟨areaIndex (2,8,9),true,(120811/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 395],⟨areaIndex (2,3,5),true,(352771/500000)⟩⟩,
   .regular ⟨.polynomial 45,[12, 430, 16],⟨areaIndex (0,8,9),true,(56311/125000)⟩⟩, .regular ⟨.polynomial 46,[14, 32, 415],⟨areaIndex (1,2,4),true,(424003/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(424003/1000000)⟩, ⟨areaIndex (0,8,9),true,(56311/125000)⟩, ⟨areaIndex (2,3,5),true,(352771/500000)⟩,
   ⟨areaIndex (2,8,9),true,(120811/1000000)⟩, ⟨areaIndex (5,6,8),true,(40763/200000)⟩, ⟨areaIndex (2,7,8),true,(26423/250000)⟩,
   ⟨areaIndex (2,5,8),true,(380417/1000000)⟩, ⟨areaIndex (2,4,8),false,(4183/12500)⟩, ⟨areaIndex (0,4,7),true,(16937/62500)⟩,
   ⟨areaIndex (3,5,7),false,(24879/40000)⟩, ⟨areaIndex (3,4,7),false,(115001/250000)⟩, ⟨areaIndex (2,3,7),true,(80957/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[15, 34, 5],⟨areaIndex (1,2,8),true,(347371/1000000)⟩⟩, .regular ⟨.polynomial 48,[17, 33, 404],⟨areaIndex (1,3,4),true,(96343/250000)⟩⟩,
   .regular ⟨.polynomial 49,[413, 7, 15],⟨areaIndex (2,6,8),true,(80609/250000)⟩⟩, .regular ⟨.polynomial 50,[404, 402, 7],⟨areaIndex (3,5,6),true,(77963/200000)⟩⟩,
   .regular ⟨.polynomial 6,[28, 417, 6, 420, 23],⟨areaIndex (2,3,7),true,(32383/200000)⟩⟩, .regular ⟨.polynomial 51,[419, 27, 417, 1, 334],⟨areaIndex (5,6,9),true,(160017/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[445, 409, 442, 45, 34],⟨areaIndex (2,3,8),true,(15401/100000)⟩⟩, .regular ⟨.polynomial 13,[446, 408, 443, 13, 383],⟨areaIndex (0,5,8),true,(284299/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[447, 403, 50, 11, 389],⟨areaIndex (2,4,8),true,(13077/100000)⟩⟩, .regular ⟨.polynomial 53,[445, 404, 10, 412, 37],⟨areaIndex (3,8,9),true,(50743/500000)⟩⟩,
   .regular ⟨.polynomial 70,[1, 409, 7, 413, 386],⟨areaIndex (4,6,8),true,(59961/500000)⟩⟩, .regular ⟨.polynomial 18,[429, 437, 424, 9, 427, 438, 391],⟨areaIndex (4,5,7),true,(100631/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(100631/500000)⟩, ⟨areaIndex (4,6,8),true,(59961/500000)⟩, ⟨areaIndex (3,8,9),true,(50743/500000)⟩,
   ⟨areaIndex (2,4,8),true,(13077/100000)⟩, ⟨areaIndex (0,5,8),true,(284299/1000000)⟩, ⟨areaIndex (2,3,8),true,(15401/100000)⟩,
   ⟨areaIndex (5,6,9),true,(160017/1000000)⟩, ⟨areaIndex (2,3,7),true,(32383/200000)⟩, ⟨areaIndex (3,5,6),true,(77963/200000)⟩,
   ⟨areaIndex (2,6,8),true,(80609/250000)⟩, ⟨areaIndex (1,3,4),true,(96343/250000)⟩, ⟨areaIndex (1,2,8),true,(347371/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 55,[5, 128, 448, 27, 451, 438, 401],⟨areaIndex (1,7,8),true,(56859/500000)⟩⟩, .regular ⟨.polynomial 68,[11, 426, 59, 34, 439, 431, 342],⟨areaIndex (1,4,7),true,(101563/500000)⟩⟩,
   .regular ⟨.polynomial 57,[14, 415, 5, 441, 13, 419, 343],⟨areaIndex (1,4,8),true,(45861/250000)⟩⟩, .regular ⟨.polynomial 69,[37, 431, 427, 61, 434, 3, 344],⟨areaIndex (4,7,9),true,(150637/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[421, 19, 434, 6, 18, 411, 394],⟨areaIndex (5,8,9),true,(196691/1000000)⟩⟩, .regular ⟨.polynomial 58,[405, 456, 24],⟨areaIndex (0,4,8),false,(249017/500000)⟩⟩,
   .regular ⟨.polynomial 59,[457, 10, 41],⟨areaIndex (0,2,5),true,(159151/500000)⟩⟩, .regular ⟨.polynomial 29,[34, 445, 14],⟨areaIndex (1,2,3),true,(95721/250000)⟩⟩,
   .regular ⟨.polynomial 30,[35, 6, 436],⟨areaIndex (1,2,4),true,(84819/200000)⟩⟩, .regular ⟨.polynomial 71,[37, 6, 424],⟨areaIndex (1,3,4),true,(24089/62500)⟩⟩,
   .regular ⟨.polynomial 31,[15, 13, 425],⟨areaIndex (2,3,4),true,(18889/50000)⟩⟩, .regular ⟨.polynomial 72,[426, 422, 12],⟨areaIndex (3,4,6),true,(152961/500000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,4,6),true,(152961/500000)⟩, ⟨areaIndex (2,3,4),true,(18889/50000)⟩, ⟨areaIndex (1,3,4),true,(24089/62500)⟩,
   ⟨areaIndex (1,2,4),true,(84819/200000)⟩, ⟨areaIndex (1,2,3),true,(95721/250000)⟩, ⟨areaIndex (0,2,5),true,(159151/500000)⟩,
   ⟨areaIndex (0,4,8),false,(249017/500000)⟩, ⟨areaIndex (5,8,9),true,(196691/1000000)⟩, ⟨areaIndex (4,7,9),true,(150637/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(45861/250000)⟩, ⟨areaIndex (1,4,7),true,(101563/500000)⟩, ⟨areaIndex (1,7,8),true,(56859/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 36,[425, 14, 7],⟨areaIndex (3,5,9),true,(391177/1000000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (1,2,5),true,(95721/250000)⟩⟩,
   .regular ⟨.polynomial 42,[28],⟨areaIndex (3,4,5),false,(147229/500000)⟩⟩, .regular ⟨.polynomial 43,[4],⟨areaIndex (2,4,5),false,(31111/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[416, 444, 36, 40, 29, 31, 423],⟨areaIndex (7,8,9),true,(70283/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[150, 26, 462, 469, 464, 447, 425],⟨areaIndex (4,5,6),true,(168261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[413, 14, 462, 38, 477, 9, 459],⟨areaIndex (1,2,7),true,(25597/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[411, 26, 457, 0, 475, 470, 467],⟨areaIndex (0,7,8),true,(54233/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[412, 27, 458, 1, 455, 29, 431],⟨areaIndex (6,7,8),true,(24749/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[5, 21, 446, 449, 475, 14],⟨areaIndex (0,2,7),true,(151303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 22, 447, 450, 11, 36],⟨areaIndex (2,3,7),true,(80959/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[7, 23, 448, 451, 413, 8],⟨areaIndex (3,4,7),false,(230001/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(230001/500000)⟩, ⟨areaIndex (2,3,7),true,(80959/500000)⟩, ⟨areaIndex (0,2,7),true,(151303/1000000)⟩,
   ⟨areaIndex (6,7,8),true,(24749/200000)⟩, ⟨areaIndex (0,7,8),true,(54233/250000)⟩, ⟨areaIndex (1,2,7),true,(25597/200000)⟩,
   ⟨areaIndex (4,5,6),true,(168261/1000000)⟩, ⟨areaIndex (7,8,9),true,(70283/500000)⟩, ⟨areaIndex (2,4,5),false,(31111/50000)⟩,
   ⟨areaIndex (3,4,5),false,(147229/500000)⟩, ⟨areaIndex (1,2,5),true,(95721/250000)⟩, ⟨areaIndex (3,5,9),true,(391177/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,6), 7,0,4, true⟩,[144, 3, 41, 447, 478, 106, 78],⟨areaIndex (0,4,7),true,(270993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[1, 102, 435, 440, 415, 453],⟨areaIndex (2,4,8),false,(334639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[411, 433, 28, 441, 34, 8, 32],⟨areaIndex (5,6,8),true,(50999/250000)⟩⟩, .regular ⟨.polynomial 45,[7, 471, 10],⟨areaIndex (0,8,9),true,(225249/500000)⟩⟩,
   .regular ⟨.polynomial 73,[9, 466, 5],⟨areaIndex (1,2,3),true,(382903/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 27, 457],⟨areaIndex (1,2,4),true,(424111/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 29, 47],⟨areaIndex (1,2,8),true,(69479/200000)⟩⟩, .regular ⟨.polynomial 49,[454, 48, 10],⟨areaIndex (2,6,8),true,(322437/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[445, 443, 5],⟨areaIndex (3,5,6),true,(97499/250000)⟩⟩, .regular ⟨.polynomial 51,[459, 20, 457, 0, 374],⟨areaIndex (5,6,9),true,(6403/40000)⟩⟩,
   .regular ⟨.polynomial 12,[485, 449, 482, 37, 28],⟨areaIndex (2,3,8),true,(38503/250000)⟩⟩, .regular ⟨.polynomial 53,[483, 442, 7, 450, 29],⟨areaIndex (3,8,9),true,(101489/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101489/1000000)⟩, ⟨areaIndex (2,3,8),true,(38503/250000)⟩, ⟨areaIndex (5,6,9),true,(6403/40000)⟩,
   ⟨areaIndex (3,5,6),true,(97499/250000)⟩, ⟨areaIndex (2,6,8),true,(322437/1000000)⟩, ⟨areaIndex (1,2,8),true,(69479/200000)⟩,
   ⟨areaIndex (1,2,4),true,(424111/1000000)⟩, ⟨areaIndex (1,2,3),true,(382903/1000000)⟩, ⟨areaIndex (0,8,9),true,(225249/500000)⟩,
   ⟨areaIndex (5,6,8),true,(50999/250000)⟩, ⟨areaIndex (2,4,8),false,(334639/1000000)⟩, ⟨areaIndex (0,4,7),true,(270993/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 18,[466, 474, 461, 26, 464, 475, 428],⟨areaIndex (4,5,7),true,(201269/1000000)⟩⟩, .regular ⟨.polynomial 68,[27, 462, 95, 23, 475, 467, 378],⟨areaIndex (1,4,7),true,(40631/200000)⟩⟩,
   .regular ⟨.polynomial 57,[8, 451, 41, 477, 7, 455, 379],⟨areaIndex (1,4,8),true,(91729/500000)⟩⟩, .regular ⟨.polynomial 23,[498, 449, 490, 477, 495, 16, 430],⟨areaIndex (0,3,7),true,(93589/500000)⟩⟩,
   .regular ⟨.polynomial 69,[27, 468, 464, 98, 471, 3, 381],⟨areaIndex (4,7,9),true,(1883/12500)⟩⟩, .regular ⟨.polynomial 26,[458, 56, 471, 5, 55, 448, 431],⟨areaIndex (5,8,9),true,(196693/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[442, 493, 16],⟨areaIndex (0,4,8),false,(498033/1000000)⟩⟩, .regular ⟨.polynomial 30,[24, 5, 471],⟨areaIndex (1,2,4),true,(21207/50000)⟩⟩,
   .regular ⟨.polynomial 71,[72, 5, 459],⟨areaIndex (1,3,4),true,(192719/500000)⟩⟩, .regular ⟨.polynomial 31,[10, 48, 460],⟨areaIndex (2,3,4),true,(188891/500000)⟩⟩,
   .regular ⟨.polynomial 64,[461, 10, 453],⟨areaIndex (3,4,9),true,(287489/1000000)⟩⟩, .regular ⟨.polynomial 36,[460, 11, 5],⟨areaIndex (3,5,9),true,(195591/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(195591/500000)⟩, ⟨areaIndex (3,4,9),true,(287489/1000000)⟩, ⟨areaIndex (2,3,4),true,(188891/500000)⟩,
   ⟨areaIndex (1,3,4),true,(192719/500000)⟩, ⟨areaIndex (1,2,4),true,(21207/50000)⟩, ⟨areaIndex (0,4,8),false,(498033/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(196693/1000000)⟩, ⟨areaIndex (4,7,9),true,(1883/12500)⟩, ⟨areaIndex (0,3,7),true,(93589/500000)⟩,
   ⟨areaIndex (1,4,8),true,(91729/500000)⟩, ⟨areaIndex (1,4,7),true,(40631/200000)⟩, ⟨areaIndex (4,5,7),true,(201269/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 41,[19],⟨areaIndex (1,2,5),true,(382903/1000000)⟩⟩, .regular ⟨.polynomial 43,[3],⟨areaIndex (2,4,5),false,(311109/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[450, 478, 25, 28, 22, 65, 457],⟨areaIndex (7,8,9),true,(140567/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 6,4,5, false⟩,[184, 19, 496, 503, 498, 481, 459],⟨areaIndex (4,5,6),true,(84131/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[447, 11, 496, 27, 511, 8, 493],⟨areaIndex (1,2,7),true,(12799/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[445, 30, 491, 0, 509, 504, 501],⟨areaIndex (0,7,8),true,(216933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 17, 479, 482, 8, 68],⟨areaIndex (2,3,7),true,(161919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 18, 480, 483, 396, 472],⟨areaIndex (3,5,7),false,(62197/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[6, 19, 481, 484, 487, 9, 8],⟨areaIndex (3,7,9),true,(166637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[442, 464, 21, 472, 2, 485, 476],⟨areaIndex (2,7,8),true,(105693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[443, 465, 22, 473, 25, 6, 24],⟨areaIndex (5,6,8),true,(102033/500000)⟩⟩, .regular ⟨.polynomial 74,[19, 503, 2],⟨areaIndex (0,3,9),true,(89363/200000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(89363/200000)⟩, ⟨areaIndex (5,6,8),true,(102033/500000)⟩, ⟨areaIndex (2,7,8),true,(105693/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(166637/1000000)⟩, ⟨areaIndex (3,5,7),false,(62197/100000)⟩, ⟨areaIndex (2,3,7),true,(161919/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(216933/1000000)⟩, ⟨areaIndex (1,2,7),true,(12799/100000)⟩, ⟨areaIndex (4,5,6),true,(84131/500000)⟩,
   ⟨areaIndex (7,8,9),true,(140567/1000000)⟩, ⟨areaIndex (2,4,5),false,(311109/500000)⟩, ⟨areaIndex (1,2,5),true,(382903/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 45,[6, 504, 9],⟨areaIndex (0,8,9),true,(901/2000)⟩⟩, .regular ⟨.polynomial 49,[484, 3, 40],⟨areaIndex (2,6,8),true,(161219/500000)⟩⟩,
   .regular ⟨.polynomial 50,[475, 473, 3],⟨areaIndex (3,5,6),true,(195033/500000)⟩⟩, .regular ⟨.polynomial 51,[489, 15, 487, 0, 404],⟨areaIndex (5,6,9),true,(160097/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[515, 479, 512, 67, 21],⟨areaIndex (2,3,8),true,(154013/1000000)⟩⟩, .regular ⟨.polynomial 53,[513, 472, 4, 480, 22],⟨areaIndex (3,8,9),true,(10149/100000)⟩⟩,
   .regular ⟨.polynomial 68,[21, 491, 124, 17, 504, 496, 407],⟨areaIndex (1,4,7),true,(203163/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 0, 495],⟨areaIndex (1,2,4),true,(424153/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[3, 71, 483],⟨areaIndex (2,3,4),true,(377783/1000000)⟩⟩, .regular ⟨.polynomial 64,[484, 3, 476],⟨areaIndex (3,4,9),true,(28749/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[465, 29, 514, 45, 529, 2, 511],⟨areaIndex (1,2,7),true,(127991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,6,8, true⟩,[463, 16, 509, 0, 506, 9, 482],⟨areaIndex (6,7,8),true,(61873/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (6,7,8),true,(61873/500000)⟩, ⟨areaIndex (1,2,7),true,(127991/1000000)⟩, ⟨areaIndex (3,4,9),true,(28749/100000)⟩,
   ⟨areaIndex (2,3,4),true,(377783/1000000)⟩, ⟨areaIndex (1,2,4),true,(424153/1000000)⟩, ⟨areaIndex (1,4,7),true,(203163/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(10149/100000)⟩, ⟨areaIndex (2,3,8),true,(154013/1000000)⟩, ⟨areaIndex (5,6,9),true,(160097/1000000)⟩,
   ⟨areaIndex (3,5,6),true,(195033/500000)⟩, ⟨areaIndex (2,6,8),true,(161219/500000)⟩, ⟨areaIndex (0,8,9),true,(901/2000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,6, false⟩,[457, 479, 6, 487, 9, 20, 8],⟨areaIndex (5,6,8),true,(51023/250000)⟩⟩, .regular ⟨.polynomial 49,[496, 15, 1],⟨areaIndex (2,6,8),true,(322439/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[487, 485, 1],⟨areaIndex (3,5,6),true,(97523/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,6),true,(97523/250000)⟩, ⟨areaIndex (2,6,8),true,(322439/1000000)⟩, ⟨areaIndex (5,6,8),true,(51023/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(347/500)⟩, ⟨areaIndex (0,3,6),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(89363/200000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(377783/1000000)⟩, ⟨areaIndex (2,3,6),false,(164017/250000)⟩, ⟨areaIndex (2,3,8),true,(154013/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,6,8),true,(322439/1000000)⟩, ⟨areaIndex (2,7,8),true,(105693/1000000)⟩,
   ⟨areaIndex (3,4,6),true,(152961/500000)⟩, ⟨areaIndex (3,4,7),true,(292233/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(28749/100000)⟩, ⟨areaIndex (3,5,6),true,(97523/250000)⟩, ⟨areaIndex (3,5,7),false,(62197/100000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(10149/100000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hsub : exported.all (state38.contains) = true := by decide +kernel
  intro e he
  exact hb39 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhmStage0
