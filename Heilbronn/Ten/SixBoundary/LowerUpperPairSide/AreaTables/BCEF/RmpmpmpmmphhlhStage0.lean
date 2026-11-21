module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmpmmpHHLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(358691/1000000)), ((21139/200000),(201211/500000)), ((519591/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((1606061/2000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(32847/62500)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   Bracket.fact (0,2,6) true, Bracket.fact (1,6,8) false, Bracket.fact (1,6,7) false,
   Bracket.fact (3,6,7) true, Bracket.fact (4,6,7) true, Bracket.fact (6,7,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(719555960259/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(148862313/250000000)⟩, ⟨areaIndex (1,5,9),false,(94630292359/100000000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,3),false,(842067603293/1000000000000)⟩,
   ⟨areaIndex (0,1,5),false,(177093245907/500000000000)⟩, ⟨areaIndex (6,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,6,7),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,6,7),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,6),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(59046004663/200000000000)⟩,
   ⟨areaIndex (1,4,5),true,(33621293533/100000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,6),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(723765639871/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(133411157517/500000000000)⟩,
   ⟨areaIndex (0,5,7),true,(185784565703/1000000000000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(118524017081/250000000000)⟩, ⟨areaIndex (0,2,3),true,(186243552509/500000000000)⟩, ⟨areaIndex (0,1,8),true,(56332454203/500000000000)⟩,
   ⟨areaIndex (0,1,6),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (148862313/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (94630292359/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (36016456467/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (177093245907/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (59046004663/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (33621293533/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (133411157517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (185784565703/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (118524017081/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (186243552509/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (56332454203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (7005143639/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 2 4 6 7

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 3 7 0 1 2 4

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 0 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 1 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 4 8 2 3 5 9

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 7 8 1 3 4 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 8 9 2 3 4 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .affine (0,2,7,8)

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (1,2,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,3,4,8)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (2,4,6,7)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (3,5,7,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (3,5,8,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def terms21 : SignedPoly := [((1),[(0,1,5)]), ((-1),[(1,5,9)]), ((-93/125),[])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.domain.quad_checked hs (q := (0,1,9,5)) (ps := [6, 7]) (by decide +kernel)
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Nine.QuadrilateralHull.quadArea,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms23 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation27 : Relation := .fan (0,2,8) 7

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (1,3,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (3,5,7) 8

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 1 3 2 5 7 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 1 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 3 5 0 2 4 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 4 7 2 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,4,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,3,4,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,4) 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (0,4,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 5 1 2 4 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,2,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,3) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,3,6) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (2,6,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨3,2,4,6,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 56, 24],⟨areaIndex (0,3,5),true,(226411/500000)⟩⟩, .regular ⟨.polynomial 1,[58, 55, 18],⟨areaIndex (0,5,9),true,(46473/125000)⟩⟩,
   .regular ⟨.polynomial 2,[65, 36, 64, 38, 5],⟨areaIndex (0,2,7),true,(48667/500000)⟩⟩, .regular ⟨.polynomial 3,[44, 37, 43, 39, 6],⟨areaIndex (2,3,7),true,(31439/250000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 28, 64, 53, 15],⟨areaIndex (1,3,8),true,(23643/250000)⟩⟩, .regular ⟨.polynomial 5,[69, 29, 65, 45, 16],⟨areaIndex (2,3,8),true,(11269/100000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 53, 40, 56, 42, 55, 14],⟨areaIndex (4,5,7),true,(195983/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 54, 39, 57, 43, 55, 15],⟨areaIndex (4,6,7),true,(96213/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[77, 35, 71, 55, 75, 4, 15],⟨areaIndex (0,3,7),true,(7061/62500)⟩⟩, .regular ⟨.polynomial 9,[8, 27, 7, 35, 68, 29, 9],⟨areaIndex (0,4,8),true,(126071/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[59, 28, 54, 36, 56, 30, 10],⟨areaIndex (1,4,8),true,(148277/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 29, 44, 37, 50, 31, 11],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(148277/1000000)⟩, ⟨areaIndex (0,4,8),true,(126071/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(7061/62500)⟩, ⟨areaIndex (4,6,7),true,(96213/1000000)⟩, ⟨areaIndex (4,5,7),true,(195983/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(11269/100000)⟩, ⟨areaIndex (1,3,8),true,(23643/250000)⟩, ⟨areaIndex (2,3,7),true,(31439/250000)⟩,
   ⟨areaIndex (0,2,7),true,(48667/500000)⟩, ⟨areaIndex (0,5,9),true,(46473/125000)⟩, ⟨areaIndex (0,3,5),true,(226411/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[40, 55, 57, 34, 61, 31, 18],⟨areaIndex (5,7,8),true,(74429/500000)⟩⟩, .regular ⟨.polynomial 13,[41, 42, 51, 34, 53, 31, 17],⟨areaIndex (5,8,9),true,(184259/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[11, 69, 45],⟨areaIndex (0,2,8),true,(141667/500000)⟩⟩, .regular ⟨.polynomial 15,[75, 5, 41],⟨areaIndex (0,3,4),true,(312071/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[68, 63, 12],⟨areaIndex (1,2,3),true,(77939/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 5, 43],⟨areaIndex (2,3,4),true,(65493/200000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 50, 10],⟨areaIndex (2,4,6),true,(282213/1000000)⟩⟩, .regular ⟨.polynomial 19,[43, 41, 6],⟨areaIndex (3,5,7),true,(167429/500000)⟩⟩,
   .regular ⟨.polynomial 20,[44, 41, 6],⟨areaIndex (3,5,9),true,(370259/1000000)⟩⟩, .regular ⟨.polynomial 21,[36],⟨areaIndex (1,5,9),true,(389813/1000000)⟩⟩,
   .support 22 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [47, 24] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(77939/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(77939/250000)⟩, ⟨areaIndex (3,7,9),true,(149283/1000000)⟩, ⟨areaIndex (1,5,9),true,(389813/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(370259/1000000)⟩, ⟨areaIndex (3,5,7),true,(167429/500000)⟩, ⟨areaIndex (2,4,6),true,(282213/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(65493/200000)⟩, ⟨areaIndex (1,2,3),true,(77939/250000)⟩, ⟨areaIndex (0,3,4),true,(312071/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(141667/500000)⟩, ⟨areaIndex (5,8,9),true,(184259/1000000)⟩, ⟨areaIndex (5,7,8),true,(74429/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(134507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,5), 6,2,3, true⟩,[39, 61, 84, 87, 40, 1],⟨areaIndex (2,3,6),false,(158101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[37, 4, 81, 18, 96, 10, 78],⟨areaIndex (1,2,7),true,(23769/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[36, 24, 75, 0, 95, 91, 12],⟨areaIndex (0,4,7),true,(53577/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[37, 25, 76, 1, 94, 14, 89],⟨areaIndex (0,7,8),true,(122069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[38, 26, 77, 2, 6, 79],⟨areaIndex (1,5,7),true,(165719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[36, 48, 73, 0, 20, 51, 49],⟨areaIndex (4,7,8),true,(1538/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,6), 7,0,1, false⟩,[5, 55, 64, 28, 101, 100, 98],⟨areaIndex (0,1,7),true,(51103/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[7, 26, 67, 69, 96, 95],⟨areaIndex (0,2,7),true,(5207/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[8, 27, 68, 70, 16, 74],⟨areaIndex (2,3,7),true,(141251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[9, 28, 69, 71, 10, 63],⟨areaIndex (3,5,7),false,(128659/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(128659/200000)⟩, ⟨areaIndex (2,3,7),true,(141251/1000000)⟩, ⟨areaIndex (0,2,7),true,(5207/50000)⟩,
   ⟨areaIndex (0,1,7),true,(51103/500000)⟩, ⟨areaIndex (4,7,8),true,(1538/15625)⟩, ⟨areaIndex (1,5,7),true,(165719/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(122069/1000000)⟩, ⟨areaIndex (0,4,7),true,(53577/250000)⟩, ⟨areaIndex (1,2,7),true,(23769/200000)⟩,
   ⟨areaIndex (2,3,6),false,(158101/200000)⟩, ⟨areaIndex (2,4,5),false,(134507/200000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 29, 70, 72, 75, 61, 15],⟨areaIndex (3,7,9),true,(7853/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[38, 55, 58, 63, 77, 75, 70],⟨areaIndex (2,5,8),true,(376383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[39, 56, 59, 64, 3, 74, 68],⟨areaIndex (2,7,8),true,(50943/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[40, 57, 60, 65, 19, 32, 56],⟨areaIndex (5,7,8),true,(156511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 0, 62, 64, 80, 5],⟨areaIndex (2,3,8),true,(483/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[5, 1, 63, 65, 80, 74, 71],⟨areaIndex (2,8,9),true,(119889/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 64],⟨areaIndex (2,3,5),true,(87717/125000)⟩⟩, .regular ⟨.polynomial 27,[9, 13, 4],⟨areaIndex (0,2,8),true,(65619/200000)⟩⟩,
   .regular ⟨.polynomial 28,[91, 86, 7],⟨areaIndex (1,3,9),true,(17153/50000)⟩⟩, .regular ⟨.polynomial 29,[4, 33, 71],⟨areaIndex (2,3,4),true,(13421/40000)⟩⟩,
   .regular ⟨.polynomial 30,[72, 68, 14],⟨areaIndex (3,4,7),true,(17777/62500)⟩⟩, .regular ⟨.polynomial 31,[71, 69, 7],⟨areaIndex (3,5,7),true,(342511/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(342511/1000000)⟩, ⟨areaIndex (3,4,7),true,(17777/62500)⟩, ⟨areaIndex (2,3,4),true,(13421/40000)⟩,
   ⟨areaIndex (1,3,9),true,(17153/50000)⟩, ⟨areaIndex (0,2,8),true,(65619/200000)⟩, ⟨areaIndex (2,3,5),true,(87717/125000)⟩,
   ⟨areaIndex (2,8,9),true,(119889/1000000)⟩, ⟨areaIndex (2,3,8),true,(483/4000)⟩, ⟨areaIndex (5,7,8),true,(156511/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50943/500000)⟩, ⟨areaIndex (2,5,8),true,(376383/1000000)⟩, ⟨areaIndex (3,7,9),true,(7853/50000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 3,[2, 82, 5, 84, 22],⟨areaIndex (2,3,7),true,(28687/200000)⟩⟩, .regular ⟨.polynomial 32,[6, 71, 0, 73, 13],⟨areaIndex (2,3,8),true,(15273/125000)⟩⟩,
   .regular ⟨.polynomial 33,[26, 2, 99, 84, 25],⟨areaIndex (1,5,7),true,(9597/50000)⟩⟩, .regular ⟨.polynomial 7,[32, 98, 83, 101, 87, 99, 59],⟨areaIndex (4,6,7),true,(24161/250000)⟩⟩,
   .regular ⟨.polynomial 34,[86, 47, 13, 101, 14, 99, 60],⟨areaIndex (5,7,8),true,(84683/500000)⟩⟩, .regular ⟨.polynomial 35,[121, 89, 100, 116, 20, 7, 60],⟨areaIndex (0,3,7),true,(7597/62500)⟩⟩,
   .regular ⟨.polynomial 36,[104, 88, 7, 30, 101, 92, 29],⟨areaIndex (1,4,7),true,(21689/125000)⟩⟩, .regular ⟨.polynomial 37,[118, 79, 43, 54, 11, 83, 30],⟨areaIndex (0,4,8),true,(143049/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[35, 92, 89, 9, 95, 49, 31],⟨areaIndex (4,7,9),true,(145553/1000000)⟩⟩, .regular ⟨.polynomial 10,[106, 75, 35, 83, 12, 77, 57],⟨areaIndex (1,4,8),true,(166399/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 76, 91, 84, 97, 78, 58],⟨areaIndex (2,4,8),true,(61329/500000)⟩⟩, .regular ⟨.polynomial 13,[87, 17, 97, 80, 16, 77, 63],⟨areaIndex (5,8,9),true,(189667/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(189667/1000000)⟩, ⟨areaIndex (2,4,8),true,(61329/500000)⟩, ⟨areaIndex (1,4,8),true,(166399/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(145553/1000000)⟩, ⟨areaIndex (0,4,8),true,(143049/1000000)⟩, ⟨areaIndex (1,4,7),true,(21689/125000)⟩,
   ⟨areaIndex (0,3,7),true,(7597/62500)⟩, ⟨areaIndex (5,7,8),true,(84683/500000)⟩, ⟨areaIndex (4,6,7),true,(24161/250000)⟩,
   ⟨areaIndex (1,5,7),true,(9597/50000)⟩, ⟨areaIndex (2,3,8),true,(15273/125000)⟩, ⟨areaIndex (2,3,7),true,(28687/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 15,[120, 4, 86],⟨areaIndex (0,3,4),true,(329049/1000000)⟩⟩, .regular ⟨.polynomial 39,[32, 115, 4],⟨areaIndex (0,4,9),true,(452861/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[34, 109, 13],⟨areaIndex (1,2,3),true,(4441/12500)⟩⟩, .regular ⟨.polynomial 40,[58, 5, 89],⟨areaIndex (1,3,4),true,(353971/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 5, 90],⟨areaIndex (2,3,4),true,(168921/500000)⟩⟩, .regular ⟨.polynomial 18,[101, 97, 13],⟨areaIndex (2,4,6),true,(70661/250000)⟩⟩,
   .regular ⟨.polynomial 19,[90, 88, 13],⟨areaIndex (3,5,7),true,(177683/500000)⟩⟩, .regular ⟨.polynomial 20,[91, 88, 7],⟨areaIndex (3,5,9),true,(375667/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(4441/12500)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(331079/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[82, 96, 14, 130, 37, 117, 15],⟨areaIndex (1,7,8),true,(52553/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[81, 34, 125, 17, 140, 8, 122],⟨areaIndex (1,2,7),true,(30997/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(30997/250000)⟩, ⟨areaIndex (1,7,8),true,(52553/500000)⟩, ⟨areaIndex (2,4,5),false,(331079/500000)⟩,
   ⟨areaIndex (1,2,5),true,(4441/12500)⟩, ⟨areaIndex (3,5,9),true,(375667/1000000)⟩, ⟨areaIndex (3,5,7),true,(177683/500000)⟩,
   ⟨areaIndex (2,4,6),true,(70661/250000)⟩, ⟨areaIndex (2,3,4),true,(168921/500000)⟩, ⟨areaIndex (1,3,4),true,(353971/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4441/12500)⟩, ⟨areaIndex (0,4,9),true,(452861/1000000)⟩, ⟨areaIndex (0,3,4),true,(329049/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[80, 23, 119, 0, 139, 135, 11],⟨areaIndex (0,4,7),true,(27327/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[78, 90, 115, 22, 15, 93, 91],⟨areaIndex (4,7,8),true,(100213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[49, 7, 108, 25, 5, 123],⟨areaIndex (1,5,7),true,(213411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 68, 109, 111, 10, 32],⟨areaIndex (2,3,7),true,(18251/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 69, 110, 112, 51, 104],⟨areaIndex (3,5,7),false,(639163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[78, 95, 98, 103, 16, 15],⟨areaIndex (0,4,8),true,(18001/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[79, 96, 99, 104, 35, 116, 111],⟨areaIndex (2,5,8),true,(23613/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[80, 97, 100, 105, 3, 115, 109],⟨areaIndex (2,7,8),true,(51381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 27, 102, 104, 37, 4],⟨areaIndex (2,3,8),true,(123349/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 28, 103, 105, 120, 114, 111],⟨areaIndex (2,8,9),true,(120063/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 104],⟨areaIndex (2,3,5),true,(175653/250000)⟩⟩, .regular ⟨.polynomial 41,[143, 5, 109],⟨areaIndex (0,3,4),true,(41251/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(41251/125000)⟩, ⟨areaIndex (2,3,5),true,(175653/250000)⟩, ⟨areaIndex (2,8,9),true,(120063/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(123349/1000000)⟩, ⟨areaIndex (2,7,8),true,(51381/500000)⟩, ⟨areaIndex (2,5,8),true,(23613/62500)⟩,
   ⟨areaIndex (0,4,8),true,(18001/125000)⟩, ⟨areaIndex (3,5,7),false,(639163/1000000)⟩, ⟨areaIndex (2,3,7),true,(18251/125000)⟩,
   ⟨areaIndex (1,5,7),true,(213411/1000000)⟩, ⟨areaIndex (4,7,8),true,(100213/1000000)⟩, ⟨areaIndex (0,4,7),true,(27327/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 42,[11, 138, 27],⟨areaIndex (0,4,9),true,(457169/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 30, 121],⟨areaIndex (1,2,4),true,(781/2000)⟩⟩,
   .regular ⟨.polynomial 44,[14, 15, 6],⟨areaIndex (1,2,8),true,(20741/62500)⟩⟩, .regular ⟨.polynomial 29,[6, 28, 113],⟨areaIndex (2,3,4),true,(339007/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[114, 110, 14],⟨areaIndex (3,4,7),true,(286213/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 123, 6, 125, 19],⟨areaIndex (2,3,7),true,(29259/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 112, 0, 114, 13],⟨areaIndex (2,3,8),true,(61759/500000)⟩⟩, .regular ⟨.polynomial 45,[7, 109, 6, 117, 92],⟨areaIndex (0,4,8),true,(72489/500000)⟩⟩,
   .regular ⟨.polynomial 6,[130, 139, 126, 28, 128, 141, 100],⟨areaIndex (4,5,7),true,(98527/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 140, 125, 29, 129, 141, 101],⟨areaIndex (4,6,7),true,(24443/250000)⟩⟩,
   .regular ⟨.polynomial 34,[128, 89, 14, 143, 15, 141, 102],⟨areaIndex (5,7,8),true,(170471/1000000)⟩⟩, .regular ⟨.polynomial 36,[31, 129, 6, 26, 142, 133, 70],⟨areaIndex (1,4,7),true,(94339/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(94339/500000)⟩, ⟨areaIndex (5,7,8),true,(170471/1000000)⟩, ⟨areaIndex (4,6,7),true,(24443/250000)⟩,
   ⟨areaIndex (4,5,7),true,(98527/500000)⟩, ⟨areaIndex (0,4,8),true,(72489/500000)⟩, ⟨areaIndex (2,3,8),true,(61759/500000)⟩,
   ⟨areaIndex (2,3,7),true,(29259/200000)⟩, ⟨areaIndex (3,4,7),true,(286213/1000000)⟩, ⟨areaIndex (2,3,4),true,(339007/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(20741/62500)⟩, ⟨areaIndex (1,2,4),true,(781/2000)⟩, ⟨areaIndex (0,4,9),true,(457169/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 46,[10, 120, 37, 145, 9, 124, 71],⟨areaIndex (1,4,8),true,(34389/200000)⟩⟩, .regular ⟨.polynomial 38,[29, 133, 130, 8, 136, 4, 72],⟨areaIndex (4,7,9),true,(29353/200000)⟩⟩,
   .regular ⟨.polynomial 11,[15, 116, 131, 124, 137, 118, 98],⟨areaIndex (2,4,8),true,(61379/500000)⟩⟩, .regular ⟨.polynomial 13,[127, 17, 137, 120, 16, 117, 103],⟨areaIndex (5,8,9),true,(189831/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[160, 8, 126],⟨areaIndex (0,3,4),true,(165489/500000)⟩⟩, .regular ⟨.polynomial 39,[28, 155, 3],⟨areaIndex (0,4,9),true,(458381/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 149, 12],⟨areaIndex (1,2,3),true,(363283/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 7, 139],⟨areaIndex (1,2,4),true,(202833/500000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 7, 130],⟨areaIndex (1,3,4),true,(359517/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 6, 131],⟨areaIndex (2,3,4),true,(84819/250000)⟩⟩,
   .regular ⟨.polynomial 18,[142, 138, 12],⟨areaIndex (2,4,6),true,(70943/250000)⟩⟩, .regular ⟨.polynomial 19,[131, 129, 12],⟨areaIndex (3,5,7),true,(356471/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(356471/1000000)⟩, ⟨areaIndex (2,4,6),true,(70943/250000)⟩, ⟨areaIndex (2,3,4),true,(84819/250000)⟩,
   ⟨areaIndex (1,3,4),true,(359517/1000000)⟩, ⟨areaIndex (1,2,4),true,(202833/500000)⟩, ⟨areaIndex (1,2,3),true,(363283/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(458381/1000000)⟩, ⟨areaIndex (0,3,4),true,(165489/500000)⟩, ⟨areaIndex (5,8,9),true,(189831/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(61379/500000)⟩, ⟨areaIndex (4,7,9),true,(29353/200000)⟩, ⟨areaIndex (1,4,8),true,(34389/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 20,[132, 129, 8],⟨areaIndex (3,5,9),true,(375831/1000000)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(363283/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(165181/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[123, 137, 19, 171, 78, 158, 15],⟨areaIndex (1,7,8),true,(107153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[121, 14, 166, 39, 181, 8, 163],⟨areaIndex (1,2,7),true,(126037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[121, 23, 160, 0, 180, 176, 12],⟨areaIndex (0,4,7),true,(54881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[119, 131, 156, 39, 17, 134, 132],⟨areaIndex (4,7,8),true,(50379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[90, 7, 149, 25, 5, 164],⟨areaIndex (1,5,7),true,(21699/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 23, 150, 152, 10, 33],⟨areaIndex (2,3,7),true,(2933/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 24, 151, 153, 92, 145],⟨areaIndex (3,5,7),false,(638581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[119, 136, 139, 144, 17, 16],⟨areaIndex (0,4,8),true,(7269/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[120, 137, 140, 145, 36, 157, 152],⟨areaIndex (2,5,8),true,(377969/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(377969/1000000)⟩, ⟨areaIndex (0,4,8),true,(7269/50000)⟩, ⟨areaIndex (3,5,7),false,(638581/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(2933/20000)⟩, ⟨areaIndex (1,5,7),true,(21699/100000)⟩, ⟨areaIndex (4,7,8),true,(50379/500000)⟩,
   ⟨areaIndex (0,4,7),true,(54881/250000)⟩, ⟨areaIndex (1,2,7),true,(126037/1000000)⟩, ⟨areaIndex (1,7,8),true,(107153/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(165181/250000)⟩, ⟨areaIndex (1,2,5),true,(363283/1000000)⟩, ⟨areaIndex (3,5,9),true,(375831/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[121, 138, 141, 146, 3, 156, 150],⟨areaIndex (2,7,8),true,(643/6250)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 26, 143, 145, 38, 4],⟨areaIndex (2,3,8),true,(61841/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 27, 144, 146, 161, 155, 152],⟨areaIndex (2,8,9),true,(15011/125000)⟩⟩, .regular ⟨.polynomial 26,[2, 145],⟨areaIndex (2,3,5),true,(70273/100000)⟩⟩,
   .regular ⟨.polynomial 41,[184, 5, 150],⟨areaIndex (0,3,4),true,(16569/50000)⟩⟩, .regular ⟨.polynomial 42,[11, 179, 27],⟨areaIndex (0,4,9),true,(459289/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 30, 162],⟨areaIndex (1,2,4),true,(81543/200000)⟩⟩, .regular ⟨.polynomial 44,[14, 15, 6],⟨areaIndex (1,2,8),true,(33607/100000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 29, 154],⟨areaIndex (2,3,4),true,(4243/12500)⟩⟩, .regular ⟨.polynomial 30,[155, 151, 14],⟨areaIndex (3,4,7),true,(143379/500000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 164, 6, 166, 19],⟨areaIndex (2,3,7),true,(14669/100000)⟩⟩, .regular ⟨.polynomial 32,[7, 153, 0, 155, 13],⟨areaIndex (2,3,8),true,(24741/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24741/200000)⟩, ⟨areaIndex (2,3,7),true,(14669/100000)⟩, ⟨areaIndex (3,4,7),true,(143379/500000)⟩,
   ⟨areaIndex (2,3,4),true,(4243/12500)⟩, ⟨areaIndex (1,2,8),true,(33607/100000)⟩, ⟨areaIndex (1,2,4),true,(81543/200000)⟩,
   ⟨areaIndex (0,4,9),true,(459289/1000000)⟩, ⟨areaIndex (0,3,4),true,(16569/50000)⟩, ⟨areaIndex (2,3,5),true,(70273/100000)⟩,
   ⟨areaIndex (2,8,9),true,(15011/125000)⟩, ⟨areaIndex (2,3,8),true,(61841/500000)⟩, ⟨areaIndex (2,7,8),true,(643/6250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 45,[7, 150, 6, 158, 133],⟨areaIndex (0,4,8),true,(145621/1000000)⟩⟩, .regular ⟨.polynomial 6,[171, 180, 167, 28, 169, 182, 141],⟨areaIndex (4,5,7),true,(197797/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[27, 181, 166, 29, 170, 182, 142],⟨areaIndex (4,6,7),true,(49333/500000)⟩⟩, .regular ⟨.polynomial 34,[169, 130, 14, 184, 15, 182, 143],⟨areaIndex (5,7,8),true,(34123/200000)⟩⟩,
   .regular ⟨.polynomial 36,[31, 170, 6, 26, 183, 174, 111],⟨areaIndex (1,4,7),true,(19199/100000)⟩⟩, .regular ⟨.polynomial 46,[10, 161, 38, 186, 9, 165, 112],⟨areaIndex (1,4,8),true,(87111/500000)⟩⟩,
   .regular ⟨.polynomial 38,[29, 174, 171, 8, 177, 4, 113],⟨areaIndex (4,7,9),true,(73513/500000)⟩⟩, .regular ⟨.polynomial 11,[15, 157, 172, 165, 178, 159, 139],⟨areaIndex (2,4,8),true,(30693/250000)⟩⟩,
   .regular ⟨.polynomial 13,[168, 17, 178, 161, 16, 158, 144],⟨areaIndex (5,8,9),true,(189853/1000000)⟩⟩, .regular ⟨.polynomial 15,[201, 8, 167],⟨areaIndex (0,3,4),true,(331621/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 196, 3],⟨areaIndex (0,4,9),true,(9191/20000)⟩⟩, .regular ⟨.polynomial 16,[30, 190, 12],⟨areaIndex (1,2,3),true,(365727/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(365727/1000000)⟩, ⟨areaIndex (0,4,9),true,(9191/20000)⟩, ⟨areaIndex (0,3,4),true,(331621/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(189853/1000000)⟩, ⟨areaIndex (2,4,8),true,(30693/250000)⟩, ⟨areaIndex (4,7,9),true,(73513/500000)⟩,
   ⟨areaIndex (1,4,8),true,(87111/500000)⟩, ⟨areaIndex (1,4,7),true,(19199/100000)⟩, ⟨areaIndex (5,7,8),true,(34123/200000)⟩,
   ⟨areaIndex (4,6,7),true,(49333/500000)⟩, ⟨areaIndex (4,5,7),true,(197797/1000000)⟩, ⟨areaIndex (0,4,8),true,(145621/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[31, 7, 180],⟨areaIndex (1,2,4),true,(411027/1000000)⟩⟩, .regular ⟨.polynomial 40,[140, 7, 171],⟨areaIndex (1,3,4),true,(180897/500000)⟩⟩,
   .regular ⟨.polynomial 17,[14, 6, 172],⟨areaIndex (2,3,4),true,(339477/1000000)⟩⟩, .regular ⟨.polynomial 18,[183, 179, 12],⟨areaIndex (2,4,6),true,(142333/500000)⟩⟩,
   .regular ⟨.polynomial 19,[172, 170, 12],⟨areaIndex (3,5,7),true,(71323/200000)⟩⟩, .regular ⟨.polynomial 20,[173, 170, 8],⟨areaIndex (3,5,9),true,(375853/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(365727/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(660523/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[164, 178, 19, 212, 119, 199, 15],⟨areaIndex (1,7,8),true,(269/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[162, 14, 207, 39, 222, 8, 204],⟨areaIndex (1,2,7),true,(31651/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[162, 23, 201, 0, 221, 217, 12],⟨areaIndex (0,4,7),true,(219797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[160, 172, 197, 39, 17, 175, 173],⟨areaIndex (4,7,8),true,(50491/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(50491/500000)⟩, ⟨areaIndex (0,4,7),true,(219797/1000000)⟩, ⟨areaIndex (1,2,7),true,(31651/250000)⟩,
   ⟨areaIndex (1,7,8),true,(269/2500)⟩, ⟨areaIndex (2,4,5),false,(660523/1000000)⟩, ⟨areaIndex (1,2,5),true,(365727/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(375853/1000000)⟩, ⟨areaIndex (3,5,7),true,(71323/200000)⟩, ⟨areaIndex (2,4,6),true,(142333/500000)⟩,
   ⟨areaIndex (2,3,4),true,(339477/1000000)⟩, ⟨areaIndex (1,3,4),true,(180897/500000)⟩, ⟨areaIndex (1,2,4),true,(411027/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[131, 7, 190, 25, 5, 205],⟨areaIndex (1,5,7),true,(27251/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 23, 191, 193, 10, 33],⟨areaIndex (2,3,7),true,(7337/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 24, 192, 194, 133, 186],⟨areaIndex (3,5,7),false,(1277/2000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[160, 177, 180, 185, 17, 16],⟨areaIndex (0,4,8),true,(145713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[161, 178, 181, 186, 36, 198, 193],⟨areaIndex (2,5,8),true,(377991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[162, 179, 182, 187, 3, 197, 191],⟨areaIndex (2,7,8),true,(102897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 26, 184, 186, 38, 4],⟨areaIndex (2,3,8),true,(7733/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 27, 185, 187, 202, 196, 193],⟨areaIndex (2,8,9),true,(120091/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2, 186],⟨areaIndex (2,3,5),true,(702747/1000000)⟩⟩, .regular ⟨.polynomial 41,[225, 5, 191],⟨areaIndex (0,3,4),true,(331713/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 220, 27],⟨areaIndex (0,4,9),true,(459823/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 30, 203],⟨areaIndex (1,2,4),true,(205797/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(205797/500000)⟩, ⟨areaIndex (0,4,9),true,(459823/1000000)⟩, ⟨areaIndex (0,3,4),true,(331713/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(702747/1000000)⟩, ⟨areaIndex (2,8,9),true,(120091/1000000)⟩, ⟨areaIndex (2,3,8),true,(7733/62500)⟩,
   ⟨areaIndex (2,7,8),true,(102897/1000000)⟩, ⟨areaIndex (2,5,8),true,(377991/1000000)⟩, ⟨areaIndex (0,4,8),true,(145713/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(1277/2000)⟩, ⟨areaIndex (2,3,7),true,(7337/50000)⟩, ⟨areaIndex (1,5,7),true,(27251/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 44,[14, 15, 6],⟨areaIndex (1,2,8),true,(337101/1000000)⟩⟩, .regular ⟨.polynomial 29,[6, 29, 195],⟨areaIndex (2,3,4),true,(679/2000)⟩⟩,
   .regular ⟨.polynomial 30,[196, 192, 14],⟨areaIndex (3,4,7),true,(143491/500000)⟩⟩, .regular ⟨.polynomial 3,[1, 205, 6, 207, 19],⟨areaIndex (2,3,7),true,(29349/200000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 194, 0, 196, 13],⟨areaIndex (2,3,8),true,(123731/1000000)⟩⟩, .regular ⟨.polynomial 45,[7, 191, 6, 199, 174],⟨areaIndex (0,4,8),true,(145781/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[212, 221, 208, 28, 210, 223, 182],⟨areaIndex (4,5,7),true,(99051/500000)⟩⟩, .regular ⟨.polynomial 7,[27, 222, 207, 29, 211, 223, 183],⟨areaIndex (4,6,7),true,(99091/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[210, 171, 14, 225, 15, 223, 184],⟨areaIndex (5,7,8),true,(42659/250000)⟩⟩, .regular ⟨.polynomial 36,[31, 211, 6, 26, 224, 215, 152],⟨areaIndex (1,4,7),true,(193087/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[10, 202, 38, 227, 9, 206, 153],⟨areaIndex (1,4,8),true,(174737/1000000)⟩⟩, .regular ⟨.polynomial 38,[29, 215, 212, 8, 218, 4, 154],⟨areaIndex (4,7,9),true,(18391/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(18391/125000)⟩, ⟨areaIndex (1,4,8),true,(174737/1000000)⟩, ⟨areaIndex (1,4,7),true,(193087/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(42659/250000)⟩, ⟨areaIndex (4,6,7),true,(99091/1000000)⟩, ⟨areaIndex (4,5,7),true,(99051/500000)⟩,
   ⟨areaIndex (0,4,8),true,(145781/1000000)⟩, ⟨areaIndex (2,3,8),true,(123731/1000000)⟩, ⟨areaIndex (2,3,7),true,(29349/200000)⟩,
   ⟨areaIndex (3,4,7),true,(143491/500000)⟩, ⟨areaIndex (2,3,4),true,(679/2000)⟩, ⟨areaIndex (1,2,8),true,(337101/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 11,[15, 198, 213, 206, 219, 200, 180],⟨areaIndex (2,4,8),true,(61387/500000)⟩⟩, .regular ⟨.polynomial 13,[209, 17, 219, 202, 16, 199, 185],⟨areaIndex (5,8,9),true,(5933/31250)⟩⟩,
   .regular ⟨.polynomial 15,[242, 8, 208],⟨areaIndex (0,3,4),true,(331781/1000000)⟩⟩, .regular ⟨.polynomial 39,[28, 237, 3],⟨areaIndex (0,4,9),true,(18397/40000)⟩⟩,
   .regular ⟨.polynomial 16,[30, 231, 12],⟨areaIndex (1,2,3),true,(366349/1000000)⟩⟩, .regular ⟨.polynomial 47,[31, 7, 221],⟨areaIndex (1,2,4),true,(412691/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[181, 7, 212],⟨areaIndex (1,3,4),true,(362309/1000000)⟩⟩, .regular ⟨.polynomial 17,[14, 6, 213],⟨areaIndex (2,3,4),true,(67901/200000)⟩⟩,
   .regular ⟨.polynomial 18,[224, 220, 12],⟨areaIndex (2,4,6),true,(285091/1000000)⟩⟩, .regular ⟨.polynomial 19,[213, 211, 12],⟨areaIndex (3,5,7),true,(89159/250000)⟩⟩,
   .regular ⟨.polynomial 20,[214, 211, 8],⟨areaIndex (3,5,9),true,(23491/62500)⟩⟩, .regular ⟨.polynomial 23,[6],⟨areaIndex (1,2,5),true,(366349/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(366349/1000000)⟩, ⟨areaIndex (3,5,9),true,(23491/62500)⟩, ⟨areaIndex (3,5,7),true,(89159/250000)⟩,
   ⟨areaIndex (2,4,6),true,(285091/1000000)⟩, ⟨areaIndex (2,3,4),true,(67901/200000)⟩, ⟨areaIndex (1,3,4),true,(362309/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(412691/1000000)⟩, ⟨areaIndex (1,2,3),true,(366349/1000000)⟩, ⟨areaIndex (0,4,9),true,(18397/40000)⟩,
   ⟨areaIndex (0,3,4),true,(331781/1000000)⟩, ⟨areaIndex (5,8,9),true,(5933/31250)⟩, ⟨areaIndex (2,4,8),true,(61387/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(132099/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[205, 219, 19, 253, 160, 240, 15],⟨areaIndex (1,7,8),true,(26937/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[203, 14, 248, 39, 263, 8, 245],⟨areaIndex (1,2,7),true,(6339/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[203, 23, 242, 0, 262, 258, 12],⟨areaIndex (0,4,7),true,(1759/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[201, 213, 238, 39, 17, 216, 214],⟨areaIndex (4,7,8),true,(12629/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[172, 7, 231, 25, 5, 246],⟨areaIndex (1,5,7),true,(218261/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 23, 232, 234, 10, 33],⟨areaIndex (2,3,7),true,(2293/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 24, 233, 235, 174, 227],⟨areaIndex (3,5,7),false,(79811/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[201, 218, 221, 226, 17, 16],⟨areaIndex (0,4,8),true,(36453/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[202, 219, 222, 227, 36, 239, 234],⟨areaIndex (2,5,8),true,(188997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[203, 220, 223, 228, 3, 238, 232],⟨areaIndex (2,7,8),true,(102899/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 26, 225, 227, 38, 4],⟨areaIndex (2,3,8),true,(24747/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(24747/200000)⟩, ⟨areaIndex (2,7,8),true,(102899/1000000)⟩, ⟨areaIndex (2,5,8),true,(188997/500000)⟩,
   ⟨areaIndex (0,4,8),true,(36453/250000)⟩, ⟨areaIndex (3,5,7),false,(79811/125000)⟩, ⟨areaIndex (2,3,7),true,(2293/15625)⟩,
   ⟨areaIndex (1,5,7),true,(218261/1000000)⟩, ⟨areaIndex (4,7,8),true,(12629/125000)⟩, ⟨areaIndex (0,4,7),true,(1759/8000)⟩,
   ⟨areaIndex (1,2,7),true,(6339/50000)⟩, ⟨areaIndex (1,7,8),true,(26937/250000)⟩, ⟨areaIndex (2,4,5),false,(132099/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 27, 226, 228, 243, 237, 234],⟨areaIndex (2,8,9),true,(30023/250000)⟩⟩, .regular ⟨.polynomial 26,[2, 227],⟨areaIndex (2,3,5),true,(702749/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[266, 5, 232],⟨areaIndex (0,3,4),true,(82953/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 261, 27],⟨areaIndex (0,4,9),true,(460003/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 30, 244],⟨areaIndex (1,2,4),true,(412867/1000000)⟩⟩, .regular ⟨.polynomial 44,[14, 15, 6],⟨areaIndex (1,2,8),true,(337427/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 29, 236],⟨areaIndex (2,3,4),true,(339509/1000000)⟩⟩, .regular ⟨.polynomial 30,[237, 233, 14],⟨areaIndex (3,4,7),true,(35879/125000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 246, 6, 248, 19],⟨areaIndex (2,3,7),true,(146753/1000000)⟩⟩, .regular ⟨.polynomial 45,[6, 231, 5, 239, 214],⟨areaIndex (0,4,8),true,(18229/125000)⟩⟩,
   .regular ⟨.polynomial 6,[252, 261, 248, 27, 250, 263, 222],⟨areaIndex (4,5,7),true,(198171/1000000)⟩⟩, .regular ⟨.polynomial 7,[26, 262, 247, 28, 251, 263, 223],⟨areaIndex (4,6,7),true,(99217/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (4,6,7),true,(99217/1000000)⟩, ⟨areaIndex (4,5,7),true,(198171/1000000)⟩, ⟨areaIndex (0,4,8),true,(18229/125000)⟩,
   ⟨areaIndex (2,3,7),true,(146753/1000000)⟩, ⟨areaIndex (3,4,7),true,(35879/125000)⟩, ⟨areaIndex (2,3,4),true,(339509/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(337427/1000000)⟩, ⟨areaIndex (1,2,4),true,(412867/1000000)⟩, ⟨areaIndex (0,4,9),true,(460003/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(82953/250000)⟩, ⟨areaIndex (2,3,5),true,(702749/1000000)⟩, ⟨areaIndex (2,8,9),true,(30023/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 34,[250, 211, 13, 265, 14, 263, 224],⟨areaIndex (5,7,8),true,(85319/500000)⟩⟩, .regular ⟨.polynomial 36,[30, 251, 5, 25, 264, 255, 192],⟨areaIndex (1,4,7),true,(193357/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 242, 37, 267, 8, 246, 193],⟨areaIndex (1,4,8),true,(87451/500000)⟩⟩, .regular ⟨.polynomial 38,[28, 255, 252, 7, 258, 4, 194],⟨areaIndex (4,7,9),true,(147151/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[248, 15, 258, 241, 14, 238, 224],⟨areaIndex (5,8,9),true,(189857/1000000)⟩⟩, .regular ⟨.polynomial 15,[281, 7, 247],⟨areaIndex (0,3,4),true,(41479/125000)⟩⟩,
   .regular ⟨.polynomial 39,[26, 276, 2],⟨areaIndex (0,4,9),true,(230013/500000)⟩⟩, .regular ⟨.polynomial 16,[28, 270, 10],⟨areaIndex (1,2,3),true,(366533/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[29, 6, 260],⟨areaIndex (1,2,4),true,(413137/1000000)⟩⟩, .regular ⟨.polynomial 40,[220, 6, 251],⟨areaIndex (1,3,4),true,(181237/500000)⟩⟩,
   .regular ⟨.polynomial 18,[262, 258, 10],⟨areaIndex (2,4,6),true,(285217/1000000)⟩⟩, .regular ⟨.polynomial 19,[251, 249, 10],⟨areaIndex (3,5,7),true,(178319/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(178319/500000)⟩, ⟨areaIndex (2,4,6),true,(285217/1000000)⟩, ⟨areaIndex (1,3,4),true,(181237/500000)⟩,
   ⟨areaIndex (1,2,4),true,(413137/1000000)⟩, ⟨areaIndex (1,2,3),true,(366533/1000000)⟩, ⟨areaIndex (0,4,9),true,(230013/500000)⟩,
   ⟨areaIndex (0,3,4),true,(41479/125000)⟩, ⟨areaIndex (5,8,9),true,(189857/1000000)⟩, ⟨areaIndex (4,7,9),true,(147151/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(87451/500000)⟩, ⟨areaIndex (1,4,7),true,(193357/1000000)⟩, ⟨areaIndex (5,7,8),true,(85319/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 20,[252, 249, 7],⟨areaIndex (3,5,9),true,(375857/1000000)⟩⟩, .regular ⟨.polynomial 23,[5],⟨areaIndex (1,2,5),true,(366533/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (2,4,5),false,(660491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[243, 257, 17, 291, 198, 278, 13],⟨areaIndex (1,7,8),true,(13473/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[241, 12, 286, 36, 301, 7, 283],⟨areaIndex (1,2,7),true,(126827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[241, 20, 280, 0, 300, 296, 11],⟨areaIndex (0,4,7),true,(219897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[239, 251, 276, 36, 15, 254, 252],⟨areaIndex (4,7,8),true,(101049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[210, 7, 269, 22, 5, 284],⟨areaIndex (1,5,7),true,(109167/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[5, 21, 270, 272, 25, 30],⟨areaIndex (2,3,7),true,(73377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[6, 22, 271, 273, 212, 265],⟨areaIndex (3,5,7),false,(638487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[239, 256, 259, 264, 16, 15],⟨areaIndex (0,4,8),true,(1823/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[240, 257, 260, 265, 2, 275, 269],⟨areaIndex (2,7,8),true,(1029/10000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(1029/10000)⟩, ⟨areaIndex (0,4,8),true,(1823/12500)⟩, ⟨areaIndex (3,5,7),false,(638487/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(73377/500000)⟩, ⟨areaIndex (1,5,7),true,(109167/500000)⟩, ⟨areaIndex (4,7,8),true,(101049/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(219897/1000000)⟩, ⟨areaIndex (1,2,7),true,(126827/1000000)⟩, ⟨areaIndex (1,7,8),true,(13473/125000)⟩,
   ⟨areaIndex (2,4,5),false,(660491/1000000)⟩, ⟨areaIndex (1,2,5),true,(366533/1000000)⟩, ⟨areaIndex (3,5,9),true,(375857/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[0, 262],⟨areaIndex (2,3,5),true,(2811/4000)⟩⟩, .regular ⟨.polynomial 41,[301, 2, 267],⟨areaIndex (0,3,4),true,(1037/3125)⟩⟩,
   .regular ⟨.polynomial 42,[8, 296, 22],⟨areaIndex (0,4,9),true,(28753/62500)⟩⟩, .regular ⟨.polynomial 48,[10, 290, 6],⟨areaIndex (1,2,3),true,(366581/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[11, 26, 280],⟨areaIndex (1,2,4),true,(6456/15625)⟩⟩, .regular ⟨.polynomial 44,[12, 13, 5],⟨areaIndex (1,2,8),true,(337511/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 278, 269],⟨areaIndex (2,3,6),true,(166377/500000)⟩⟩, .regular ⟨.polynomial 50,[279, 7, 263],⟨areaIndex (2,6,8),true,(2889/10000)⟩⟩,
   .regular ⟨.polynomial 30,[274, 270, 13],⟨areaIndex (3,4,7),true,(287049/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 271, 12, 273, 11],⟨areaIndex (2,3,8),true,(15467/125000)⟩⟩,
   .regular ⟨.polynomial 45,[8, 268, 7, 276, 251],⟨areaIndex (0,4,8),true,(29169/200000)⟩⟩, .regular ⟨.polynomial 6,[289, 298, 285, 25, 287, 300, 259],⟨areaIndex (4,5,7),true,(198193/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(198193/1000000)⟩, ⟨areaIndex (0,4,8),true,(29169/200000)⟩, ⟨areaIndex (2,3,8),true,(15467/125000)⟩,
   ⟨areaIndex (3,4,7),true,(287049/1000000)⟩, ⟨areaIndex (2,6,8),true,(2889/10000)⟩, ⟨areaIndex (2,3,6),true,(166377/500000)⟩,
   ⟨areaIndex (1,2,8),true,(337511/1000000)⟩, ⟨areaIndex (1,2,4),true,(6456/15625)⟩, ⟨areaIndex (1,2,3),true,(366581/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(28753/62500)⟩, ⟨areaIndex (0,3,4),true,(1037/3125)⟩, ⟨areaIndex (2,3,5),true,(2811/4000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 7,[25, 299, 284, 26, 288, 300, 260],⟨areaIndex (4,6,7),true,(12407/125000)⟩⟩, .regular ⟨.polynomial 34,[287, 248, 13, 302, 51, 300, 261],⟨areaIndex (5,7,8),true,(170639/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 288, 5, 24, 301, 292, 229],⟨areaIndex (1,4,7),true,(193439/1000000)⟩⟩, .regular ⟨.polynomial 46,[10, 279, 74, 304, 9, 283, 230],⟨areaIndex (1,4,8),true,(5467/31250)⟩⟩,
   .regular ⟨.polynomial 38,[27, 292, 289, 7, 295, 4, 231],⟨areaIndex (4,7,9),true,(147159/1000000)⟩⟩, .regular ⟨.polynomial 15,[317, 6, 283],⟨areaIndex (0,3,4),true,(66369/200000)⟩⟩,
   .regular ⟨.polynomial 39,[24, 312, 1],⟨areaIndex (0,4,9),true,(57507/125000)⟩⟩, .regular ⟨.polynomial 47,[26, 4, 295],⟨areaIndex (1,2,4),true,(206633/500000)⟩⟩,
   .regular ⟨.polynomial 40,[255, 4, 286],⟨areaIndex (1,3,4),true,(90629/250000)⟩⟩, .regular ⟨.polynomial 17,[11, 80, 287],⟨areaIndex (2,3,4),true,(33951/100000)⟩⟩,
   .regular ⟨.polynomial 18,[298, 294, 9],⟨areaIndex (2,4,6),true,(35657/125000)⟩⟩, .regular ⟨.polynomial 19,[287, 285, 9],⟨areaIndex (3,5,7),true,(356639/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(356639/1000000)⟩, ⟨areaIndex (2,4,6),true,(35657/125000)⟩, ⟨areaIndex (2,3,4),true,(33951/100000)⟩,
   ⟨areaIndex (1,3,4),true,(90629/250000)⟩, ⟨areaIndex (1,2,4),true,(206633/500000)⟩, ⟨areaIndex (0,4,9),true,(57507/125000)⟩,
   ⟨areaIndex (0,3,4),true,(66369/200000)⟩, ⟨areaIndex (4,7,9),true,(147159/1000000)⟩, ⟨areaIndex (1,4,8),true,(5467/31250)⟩,
   ⟨areaIndex (1,4,7),true,(193439/1000000)⟩, ⟨areaIndex (5,7,8),true,(170639/1000000)⟩, ⟨areaIndex (4,6,7),true,(12407/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 23,[20],⟨areaIndex (1,2,5),true,(366581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,5), 6,3,4, false⟩,[278, 300, 323, 326, 7, 3, 293],⟨areaIndex (3,4,6),true,(75587/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[278, 292, 15, 326, 233, 313, 11],⟨areaIndex (1,7,8),true,(21559/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[276, 10, 321, 33, 336, 7, 318],⟨areaIndex (1,2,7),true,(126841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[276, 31, 315, 0, 335, 331, 10],⟨areaIndex (0,4,7),true,(3436/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[274, 286, 311, 33, 13, 289, 287],⟨areaIndex (4,7,8),true,(101053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[245, 6, 304, 33, 5, 319],⟨areaIndex (1,5,7),true,(109177/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[272, 289, 292, 297, 13, 12],⟨areaIndex (0,4,8),true,(18231/125000)⟩⟩,
   .regular ⟨.polynomial 41,[332, 0, 298],⟨areaIndex (0,3,4),true,(41481/125000)⟩⟩, .regular ⟨.polynomial 42,[4, 327, 16],⟨areaIndex (0,4,9),true,(460063/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[6, 321, 37],⟨areaIndex (1,2,3),true,(73319/200000)⟩⟩, .regular ⟨.polynomial 43,[7, 20, 311],⟨areaIndex (1,2,4),true,(2583/6250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(2583/6250)⟩, ⟨areaIndex (1,2,3),true,(73319/200000)⟩, ⟨areaIndex (0,4,9),true,(460063/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(41481/125000)⟩, ⟨areaIndex (0,4,8),true,(18231/125000)⟩, ⟨areaIndex (1,5,7),true,(109177/500000)⟩,
   ⟨areaIndex (4,7,8),true,(101053/1000000)⟩, ⟨areaIndex (0,4,7),true,(3436/15625)⟩, ⟨areaIndex (1,2,7),true,(126841/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(21559/200000)⟩, ⟨areaIndex (3,4,6),true,(75587/500000)⟩, ⟨areaIndex (1,2,5),true,(366581/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 44,[8, 9, 36],⟨areaIndex (1,2,8),true,(5274/15625)⟩⟩, .regular ⟨.polynomial 30,[303, 299, 7],⟨areaIndex (3,4,7),true,(287053/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[31, 303, 317, 12, 282],⟨areaIndex (3,6,9),true,(44881/250000)⟩⟩, .regular ⟨.polynomial 45,[6, 297, 5, 305, 280],⟨areaIndex (0,4,8),true,(2917/20000)⟩⟩,
   .regular ⟨.polynomial 6,[318, 327, 314, 19, 316, 329, 288],⟨areaIndex (4,5,7),true,(198199/1000000)⟩⟩, .regular ⟨.polynomial 7,[18, 328, 313, 20, 317, 329, 289],⟨areaIndex (4,6,7),true,(99267/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[21, 316, 4, 17, 329, 320, 257],⟨areaIndex (1,4,7),true,(9673/50000)⟩⟩, .regular ⟨.polynomial 46,[7, 307, 102, 332, 6, 311, 258],⟨areaIndex (1,4,8),true,(43739/250000)⟩⟩,
   .regular ⟨.polynomial 38,[55, 320, 317, 6, 323, 3, 259],⟨areaIndex (4,7,9),true,(3679/25000)⟩⟩, .regular ⟨.polynomial 15,[345, 5, 311],⟨areaIndex (0,3,4),true,(6637/20000)⟩⟩,
   .regular ⟨.polynomial 47,[18, 3, 322],⟨areaIndex (1,2,4),true,(413301/1000000)⟩⟩, .regular ⟨.polynomial 40,[282, 3, 313],⟨areaIndex (1,3,4),true,(11329/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(11329/31250)⟩, ⟨areaIndex (1,2,4),true,(413301/1000000)⟩, ⟨areaIndex (0,3,4),true,(6637/20000)⟩,
   ⟨areaIndex (4,7,9),true,(3679/25000)⟩, ⟨areaIndex (1,4,8),true,(43739/250000)⟩, ⟨areaIndex (1,4,7),true,(9673/50000)⟩,
   ⟨areaIndex (4,6,7),true,(99267/1000000)⟩, ⟨areaIndex (4,5,7),true,(198199/1000000)⟩, ⟨areaIndex (0,4,8),true,(2917/20000)⟩,
   ⟨areaIndex (3,6,9),true,(44881/250000)⟩, ⟨areaIndex (3,4,7),true,(287053/1000000)⟩, ⟨areaIndex (1,2,8),true,(5274/15625)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[324, 320, 6],⟨areaIndex (2,4,6),true,(285267/1000000)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (1,2,5),true,(73319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[302, 316, 10, 350, 257, 337, 7],⟨areaIndex (1,7,8),true,(53899/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[300, 6, 345, 22, 360, 4, 342],⟨areaIndex (1,2,7),true,(31711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[300, 55, 339, 0, 359, 355, 6],⟨areaIndex (0,4,7),true,(43981/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[298, 310, 335, 22, 9, 313, 311],⟨areaIndex (4,7,8),true,(50527/500000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 11, 330],⟨areaIndex (1,2,4),true,(51663/125000)⟩⟩, .regular ⟨.polynomial 44,[3, 4, 55],⟨areaIndex (1,2,8),true,(168771/500000)⟩⟩,
   .regular ⟨.polynomial 30,[322, 318, 2],⟨areaIndex (3,4,7),true,(143527/500000)⟩⟩, .regular ⟨.polynomial 6,[335, 344, 331, 9, 333, 346, 305],⟨areaIndex (4,5,7),true,(198201/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[9, 345, 330, 10, 334, 346, 306],⟨areaIndex (4,6,7),true,(9927/100000)⟩⟩, .regular ⟨.polynomial 36,[11, 333, 2, 9, 346, 337, 274],⟨areaIndex (1,4,7),true,(96733/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(96733/500000)⟩, ⟨areaIndex (4,6,7),true,(9927/100000)⟩, ⟨areaIndex (4,5,7),true,(198201/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(143527/500000)⟩, ⟨areaIndex (1,2,8),true,(168771/500000)⟩, ⟨areaIndex (1,2,4),true,(51663/125000)⟩,
   ⟨areaIndex (4,7,8),true,(50527/500000)⟩, ⟨areaIndex (0,4,7),true,(43981/200000)⟩, ⟨areaIndex (1,2,7),true,(31711/250000)⟩,
   ⟨areaIndex (1,7,8),true,(53899/500000)⟩, ⟨areaIndex (1,2,5),true,(73319/200000)⟩, ⟨areaIndex (2,4,6),true,(285267/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[5, 324, 119, 349, 4, 328, 275],⟨areaIndex (1,4,8),true,(174959/1000000)⟩⟩, .regular ⟨.polynomial 38,[72, 337, 334, 4, 340, 3, 276],⟨areaIndex (4,7,9),true,(147161/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 2, 338],⟨areaIndex (1,2,4),true,(41331/100000)⟩⟩, .regular ⟨.polynomial 40,[298, 2, 329],⟨areaIndex (1,3,4),true,(362531/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[340, 336, 5],⟨areaIndex (2,4,6),true,(28527/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[317, 331, 25, 365, 272, 352, 5],⟨areaIndex (1,7,8),true,(107799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[315, 4, 360, 13, 375, 3, 357],⟨areaIndex (1,2,7),true,(25369/200000)⟩⟩, .regular ⟨.polynomial 44,[0, 1, 67],⟨areaIndex (1,2,8),true,(42193/125000)⟩⟩,
   .regular ⟨.polynomial 7,[3, 355, 340, 4, 344, 356, 316],⟨areaIndex (4,6,7),true,(99271/1000000)⟩⟩, .regular ⟨.polynomial 18,[345, 341, 0],⟨areaIndex (2,4,6),true,(285271/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,4,6),true,(285271/1000000)⟩, ⟨areaIndex (4,6,7),true,(99271/1000000)⟩, ⟨areaIndex (1,2,8),true,(42193/125000)⟩,
   ⟨areaIndex (1,2,7),true,(25369/200000)⟩, ⟨areaIndex (1,7,8),true,(107799/1000000)⟩, ⟨areaIndex (2,4,6),true,(28527/100000)⟩,
   ⟨areaIndex (1,3,4),true,(362531/1000000)⟩, ⟨areaIndex (1,2,4),true,(41331/100000)⟩, ⟨areaIndex (4,7,9),true,(147161/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(174959/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,6),true,(93/1000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(42193/125000)⟩, ⟨areaIndex (2,3,6),true,(166377/500000)⟩, ⟨areaIndex (2,4,6),true,(285271/1000000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,6,8),true,(2889/10000)⟩, ⟨areaIndex (3,4,7),true,(143527/500000)⟩,
   ⟨areaIndex (3,6,9),true,(44881/250000)⟩]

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
  have hsub : exported.all (state25.contains) = true := by decide +kernel
  intro e he
  exact hb26 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhlhStage0
