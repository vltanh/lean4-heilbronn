module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHH-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(599173/1000000)), ((21139/200000),(201211/500000)), ((519591/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(65699/125000)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (3,4,9),false,(100991001513/200000000000)⟩, ⟨areaIndex (3,4,7),false,(95125324113/200000000000)⟩,
   ⟨areaIndex (2,4,5),false,(379648460259/500000000000)⟩, ⟨areaIndex (2,3,8),false,(70292596961/200000000000)⟩, ⟨areaIndex (2,3,4),false,(148862313/250000000)⟩,
   ⟨areaIndex (1,5,9),false,(94630292359/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(68918030451/100000000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(4658152851/25000000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,4),true,(110898573343/250000000000)⟩, ⟨areaIndex (0,2,3),true,(186243552509/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(7005143639/50000000000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (379648460259/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (4658152851/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (606061/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (110898573343/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def relation0 : Relation := .fan (1,5,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 1 3 0 5 7 9

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 1 3 2 5 7 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 2 4 0 3 5 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 3 7 0 1 2 4

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 4 8 1 3 5 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 2 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 8 9 2 3 4 5

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .affine (0,3,4,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (0,3,5,8)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (0,5,7,9)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (3,5,7,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (3,5,8,9)

def clause17 : Clause := [(relation17.index facts false).getD []]

def terms18 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms20 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms21 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation25 : Relation := .fan (0,3,4) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,4,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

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

def relation33 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 4 0 1 3 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 5 1 3 4 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 7 2 3 5 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,4,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,2,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 3 5 1 2 4 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,3,4,8)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,2,3) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   clause18_holds S hbox hs,
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 14],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 1,[37, 31, 36, 33, 4],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 2,[54, 22, 51, 37, 6],⟨areaIndex (0,3,5),true,(282201/1000000)⟩⟩, .regular ⟨.polynomial 2,[55, 23, 52, 38, 15],⟨areaIndex (2,3,8),true,(11269/100000)⟩⟩,
   .regular ⟨.polynomial 3,[55, 26, 54, 35, 9],⟨areaIndex (0,4,8),true,(56429/500000)⟩⟩, .regular ⟨.polynomial 4,[19, 60, 51, 47, 52, 46, 12],⟨areaIndex (0,5,7),true,(139553/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[36, 46, 33, 48, 35, 47, 15],⟨areaIndex (5,7,8),true,(26213/200000)⟩⟩, .regular ⟨.polynomial 6,[4, 38, 27, 58, 56, 40, 12],⟨areaIndex (0,5,8),true,(1747/10000)⟩⟩,
   .regular ⟨.polynomial 7,[64, 31, 59, 49, 62, 6, 16],⟨areaIndex (0,3,7),true,(27033/250000)⟩⟩, .regular ⟨.polynomial 8,[51, 24, 8, 31, 48, 25, 9],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩,
   .regular ⟨.polynomial 9,[45, 25, 38, 32, 44, 26, 10],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 10,[35, 36, 44, 29, 46, 26, 16],⟨areaIndex (5,8,9),true,(184259/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(184259/1000000)⟩, ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(5329/40000)⟩,
   ⟨areaIndex (0,3,7),true,(27033/250000)⟩, ⟨areaIndex (0,5,8),true,(1747/10000)⟩, ⟨areaIndex (5,7,8),true,(26213/200000)⟩,
   ⟨areaIndex (0,5,7),true,(139553/1000000)⟩, ⟨areaIndex (0,4,8),true,(56429/500000)⟩, ⟨areaIndex (2,3,8),true,(11269/100000)⟩,
   ⟨areaIndex (0,3,5),true,(282201/1000000)⟩, ⟨areaIndex (2,3,7),true,(59587/500000)⟩, ⟨areaIndex (1,5,9),true,(281171/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[61, 7, 34],⟨areaIndex (0,3,4),true,(149429/500000)⟩⟩, .regular ⟨.polynomial 12,[62, 5, 33],⟨areaIndex (0,3,5),true,(3607/10000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 60, 28],⟨areaIndex (0,5,9),true,(325553/1000000)⟩⟩, .regular ⟨.polynomial 14,[60, 56, 13],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩,
   .regular ⟨.polynomial 15,[12, 5, 38],⟨areaIndex (2,3,4),true,(65493/200000)⟩⟩, .regular ⟨.polynomial 16,[37, 36, 10],⟨areaIndex (3,5,7),true,(63413/200000)⟩⟩,
   .regular ⟨.polynomial 17,[38, 36, 6],⟨areaIndex (3,5,9),true,(370259/1000000)⟩⟩, .regular ⟨.polynomial 18,[43],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .support 19 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [43, 21] ⟨areaIndex (4,7,9),true,(35321/250000)⟩, .support 20 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [42, 23] ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 22,[47],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152587/500000)⟩, ⟨areaIndex (3,7,9),true,(149283/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(35321/250000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(370259/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(63413/200000)⟩, ⟨areaIndex (2,3,4),true,(65493/200000)⟩, ⟨areaIndex (1,2,3),true,(152587/500000)⟩,
   ⟨areaIndex (0,5,9),true,(325553/1000000)⟩, ⟨areaIndex (0,3,5),true,(3607/10000)⟩, ⟨areaIndex (0,3,4),true,(149429/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7],⟨areaIndex (2,4,5),false,(134507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[36, 3, 71, 16, 81, 9, 69],⟨areaIndex (1,2,7),true,(29517/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[35, 24, 67, 0, 80, 77, 13],⟨areaIndex (0,4,7),true,(10389/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,1,5, true⟩,[36, 25, 68, 1, 4, 69],⟨areaIndex (1,5,7),true,(72001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[34, 42, 65, 0, 18, 44, 43],⟨areaIndex (4,7,8),true,(96953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[34, 51, 18, 25, 80, 16],⟨areaIndex (0,4,8),true,(130401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[6, 12, 60, 28, 86, 85, 83],⟨areaIndex (0,1,7),true,(101023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[7, 13, 61, 29, 8, 73],⟨areaIndex (1,5,7),true,(21103/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 49, 62, 64, 15, 67],⟨areaIndex (2,3,7),true,(141251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[8, 50, 63, 65, 9, 57],⟨areaIndex (3,5,7),false,(128659/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 51, 64, 66, 68, 55, 15],⟨areaIndex (3,7,9),true,(7853/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[36, 50, 53, 57, 21, 83, 20],⟨areaIndex (0,5,8),true,(92567/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(92567/500000)⟩, ⟨areaIndex (3,7,9),true,(7853/50000)⟩, ⟨areaIndex (3,5,7),false,(128659/200000)⟩,
   ⟨areaIndex (2,3,7),true,(141251/1000000)⟩, ⟨areaIndex (1,5,7),true,(21103/125000)⟩, ⟨areaIndex (0,1,7),true,(101023/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(130401/1000000)⟩, ⟨areaIndex (4,7,8),true,(96953/1000000)⟩, ⟨areaIndex (1,5,7),true,(72001/500000)⟩,
   ⟨areaIndex (0,4,7),true,(10389/50000)⟩, ⟨areaIndex (1,2,7),true,(29517/250000)⟩, ⟨areaIndex (2,4,5),false,(134507/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[37, 51, 54, 58, 71, 69, 64],⟨areaIndex (2,5,8),true,(376383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[38, 52, 55, 59, 4, 69, 63],⟨areaIndex (2,7,8),true,(50943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[39, 53, 56, 60, 20, 55, 52],⟨areaIndex (5,7,8),true,(30291/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[5, 0, 58, 59, 74, 6],⟨areaIndex (2,3,8),true,(483/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[6, 1, 59, 60, 74, 68, 66],⟨areaIndex (2,8,9),true,(119889/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 60],⟨areaIndex (2,3,5),true,(87717/125000)⟩⟩,
   .regular ⟨.polynomial 25,[91, 12, 64],⟨areaIndex (0,3,4),true,(316401/1000000)⟩⟩, .regular ⟨.polynomial 26,[92, 7, 63],⟨areaIndex (0,3,5),true,(185567/500000)⟩⟩,
   .regular ⟨.polynomial 27,[17, 90, 23],⟨areaIndex (0,4,9),true,(27629/62500)⟩⟩, .regular ⟨.polynomial 28,[86, 82, 10],⟨areaIndex (1,3,9),true,(17153/50000)⟩⟩,
   .regular ⟨.polynomial 0,[14, 83, 60],⟨areaIndex (1,5,9),true,(44353/125000)⟩⟩, .regular ⟨.polynomial 29,[7, 36, 69],⟨areaIndex (2,3,4),true,(13421/40000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(13421/40000)⟩, ⟨areaIndex (1,5,9),true,(44353/125000)⟩, ⟨areaIndex (1,3,9),true,(17153/50000)⟩,
   ⟨areaIndex (0,4,9),true,(27629/62500)⟩, ⟨areaIndex (0,3,5),true,(185567/500000)⟩, ⟨areaIndex (0,3,4),true,(316401/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(87717/125000)⟩, ⟨areaIndex (2,8,9),true,(119889/1000000)⟩, ⟨areaIndex (2,3,8),true,(483/4000)⟩,
   ⟨areaIndex (5,7,8),true,(30291/200000)⟩, ⟨areaIndex (2,7,8),true,(50943/500000)⟩, ⟨areaIndex (2,5,8),true,(376383/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 30,[70, 67, 19],⟨areaIndex (3,4,7),true,(282953/1000000)⟩⟩, .regular ⟨.polynomial 31,[69, 68, 10],⟨areaIndex (3,5,7),true,(67491/200000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 80, 8, 82, 25],⟨areaIndex (2,3,7),true,(28687/200000)⟩⟩, .regular ⟨.polynomial 32,[9, 70, 0, 71, 17],⟨areaIndex (2,3,8),true,(15273/125000)⟩⟩,
   .regular ⟨.polynomial 33,[9, 67, 7, 74, 53],⟨areaIndex (0,4,8),true,(13969/100000)⟩⟩, .regular ⟨.polynomial 34,[30, 3, 95, 83, 29],⟨areaIndex (1,5,7),true,(43921/250000)⟩⟩,
   .regular ⟨.polynomial 5,[84, 94, 16, 96, 17, 95, 63],⟨areaIndex (5,7,8),true,(243/1600)⟩⟩, .regular ⟨.polynomial 35,[110, 87, 96, 106, 24, 7, 63],⟨areaIndex (0,3,7),true,(14673/125000)⟩⟩,
   .regular ⟨.polynomial 6,[12, 45, 76, 107, 105, 89, 61],⟨areaIndex (0,5,8),true,(8261/40000)⟩⟩, .regular ⟨.polynomial 36,[100, 87, 8, 34, 98, 90, 33],⟨areaIndex (1,4,7),true,(3419/20000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 90, 86, 9, 92, 75, 34],⟨areaIndex (4,7,9),true,(36027/250000)⟩⟩, .regular ⟨.polynomial 8,[101, 74, 12, 81, 13, 75, 39],⟨areaIndex (1,4,8),true,(7703/50000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(7703/50000)⟩, ⟨areaIndex (4,7,9),true,(36027/250000)⟩, ⟨areaIndex (1,4,7),true,(3419/20000)⟩,
   ⟨areaIndex (0,5,8),true,(8261/40000)⟩, ⟨areaIndex (0,3,7),true,(14673/125000)⟩, ⟨areaIndex (5,7,8),true,(243/1600)⟩,
   ⟨areaIndex (1,5,7),true,(43921/250000)⟩, ⟨areaIndex (0,4,8),true,(13969/100000)⟩, ⟨areaIndex (2,3,8),true,(15273/125000)⟩,
   ⟨areaIndex (2,3,7),true,(28687/200000)⟩, ⟨areaIndex (3,5,7),true,(67491/200000)⟩, ⟨areaIndex (3,4,7),true,(282953/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 9,[18, 75, 88, 82, 94, 76, 40],⟨areaIndex (2,4,8),true,(126861/1000000)⟩⟩, .regular ⟨.polynomial 10,[85, 20, 94, 79, 19, 76, 66],⟨areaIndex (5,8,9),true,(189667/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[111, 9, 84],⟨areaIndex (0,3,4),true,(32569/100000)⟩⟩, .regular ⟨.polynomial 12,[112, 6, 83],⟨areaIndex (0,3,5),true,(15701/40000)⟩⟩,
   .regular ⟨.polynomial 38,[37, 110, 5],⟨areaIndex (0,4,9),true,(55611/125000)⟩⟩, .regular ⟨.polynomial 14,[39, 106, 14],⟨areaIndex (1,2,3),true,(354503/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 5, 88],⟨areaIndex (2,3,4),true,(68409/200000)⟩⟩, .regular ⟨.polynomial 16,[87, 86, 12],⟨areaIndex (3,5,7),true,(2703/8000)⟩⟩,
   .regular ⟨.polynomial 17,[88, 86, 6],⟨areaIndex (3,5,9),true,(375667/1000000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(354503/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3],⟨areaIndex (2,4,5),false,(131591/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[84, 93, 18, 120, 40, 112, 13],⟨areaIndex (1,7,8),true,(104601/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(104601/1000000)⟩, ⟨areaIndex (2,4,5),false,(131591/200000)⟩, ⟨areaIndex (1,2,5),true,(354503/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(375667/1000000)⟩, ⟨areaIndex (3,5,7),true,(2703/8000)⟩, ⟨areaIndex (2,3,4),true,(68409/200000)⟩,
   ⟨areaIndex (1,2,3),true,(354503/1000000)⟩, ⟨areaIndex (0,4,9),true,(55611/125000)⟩, ⟨areaIndex (0,3,5),true,(15701/40000)⟩,
   ⟨areaIndex (0,3,4),true,(32569/100000)⟩, ⟨areaIndex (5,8,9),true,(189667/1000000)⟩, ⟨areaIndex (2,4,8),true,(126861/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[83, 37, 118, 16, 128, 6, 116],⟨areaIndex (1,2,7),true,(15487/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[82, 22, 114, 0, 127, 124, 10],⟨areaIndex (0,4,7),true,(13369/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[80, 88, 111, 20, 14, 90, 89],⟨areaIndex (4,7,8),true,(99/1000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 92, 105, 107, 8, 33],⟨areaIndex (2,3,7),true,(29507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 93, 106, 108, 52, 100],⟨areaIndex (3,5,7),false,(159363/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[78, 92, 95, 99, 14, 12],⟨areaIndex (0,4,8),true,(141921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[79, 93, 96, 100, 2, 110, 104],⟨areaIndex (2,7,8),true,(103043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[80, 94, 97, 101, 11, 96, 93],⟨areaIndex (5,7,8),true,(19411/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 99, 100, 38, 4],⟨areaIndex (2,3,8),true,(61951/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 100, 101, 115, 109, 107],⟨areaIndex (2,8,9),true,(15017/125000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 101],⟨areaIndex (2,3,5),true,(702893/1000000)⟩⟩, .regular ⟨.polynomial 25,[132, 5, 105],⟨areaIndex (0,3,4),true,(327921/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(327921/1000000)⟩, ⟨areaIndex (2,3,5),true,(702893/1000000)⟩, ⟨areaIndex (2,8,9),true,(15017/125000)⟩,
   ⟨areaIndex (2,3,8),true,(61951/500000)⟩, ⟨areaIndex (5,7,8),true,(19411/125000)⟩, ⟨areaIndex (2,7,8),true,(103043/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(141921/1000000)⟩, ⟨areaIndex (3,5,7),false,(159363/250000)⟩, ⟨areaIndex (2,3,7),true,(29507/200000)⟩,
   ⟨areaIndex (4,7,8),true,(99/1000)⟩, ⟨areaIndex (0,4,7),true,(13369/62500)⟩, ⟨areaIndex (1,2,7),true,(15487/125000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[10, 130, 25],⟨areaIndex (0,4,9),true,(112753/250000)⟩⟩, .regular ⟨.polynomial 39,[12, 27, 117],⟨areaIndex (1,2,4),true,(193923/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 14, 7],⟨areaIndex (1,2,8),true,(16577/50000)⟩⟩, .regular ⟨.polynomial 29,[6, 26, 109],⟨areaIndex (2,3,4),true,(343763/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[110, 107, 13],⟨areaIndex (3,4,7),true,(57/200)⟩⟩, .regular ⟨.polynomial 31,[109, 108, 9],⟨areaIndex (3,5,7),true,(42661/125000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 120, 7, 122, 19],⟨areaIndex (2,3,7),true,(147941/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 110, 0, 111, 14],⟨areaIndex (2,3,8),true,(124131/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 107, 7, 114, 93],⟨areaIndex (0,4,8),true,(143459/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 3, 135, 123, 69],⟨areaIndex (1,5,7),true,(12221/62500)⟩⟩,
   .regular ⟨.polynomial 6,[30, 33, 114, 145, 143, 127, 99],⟨areaIndex (0,5,8),true,(53563/250000)⟩⟩, .regular ⟨.polynomial 36,[138, 125, 6, 25, 136, 128, 71],⟨areaIndex (1,4,7),true,(187139/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(187139/1000000)⟩, ⟨areaIndex (0,5,8),true,(53563/250000)⟩, ⟨areaIndex (1,5,7),true,(12221/62500)⟩,
   ⟨areaIndex (0,4,8),true,(143459/1000000)⟩, ⟨areaIndex (2,3,8),true,(124131/1000000)⟩, ⟨areaIndex (2,3,7),true,(147941/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(42661/125000)⟩, ⟨areaIndex (3,4,7),true,(57/200)⟩, ⟨areaIndex (2,3,4),true,(343763/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(16577/50000)⟩, ⟨areaIndex (1,2,4),true,(193923/500000)⟩, ⟨areaIndex (0,4,9),true,(112753/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 41,[10, 116, 35, 138, 9, 120, 72],⟨areaIndex (1,4,8),true,(158531/1000000)⟩⟩, .regular ⟨.polynomial 37,[28, 129, 125, 8, 131, 114, 73],⟨areaIndex (4,7,9),true,(36323/250000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 113, 126, 120, 132, 114, 78],⟨areaIndex (2,4,8),true,(63499/500000)⟩⟩, .regular ⟨.polynomial 10,[123, 17, 132, 117, 16, 114, 104],⟨areaIndex (5,8,9),true,(94943/500000)⟩⟩,
   .regular ⟨.polynomial 11,[149, 7, 122],⟨areaIndex (0,3,4),true,(329459/1000000)⟩⟩, .regular ⟨.polynomial 12,[150, 6, 121],⟨areaIndex (0,3,5),true,(100063/250000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 148, 4],⟨areaIndex (0,4,9),true,(113049/250000)⟩⟩, .regular ⟨.polynomial 14,[30, 144, 12],⟨areaIndex (1,2,3),true,(364837/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 8, 136],⟨areaIndex (1,2,4),true,(80807/200000)⟩⟩, .regular ⟨.polynomial 15,[13, 6, 127],⟨areaIndex (2,3,4),true,(344129/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 124, 6],⟨areaIndex (3,5,9),true,(187943/500000)⟩⟩, .regular ⟨.polynomial 21,[3],⟨areaIndex (1,2,5),true,(364837/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(364837/1000000)⟩, ⟨areaIndex (3,5,9),true,(187943/500000)⟩, ⟨areaIndex (2,3,4),true,(344129/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(80807/200000)⟩, ⟨areaIndex (1,2,3),true,(364837/1000000)⟩, ⟨areaIndex (0,4,9),true,(113049/250000)⟩,
   ⟨areaIndex (0,3,5),true,(100063/250000)⟩, ⟨areaIndex (0,3,4),true,(329459/1000000)⟩, ⟨areaIndex (5,8,9),true,(94943/500000)⟩,
   ⟨areaIndex (2,4,8),true,(63499/500000)⟩, ⟨areaIndex (4,7,9),true,(36323/250000)⟩, ⟨areaIndex (1,4,8),true,(158531/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(655871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[122, 131, 16, 158, 78, 150, 13],⟨areaIndex (1,7,8),true,(53393/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[120, 12, 156, 36, 166, 5, 154],⟨areaIndex (1,2,7),true,(25173/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[120, 20, 152, 0, 165, 162, 10],⟨areaIndex (0,4,7),true,(107557/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[118, 126, 149, 18, 15, 128, 127],⟨areaIndex (4,7,8),true,(1243/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 130, 143, 145, 7, 30],⟨areaIndex (2,3,7),true,(148463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 131, 144, 146, 90, 138],⟨areaIndex (3,5,7),false,(127319/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[116, 130, 133, 137, 14, 12],⟨areaIndex (0,4,8),true,(143961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[117, 131, 134, 138, 2, 148, 142],⟨areaIndex (2,7,8),true,(51607/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[118, 132, 135, 139, 27, 134, 131],⟨areaIndex (5,7,8),true,(38979/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 137, 138, 35, 4],⟨areaIndex (2,3,8),true,(62187/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 138, 139, 153, 147, 145],⟨areaIndex (2,8,9),true,(30043/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(30043/250000)⟩, ⟨areaIndex (2,3,8),true,(62187/500000)⟩, ⟨areaIndex (5,7,8),true,(38979/250000)⟩,
   ⟨areaIndex (2,7,8),true,(51607/500000)⟩, ⟨areaIndex (0,4,8),true,(143961/1000000)⟩, ⟨areaIndex (3,5,7),false,(127319/200000)⟩,
   ⟨areaIndex (2,3,7),true,(148463/1000000)⟩, ⟨areaIndex (4,7,8),true,(1243/12500)⟩, ⟨areaIndex (0,4,7),true,(107557/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25173/200000)⟩, ⟨areaIndex (1,7,8),true,(53393/500000)⟩, ⟨areaIndex (2,4,5),false,(655871/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 24,[3, 139],⟨areaIndex (2,3,5),true,(87883/125000)⟩⟩, .regular ⟨.polynomial 25,[170, 5, 143],⟨areaIndex (0,3,4),true,(329961/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 168, 24],⟨areaIndex (0,4,9),true,(226703/500000)⟩⟩, .regular ⟨.polynomial 39,[12, 27, 155],⟨areaIndex (1,2,4),true,(101501/250000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 14, 7],⟨areaIndex (1,2,8),true,(67173/200000)⟩⟩, .regular ⟨.polynomial 29,[6, 26, 147],⟨areaIndex (2,3,4),true,(86093/250000)⟩⟩,
   .regular ⟨.polynomial 30,[148, 145, 13],⟨areaIndex (3,4,7),true,(892/3125)⟩⟩, .regular ⟨.polynomial 31,[147, 146, 9],⟨areaIndex (3,5,7),true,(85479/250000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 158, 7, 160, 19],⟨areaIndex (2,3,7),true,(74261/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 148, 0, 149, 14],⟨areaIndex (2,3,8),true,(124407/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 145, 7, 152, 131],⟨areaIndex (0,4,8),true,(36069/250000)⟩⟩, .regular ⟨.polynomial 34,[23, 3, 173, 161, 107],⟨areaIndex (1,5,7),true,(199677/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(199677/1000000)⟩, ⟨areaIndex (0,4,8),true,(36069/250000)⟩, ⟨areaIndex (2,3,8),true,(124407/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(74261/500000)⟩, ⟨areaIndex (3,5,7),true,(85479/250000)⟩, ⟨areaIndex (3,4,7),true,(892/3125)⟩,
   ⟨areaIndex (2,3,4),true,(86093/250000)⟩, ⟨areaIndex (1,2,8),true,(67173/200000)⟩, ⟨areaIndex (1,2,4),true,(101501/250000)⟩,
   ⟨areaIndex (0,4,9),true,(226703/500000)⟩, ⟨areaIndex (0,3,4),true,(329961/1000000)⟩, ⟨areaIndex (2,3,5),true,(87883/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 6,[30, 33, 152, 183, 181, 165, 137],⟨areaIndex (0,5,8),true,(215991/1000000)⟩⟩, .regular ⟨.polynomial 36,[176, 163, 6, 25, 174, 166, 109],⟨areaIndex (1,4,7),true,(47641/250000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 154, 35, 176, 9, 158, 110],⟨areaIndex (1,4,8),true,(5029/31250)⟩⟩, .regular ⟨.polynomial 37,[28, 167, 163, 8, 169, 152, 111],⟨areaIndex (4,7,9),true,(2909/20000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 151, 164, 158, 170, 152, 116],⟨areaIndex (2,4,8),true,(63509/500000)⟩⟩, .regular ⟨.polynomial 10,[161, 17, 170, 155, 16, 152, 142],⟨areaIndex (5,8,9),true,(189919/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[187, 7, 160],⟨areaIndex (0,3,4),true,(82569/250000)⟩⟩, .regular ⟨.polynomial 12,[188, 6, 159],⟨areaIndex (0,3,5),true,(401991/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[28, 186, 4],⟨areaIndex (0,4,9),true,(113391/250000)⟩⟩, .regular ⟨.polynomial 14,[30, 182, 12],⟨areaIndex (1,2,3),true,(367387/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[31, 8, 174],⟨areaIndex (1,2,4),true,(409429/1000000)⟩⟩, .regular ⟨.polynomial 43,[183, 8, 165],⟨areaIndex (1,3,4),true,(21683/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(21683/62500)⟩, ⟨areaIndex (1,2,4),true,(409429/1000000)⟩, ⟨areaIndex (1,2,3),true,(367387/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(113391/250000)⟩, ⟨areaIndex (0,3,5),true,(401991/1000000)⟩, ⟨areaIndex (0,3,4),true,(82569/250000)⟩,
   ⟨areaIndex (5,8,9),true,(189919/1000000)⟩, ⟨areaIndex (2,4,8),true,(63509/500000)⟩, ⟨areaIndex (4,7,9),true,(2909/20000)⟩,
   ⟨areaIndex (1,4,8),true,(5029/31250)⟩, ⟨areaIndex (1,4,7),true,(47641/250000)⟩, ⟨areaIndex (0,5,8),true,(215991/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 15,[14, 7, 166],⟨areaIndex (2,3,4),true,(13777/40000)⟩⟩, .regular ⟨.polynomial 17,[165, 163, 7],⟨areaIndex (3,5,9),true,(375919/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(367387/1000000)⟩⟩, .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(26223/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[161, 170, 17, 197, 117, 189, 14],⟨areaIndex (1,7,8),true,(6703/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[159, 13, 195, 37, 205, 6, 193],⟨areaIndex (1,2,7),true,(25287/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[159, 21, 191, 0, 204, 201, 11],⟨areaIndex (0,4,7),true,(107709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[157, 165, 188, 19, 16, 167, 166],⟨areaIndex (4,7,8),true,(3987/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 169, 182, 184, 7, 31],⟨areaIndex (2,3,7),true,(37149/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 170, 183, 185, 129, 177],⟨areaIndex (3,5,7),false,(636473/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[155, 169, 172, 176, 15, 13],⟨areaIndex (0,4,8),true,(144363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[156, 170, 173, 177, 2, 187, 181],⟨areaIndex (2,7,8),true,(103239/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(103239/1000000)⟩, ⟨areaIndex (0,4,8),true,(144363/1000000)⟩, ⟨areaIndex (3,5,7),false,(636473/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(37149/250000)⟩, ⟨areaIndex (4,7,8),true,(3987/40000)⟩, ⟨areaIndex (0,4,7),true,(107709/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25287/200000)⟩, ⟨areaIndex (1,7,8),true,(6703/62500)⟩, ⟨areaIndex (2,4,5),false,(26223/40000)⟩,
   ⟨areaIndex (1,2,5),true,(367387/1000000)⟩, ⟨areaIndex (3,5,9),true,(375919/1000000)⟩, ⟨areaIndex (2,3,4),true,(13777/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[157, 171, 174, 178, 28, 173, 170],⟨areaIndex (5,7,8),true,(2438/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 176, 177, 36, 4],⟨areaIndex (2,3,8),true,(62221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 177, 178, 192, 186, 184],⟨areaIndex (2,8,9),true,(120177/1000000)⟩⟩, .regular ⟨.polynomial 24,[3, 178],⟨areaIndex (2,3,5),true,(703089/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[209, 5, 182],⟨areaIndex (0,3,4),true,(330363/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 207, 25],⟨areaIndex (0,4,9),true,(113467/250000)⟩⟩,
   .regular ⟨.polynomial 39,[12, 28, 194],⟨areaIndex (1,2,4),true,(409999/1000000)⟩⟩, .regular ⟨.polynomial 40,[13, 14, 7],⟨areaIndex (1,2,8),true,(168461/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 27, 186],⟨areaIndex (2,3,4),true,(17223/50000)⟩⟩, .regular ⟨.polynomial 30,[187, 184, 13],⟨areaIndex (3,4,7),true,(11427/40000)⟩⟩,
   .regular ⟨.polynomial 31,[186, 185, 9],⟨areaIndex (3,5,7),true,(21377/62500)⟩⟩, .regular ⟨.polynomial 1,[2, 197, 7, 199, 19],⟨areaIndex (2,3,7),true,(29721/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(29721/200000)⟩, ⟨areaIndex (3,5,7),true,(21377/62500)⟩, ⟨areaIndex (3,4,7),true,(11427/40000)⟩,
   ⟨areaIndex (2,3,4),true,(17223/50000)⟩, ⟨areaIndex (1,2,8),true,(168461/500000)⟩, ⟨areaIndex (1,2,4),true,(409999/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(113467/250000)⟩, ⟨areaIndex (0,3,4),true,(330363/1000000)⟩, ⟨areaIndex (2,3,5),true,(703089/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(120177/1000000)⟩, ⟨areaIndex (2,3,8),true,(62221/500000)⟩, ⟨areaIndex (5,7,8),true,(2438/15625)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 32,[8, 187, 0, 188, 14],⟨areaIndex (2,3,8),true,(124447/1000000)⟩⟩, .regular ⟨.polynomial 33,[8, 184, 7, 191, 170],⟨areaIndex (0,4,8),true,(28887/200000)⟩⟩,
   .regular ⟨.polynomial 34,[23, 3, 212, 200, 146],⟨areaIndex (1,5,7),true,(40137/200000)⟩⟩, .regular ⟨.polynomial 6,[31, 34, 191, 222, 220, 204, 176],⟨areaIndex (0,5,8),true,(1731/8000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 202, 6, 25, 213, 205, 148],⟨areaIndex (1,4,7),true,(95779/500000)⟩⟩, .regular ⟨.polynomial 41,[10, 193, 36, 215, 9, 197, 149],⟨areaIndex (1,4,8),true,(8073/50000)⟩⟩,
   .regular ⟨.polynomial 37,[28, 206, 202, 8, 208, 191, 150],⟨areaIndex (4,7,9),true,(72763/500000)⟩⟩, .regular ⟨.polynomial 9,[15, 190, 203, 197, 209, 191, 155],⟨areaIndex (2,4,8),true,(127021/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[200, 17, 209, 194, 16, 191, 181],⟨areaIndex (5,8,9),true,(189923/1000000)⟩⟩, .regular ⟨.polynomial 11,[226, 7, 199],⟨areaIndex (0,3,4),true,(66087/200000)⟩⟩,
   .regular ⟨.polynomial 12,[227, 6, 198],⟨areaIndex (0,3,5),true,(3219/8000)⟩⟩, .regular ⟨.polynomial 38,[28, 225, 4],⟨areaIndex (0,4,9),true,(56743/125000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(56743/125000)⟩, ⟨areaIndex (0,3,5),true,(3219/8000)⟩, ⟨areaIndex (0,3,4),true,(66087/200000)⟩,
   ⟨areaIndex (5,8,9),true,(189923/1000000)⟩, ⟨areaIndex (2,4,8),true,(127021/1000000)⟩, ⟨areaIndex (4,7,9),true,(72763/500000)⟩,
   ⟨areaIndex (1,4,8),true,(8073/50000)⟩, ⟨areaIndex (1,4,7),true,(95779/500000)⟩, ⟨areaIndex (0,5,8),true,(1731/8000)⟩,
   ⟨areaIndex (1,5,7),true,(40137/200000)⟩, ⟨areaIndex (0,4,8),true,(28887/200000)⟩, ⟨areaIndex (2,3,8),true,(124447/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[30, 221, 12],⟨areaIndex (1,2,3),true,(9201/25000)⟩⟩, .regular ⟨.polynomial 42,[31, 8, 213],⟨areaIndex (1,2,4),true,(410993/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[222, 8, 204],⟨areaIndex (1,3,4),true,(17373/50000)⟩⟩, .regular ⟨.polynomial 15,[14, 7, 205],⟨areaIndex (2,3,4),true,(86117/250000)⟩⟩,
   .regular ⟨.polynomial 17,[204, 202, 7],⟨areaIndex (3,5,9),true,(375923/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(9201/25000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(163883/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[200, 209, 17, 236, 156, 228, 14],⟨areaIndex (1,7,8),true,(53691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[198, 13, 234, 37, 244, 6, 232],⟨areaIndex (1,2,7),true,(633/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[198, 21, 230, 0, 243, 240, 11],⟨areaIndex (0,4,7),true,(215493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[196, 204, 227, 19, 16, 206, 205],⟨areaIndex (4,7,8),true,(6233/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[4, 208, 221, 223, 7, 31],⟨areaIndex (2,3,7),true,(18577/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(18577/125000)⟩, ⟨areaIndex (4,7,8),true,(6233/62500)⟩, ⟨areaIndex (0,4,7),true,(215493/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(633/5000)⟩, ⟨areaIndex (1,7,8),true,(53691/500000)⟩, ⟨areaIndex (2,4,5),false,(163883/250000)⟩,
   ⟨areaIndex (1,2,5),true,(9201/25000)⟩, ⟨areaIndex (3,5,9),true,(375923/1000000)⟩, ⟨areaIndex (2,3,4),true,(86117/250000)⟩,
   ⟨areaIndex (1,3,4),true,(17373/50000)⟩, ⟨areaIndex (1,2,4),true,(410993/1000000)⟩, ⟨areaIndex (1,2,3),true,(9201/25000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[5, 209, 222, 224, 168, 216],⟨areaIndex (3,5,7),false,(127291/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[194, 208, 211, 215, 15, 13],⟨areaIndex (0,4,8),true,(72231/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[195, 209, 212, 216, 2, 226, 220],⟨areaIndex (2,7,8),true,(103243/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[196, 210, 213, 217, 28, 212, 209],⟨areaIndex (5,7,8),true,(156053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 0, 215, 216, 36, 4],⟨areaIndex (2,3,8),true,(31113/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[4, 1, 216, 217, 231, 225, 223],⟨areaIndex (2,8,9),true,(60089/500000)⟩⟩,
   .regular ⟨.polynomial 24,[3, 217],⟨areaIndex (2,3,5),true,(703093/1000000)⟩⟩, .regular ⟨.polynomial 25,[248, 5, 221],⟨areaIndex (0,3,4),true,(165231/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 246, 25],⟨areaIndex (0,4,9),true,(454019/1000000)⟩⟩, .regular ⟨.polynomial 39,[12, 28, 233],⟨areaIndex (1,2,4),true,(205579/500000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 14, 7],⟨areaIndex (1,2,8),true,(13489/40000)⟩⟩, .regular ⟨.polynomial 29,[6, 27, 225],⟨areaIndex (2,3,4),true,(344473/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(344473/1000000)⟩, ⟨areaIndex (1,2,8),true,(13489/40000)⟩, ⟨areaIndex (1,2,4),true,(205579/500000)⟩,
   ⟨areaIndex (0,4,9),true,(454019/1000000)⟩, ⟨areaIndex (0,3,4),true,(165231/500000)⟩, ⟨areaIndex (2,3,5),true,(703093/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(60089/500000)⟩, ⟨areaIndex (2,3,8),true,(31113/250000)⟩, ⟨areaIndex (5,7,8),true,(156053/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(103243/1000000)⟩, ⟨areaIndex (0,4,8),true,(72231/500000)⟩, ⟨areaIndex (3,5,7),false,(127291/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 30,[226, 223, 13],⟨areaIndex (3,4,7),true,(8929/31250)⟩⟩, .regular ⟨.polynomial 31,[225, 224, 9],⟨areaIndex (3,5,7),true,(342053/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 236, 7, 238, 19],⟨areaIndex (2,3,7),true,(148617/1000000)⟩⟩, .regular ⟨.polynomial 32,[8, 226, 0, 227, 14],⟨areaIndex (2,3,8),true,(124453/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[8, 223, 7, 230, 209],⟨areaIndex (0,4,8),true,(144481/1000000)⟩⟩, .regular ⟨.polynomial 34,[23, 3, 251, 239, 185],⟨areaIndex (1,5,7),true,(10047/50000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 34, 230, 261, 259, 243, 215],⟨areaIndex (0,5,8),true,(216459/1000000)⟩⟩, .regular ⟨.polynomial 36,[28, 241, 6, 25, 252, 244, 187],⟨areaIndex (1,4,7),true,(1199/6250)⟩⟩,
   .regular ⟨.polynomial 41,[10, 232, 36, 254, 9, 236, 188],⟨areaIndex (1,4,8),true,(40403/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 245, 241, 8, 247, 230, 189],⟨areaIndex (4,7,9),true,(72771/500000)⟩⟩,
   .regular ⟨.polynomial 10,[238, 16, 247, 232, 15, 229, 219],⟨areaIndex (5,8,9),true,(47481/250000)⟩⟩, .regular ⟨.polynomial 11,[264, 6, 237],⟨areaIndex (0,3,4),true,(330481/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(330481/1000000)⟩, ⟨areaIndex (5,8,9),true,(47481/250000)⟩, ⟨areaIndex (4,7,9),true,(72771/500000)⟩,
   ⟨areaIndex (1,4,8),true,(40403/250000)⟩, ⟨areaIndex (1,4,7),true,(1199/6250)⟩, ⟨areaIndex (0,5,8),true,(216459/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(10047/50000)⟩, ⟨areaIndex (0,4,8),true,(144481/1000000)⟩, ⟨areaIndex (2,3,8),true,(124453/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(148617/1000000)⟩, ⟨areaIndex (3,5,7),true,(342053/1000000)⟩, ⟨areaIndex (3,4,7),true,(8929/31250)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 12,[265, 5, 236],⟨areaIndex (0,3,5),true,(402459/1000000)⟩⟩, .regular ⟨.polynomial 38,[27, 263, 3],⟨areaIndex (0,4,9),true,(90807/200000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 259, 11],⟨areaIndex (1,2,3),true,(368217/1000000)⟩⟩, .regular ⟨.polynomial 42,[30, 7, 251],⟨areaIndex (1,2,4),true,(5143/12500)⟩⟩,
   .regular ⟨.polynomial 43,[260, 7, 242],⟨areaIndex (1,3,4),true,(86903/250000)⟩⟩, .regular ⟨.polynomial 15,[13, 45, 243],⟨areaIndex (2,3,4),true,(172237/500000)⟩⟩,
   .regular ⟨.polynomial 17,[242, 240, 7],⟨areaIndex (3,5,9),true,(93981/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (1,2,5),true,(368217/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[2],⟨areaIndex (2,4,5),false,(327763/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[235, 11, 271, 35, 281, 5, 269],⟨areaIndex (1,2,7),true,(15831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[235, 19, 267, 0, 280, 277, 10],⟨areaIndex (0,4,7),true,(107757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[233, 241, 264, 17, 14, 243, 242],⟨areaIndex (4,7,8),true,(49871/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(49871/500000)⟩, ⟨areaIndex (0,4,7),true,(107757/500000)⟩, ⟨areaIndex (1,2,7),true,(15831/125000)⟩,
   ⟨areaIndex (2,4,5),false,(327763/500000)⟩, ⟨areaIndex (1,2,5),true,(368217/1000000)⟩, ⟨areaIndex (3,5,9),true,(93981/250000)⟩,
   ⟨areaIndex (2,3,4),true,(172237/500000)⟩, ⟨areaIndex (1,3,4),true,(86903/250000)⟩, ⟨areaIndex (1,2,4),true,(5143/12500)⟩,
   ⟨areaIndex (1,2,3),true,(368217/1000000)⟩, ⟨areaIndex (0,4,9),true,(90807/200000)⟩, ⟨areaIndex (0,3,5),true,(402459/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[3, 245, 258, 260, 6, 29],⟨areaIndex (2,3,7),true,(148619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[230, 244, 247, 251, 13, 11],⟨areaIndex (0,4,8),true,(18061/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[231, 245, 248, 252, 24, 247, 244],⟨areaIndex (5,7,8),true,(156057/1000000)⟩⟩, .regular ⟨.polynomial 25,[280, 1, 253],⟨areaIndex (0,3,4),true,(41311/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 278, 18],⟨areaIndex (0,4,9),true,(56757/125000)⟩⟩, .regular ⟨.polynomial 44,[7, 274, 4],⟨areaIndex (1,2,3),true,(368267/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[256, 253, 6],⟨areaIndex (3,4,7),true,(142871/500000)⟩⟩, .regular ⟨.polynomial 31,[255, 254, 4],⟨areaIndex (3,5,7),true,(342057/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 251, 3, 258, 237],⟨areaIndex (0,4,8),true,(144493/1000000)⟩⟩, .regular ⟨.polynomial 6,[20, 61, 257, 288, 286, 270, 242],⟨areaIndex (0,5,8),true,(216477/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 268, 3, 14, 279, 271, 214],⟨areaIndex (1,4,7),true,(191917/1000000)⟩⟩, .regular ⟨.polynomial 37,[16, 271, 267, 4, 273, 256, 215],⟨areaIndex (4,7,9),true,(145547/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(145547/1000000)⟩, ⟨areaIndex (1,4,7),true,(191917/1000000)⟩, ⟨areaIndex (0,5,8),true,(216477/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(144493/1000000)⟩, ⟨areaIndex (3,5,7),true,(342057/1000000)⟩, ⟨areaIndex (3,4,7),true,(142871/500000)⟩,
   ⟨areaIndex (1,2,3),true,(368267/1000000)⟩, ⟨areaIndex (0,4,9),true,(56757/125000)⟩, ⟨areaIndex (0,3,4),true,(41311/125000)⟩,
   ⟨areaIndex (5,7,8),true,(156057/1000000)⟩, ⟨areaIndex (0,4,8),true,(18061/125000)⟩, ⟨areaIndex (2,3,7),true,(148619/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 12,[289, 2, 260],⟨areaIndex (0,3,5),true,(402477/1000000)⟩⟩, .regular ⟨.polynomial 42,[15, 2, 273],⟨areaIndex (1,2,4),true,(82313/200000)⟩⟩,
   .regular ⟨.polynomial 21,[8],⟨areaIndex (1,2,5),true,(368267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[256, 265, 6, 292, 212, 284, 4],⟨areaIndex (1,7,8),true,(10743/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[254, 4, 290, 17, 300, 2, 288],⟨areaIndex (1,2,7),true,(126661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[221, 9, 275, 16, 2, 287],⟨areaIndex (1,5,7),true,(201027/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[1, 7, 278],⟨areaIndex (1,2,4),true,(205789/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 3, 52],⟨areaIndex (1,2,8),true,(168667/500000)⟩⟩,
   .regular ⟨.polynomial 6,[7, 72, 268, 299, 297, 281, 253],⟨areaIndex (0,5,8),true,(216481/1000000)⟩⟩, .regular ⟨.polynomial 41,[2, 269, 73, 291, 1, 273, 225],⟨areaIndex (1,4,8),true,(80833/500000)⟩⟩,
   .regular ⟨.polynomial 12,[299, 1, 270],⟨areaIndex (0,3,5),true,(402481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[257, 265, 288, 5, 1, 267, 266],⟨areaIndex (4,7,8),true,(24937/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(24937/250000)⟩, ⟨areaIndex (0,3,5),true,(402481/1000000)⟩, ⟨areaIndex (1,4,8),true,(80833/500000)⟩,
   ⟨areaIndex (0,5,8),true,(216481/1000000)⟩, ⟨areaIndex (1,2,8),true,(168667/500000)⟩, ⟨areaIndex (1,2,4),true,(205789/500000)⟩,
   ⟨areaIndex (1,5,7),true,(201027/1000000)⟩, ⟨areaIndex (1,2,7),true,(126661/1000000)⟩, ⟨areaIndex (1,7,8),true,(10743/100000)⟩,
   ⟨areaIndex (1,2,5),true,(368267/1000000)⟩, ⟨areaIndex (1,2,4),true,(82313/200000)⟩, ⟨areaIndex (0,3,5),true,(402477/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[274, 271, 0],⟨areaIndex (3,4,7),true,(71437/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(71437/250000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(402481/1000000)⟩, ⟨areaIndex (3,4,7),true,(71437/250000)⟩]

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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhStage1
