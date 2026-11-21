module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHHH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((358691/1000000),(597519/1000000)), ((21139/200000),(201211/500000)), ((519591/1000000),(881577/1000000)), ((606061/1000000),(907/1000)), ((78551/200000),(135963/200000)), ((606061/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(74563/100000)), ((212863/1000000),(32847/62500)), ((150123/250000),(907/1000)), ((504821/1000000),(163007/200000)), ((71/100),(1)), ((119863/1000000),(245981/500000))]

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
   ⟨areaIndex (1,5,9),false,(94630292359/100000000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩,
   ⟨areaIndex (1,3,4),false,(36016456467/50000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,5,9),false,(641309/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(641309/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(10883063913/20000000000)⟩, ⟨areaIndex (0,2,4),false,(404603393229/500000000000)⟩, ⟨areaIndex (0,2,3),false,(870350331537/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(2329272803/12500000000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(78551/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(47585531699/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(606061/1000000)⟩, ⟨areaIndex (1,3,4),true,(345982549/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(154705660511/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(110951020029/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(48722222567/100000000000)⟩, ⟨areaIndex (0,1,9),true,(19820121073/125000000000)⟩, ⟨areaIndex (0,1,8),true,(115418143161/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10433041923/50000000000)⟩, ⟨areaIndex (0,1,3),true,(7696735443/20000000000)⟩,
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[0])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (10883063913/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (404603393229/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (870350331537/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,7) true true
      [((1),[4, 9]), ((1),[5, 8]), ((-1),[4, 5]), ((-1),[8])] (2329272803/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (47585531699/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (154705660511/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (110951020029/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (48722222567/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (19820121073/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (115418143161/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10433041923/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (7696735443/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (1,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 0 2 1 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 8 1 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 2 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 5 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 8 1 3 5 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 4 8 2 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 8 9 2 3 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,4,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,3,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,7,8,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,8)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,4,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,2,4) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,3,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (3,4,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (3,4,9) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (3,5,9) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,4,7)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (0,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,4,7,9)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (1,3,4,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .six 1 3 2 4 5 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 4 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 4 8 1 2 3 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 7 9 0 1 2 3

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .affine (1,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (1,8,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 3 5 1 4 8 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .fan (1,2,8) 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 58, 28],⟨areaIndex (0,4,8),false,(179077/500000)⟩⟩, .regular ⟨.polynomial 1,[57, 55, 22],⟨areaIndex (0,4,9),true,(68141/200000)⟩⟩,
   .regular ⟨.polynomial 2,[47, 46, 21],⟨areaIndex (1,5,9),true,(281171/1000000)⟩⟩, .regular ⟨.polynomial 3,[45, 39, 44, 41, 6],⟨areaIndex (2,3,7),true,(59587/500000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 33, 63, 51, 13],⟨areaIndex (0,3,7),true,(185077/1000000)⟩⟩, .regular ⟨.polynomial 5,[73, 30, 63, 53, 19],⟨areaIndex (1,3,8),true,(28739/200000)⟩⟩,
   .regular ⟨.polynomial 6,[69, 31, 64, 47, 10],⟨areaIndex (0,3,5),true,(312561/1000000)⟩⟩, .regular ⟨.polynomial 6,[70, 32, 65, 48, 21],⟨areaIndex (2,3,8),true,(5353/31250)⟩⟩,
   .regular ⟨.polynomial 7,[4, 35, 48, 37, 13],⟨areaIndex (3,7,9),true,(49707/500000)⟩⟩, .regular ⟨.polynomial 8,[68, 29, 7, 37, 10],⟨areaIndex (0,4,8),true,(57067/500000)⟩⟩,
   .regular ⟨.polynomial 9,[68, 30, 63, 38, 9],⟨areaIndex (3,8,9),true,(19319/200000)⟩⟩, .regular ⟨.polynomial 10,[60, 72, 40, 80, 58, 73, 28],⟨areaIndex (1,4,7),true,(114203/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(114203/1000000)⟩, ⟨areaIndex (3,8,9),true,(19319/200000)⟩, ⟨areaIndex (0,4,8),true,(57067/500000)⟩,
   ⟨areaIndex (3,7,9),true,(49707/500000)⟩, ⟨areaIndex (2,3,8),true,(5353/31250)⟩, ⟨areaIndex (0,3,5),true,(312561/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(28739/200000)⟩, ⟨areaIndex (0,3,7),true,(185077/1000000)⟩, ⟨areaIndex (2,3,7),true,(59587/500000)⟩,
   ⟨areaIndex (1,5,9),true,(281171/1000000)⟩, ⟨areaIndex (0,4,9),true,(68141/200000)⟩, ⟨areaIndex (0,4,8),false,(179077/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[41, 77, 0, 70, 59, 2, 21],⟨areaIndex (0,7,8),true,(14861/125000)⟩⟩, .regular ⟨.polynomial 12,[62, 67, 42, 77, 60, 11, 26],⟨areaIndex (1,4,7),true,(137333/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[62, 68, 40, 78, 61, 69, 27],⟨areaIndex (1,5,7),true,(160771/1000000)⟩⟩, .regular ⟨.polynomial 14,[47, 83, 69, 67, 75, 62, 22],⟨areaIndex (0,2,7),true,(24997/250000)⟩⟩,
   .regular ⟨.polynomial 15,[35, 84, 70, 64, 71, 63, 23],⟨areaIndex (0,5,7),true,(16777/100000)⟩⟩, .regular ⟨.polynomial 16,[53, 11, 50, 65, 52, 64, 28],⟨areaIndex (5,7,8),true,(137859/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 55, 43, 80, 76, 57, 23],⟨areaIndex (0,5,8),true,(89737/500000)⟩⟩, .regular ⟨.polynomial 18,[67, 39, 16, 47, 65, 41, 19],⟨areaIndex (1,4,8),true,(5329/40000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 40, 54, 48, 60, 42, 20],⟨areaIndex (2,4,8),true,(4871/40000)⟩⟩, .regular ⟨.polynomial 20,[51, 52, 60, 10, 62, 41, 26],⟨areaIndex (5,8,9),true,(18663/100000)⟩⟩,
   .regular ⟨.polynomial 21,[80, 12, 50],⟨areaIndex (0,3,4),true,(150067/500000)⟩⟩, .regular ⟨.polynomial 22,[81, 4, 48],⟨areaIndex (0,3,5),true,(182737/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(182737/500000)⟩, ⟨areaIndex (0,3,4),true,(150067/500000)⟩, ⟨areaIndex (5,8,9),true,(18663/100000)⟩,
   ⟨areaIndex (2,4,8),true,(4871/40000)⟩, ⟨areaIndex (1,4,8),true,(5329/40000)⟩, ⟨areaIndex (0,5,8),true,(89737/500000)⟩,
   ⟨areaIndex (5,7,8),true,(137859/1000000)⟩, ⟨areaIndex (0,5,7),true,(16777/100000)⟩, ⟨areaIndex (0,2,7),true,(24997/250000)⟩,
   ⟨areaIndex (1,5,7),true,(160771/1000000)⟩, ⟨areaIndex (1,4,7),true,(137333/1000000)⟩, ⟨areaIndex (0,7,8),true,(14861/125000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[19, 78, 15],⟨areaIndex (0,3,9),true,(377491/1000000)⟩⟩, .regular ⟨.polynomial 24,[8, 79, 44],⟨areaIndex (0,5,9),true,(35377/100000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 80, 44],⟨areaIndex (0,8,9),true,(38111/125000)⟩⟩, .regular ⟨.polynomial 26,[78, 74, 23],⟨areaIndex (1,2,3),true,(152587/500000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 7, 56],⟨areaIndex (2,3,4),true,(386071/1000000)⟩⟩, .regular ⟨.polynomial 28,[57, 18, 49],⟨areaIndex (3,4,9),true,(56519/200000)⟩⟩,
   .regular ⟨.polynomial 29,[55, 54, 12],⟨areaIndex (3,5,7),true,(323859/1000000)⟩⟩, .regular ⟨.polynomial 30,[56, 20, 9],⟨areaIndex (3,5,9),true,(15049/40000)⟩⟩,
   .regular ⟨.polynomial 31,[62],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩, .support 32 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [67, 45] ⟨areaIndex (0,2,9),true,(104097/1000000)⟩,
   .support 33 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [63, 35] ⟨areaIndex (4,7,9),true,(35321/250000)⟩, .support 34 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [5, 37] ⟨areaIndex (3,7,9),true,(151207/1000000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(151207/1000000)⟩, ⟨areaIndex (4,7,9),true,(35321/250000)⟩, ⟨areaIndex (0,2,9),true,(104097/1000000)⟩,
   ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (3,5,9),true,(15049/40000)⟩, ⟨areaIndex (3,5,7),true,(323859/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(56519/200000)⟩, ⟨areaIndex (2,3,4),true,(386071/1000000)⟩, ⟨areaIndex (1,2,3),true,(152587/500000)⟩,
   ⟨areaIndex (0,8,9),true,(38111/125000)⟩, ⟨areaIndex (0,5,9),true,(35377/100000)⟩, ⟨areaIndex (0,3,9),true,(377491/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(152587/500000)⟩⟩, .regular ⟨.polynomial 36,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 37,[9],⟨areaIndex (2,4,5),false,(613929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[54, 67, 29, 97, 14, 9],⟨areaIndex (3,8,9),true,(112813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[54, 65, 21, 98, 6, 80, 74],⟨areaIndex (2,8,9),true,(60791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[53, 60, 95, 24, 110, 4, 91],⟨areaIndex (1,2,7),true,(15471/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[53, 38, 89, 0, 109, 104, 19],⟨areaIndex (0,4,7),true,(64121/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[53, 81, 29, 1, 86, 2, 63],⟨areaIndex (7,8,9),true,(120353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[51, 8, 88, 91, 109, 102, 17],⟨areaIndex (0,7,8),true,(753/5000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[51, 64, 89, 30, 25, 67, 65],⟨areaIndex (4,7,8),true,(96953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[51, 74, 25, 38, 108, 23],⟨areaIndex (0,4,8),true,(26139/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[9, 16, 83, 43, 116, 115, 113],⟨areaIndex (0,1,7),true,(122923/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(122923/1000000)⟩, ⟨areaIndex (0,4,8),true,(26139/200000)⟩, ⟨areaIndex (4,7,8),true,(96953/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(753/5000)⟩, ⟨areaIndex (7,8,9),true,(120353/1000000)⟩, ⟨areaIndex (0,4,7),true,(64121/250000)⟩,
   ⟨areaIndex (1,2,7),true,(15471/125000)⟩, ⟨areaIndex (2,8,9),true,(60791/500000)⟩, ⟨areaIndex (3,8,9),true,(112813/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(613929/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(152587/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[10, 17, 84, 44, 11, 96],⟨areaIndex (1,5,7),true,(17111/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[10, 72, 85, 87, 20, 90],⟨areaIndex (2,3,7),true,(40903/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[11, 73, 86, 88, 90, 20, 18],⟨areaIndex (3,7,9),true,(10289/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[52, 71, 11, 79, 27, 108, 25],⟨areaIndex (0,5,8),true,(19121/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[53, 72, 12, 80, 2, 90, 84],⟨areaIndex (2,7,8),true,(26501/250000)⟩⟩, .regular ⟨.polynomial 38,[0, 77],⟨areaIndex (2,3,5),true,(352927/500000)⟩⟩,
   .regular ⟨.polynomial 39,[38, 11, 92],⟨areaIndex (0,2,4),true,(7023/15625)⟩⟩, .regular ⟨.polynomial 0,[113, 8, 83],⟨areaIndex (0,3,4),true,(63339/200000)⟩⟩,
   .regular ⟨.polynomial 40,[114, 4, 81],⟨areaIndex (0,3,5),true,(37721/100000)⟩⟩, .regular ⟨.polynomial 41,[52, 111, 6],⟨areaIndex (0,3,9),true,(442701/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 112, 23],⟨areaIndex (0,4,9),true,(30673/62500)⟩⟩, .regular ⟨.polynomial 42,[14, 113, 15],⟨areaIndex (0,8,9),true,(363953/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(363953/1000000)⟩, ⟨areaIndex (0,4,9),true,(30673/62500)⟩, ⟨areaIndex (0,3,9),true,(442701/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37721/100000)⟩, ⟨areaIndex (0,3,4),true,(63339/200000)⟩, ⟨areaIndex (0,2,4),true,(7023/15625)⟩,
   ⟨areaIndex (2,3,5),true,(352927/500000)⟩, ⟨areaIndex (2,7,8),true,(26501/250000)⟩, ⟨areaIndex (0,5,8),true,(19121/100000)⟩,
   ⟨areaIndex (3,7,9),true,(10289/62500)⟩, ⟨areaIndex (2,3,7),true,(40903/250000)⟩, ⟨areaIndex (1,5,7),true,(17111/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 43,[18, 107, 10],⟨areaIndex (1,2,3),true,(19019/50000)⟩⟩, .regular ⟨.polynomial 44,[108, 105, 10],⟨areaIndex (1,3,9),true,(10957/31250)⟩⟩,
   .regular ⟨.polynomial 2,[13, 106, 81],⟨areaIndex (1,5,9),true,(35711/100000)⟩⟩, .regular ⟨.polynomial 45,[91, 87, 17],⟨areaIndex (3,4,7),true,(282953/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[92, 24, 84],⟨areaIndex (3,4,9),true,(298813/1000000)⟩⟩, .regular ⟨.polynomial 47,[90, 25, 43],⟨areaIndex (3,5,9),true,(392443/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[37, 102, 12, 104, 27],⟨areaIndex (2,3,7),true,(5169/31250)⟩⟩, .regular ⟨.polynomial 4,[135, 3, 11, 114, 76],⟨areaIndex (0,3,7),true,(38411/200000)⟩⟩,
   .regular ⟨.polynomial 6,[131, 93, 126, 14, 82],⟨areaIndex (2,3,8),true,(34603/200000)⟩⟩, .regular ⟨.polynomial 48,[127, 4, 11, 97, 84],⟨areaIndex (3,8,9),true,(12673/100000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 90, 11, 98, 71],⟨areaIndex (0,4,8),true,(74357/500000)⟩⟩, .regular ⟨.polynomial 14,[103, 139, 125, 10, 37, 118, 78],⟨areaIndex (0,2,7),true,(3589/31250)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(3589/31250)⟩, ⟨areaIndex (0,4,8),true,(74357/500000)⟩, ⟨areaIndex (3,8,9),true,(12673/100000)⟩,
   ⟨areaIndex (2,3,8),true,(34603/200000)⟩, ⟨areaIndex (0,3,7),true,(38411/200000)⟩, ⟨areaIndex (2,3,7),true,(5169/31250)⟩,
   ⟨areaIndex (3,5,9),true,(392443/1000000)⟩, ⟨areaIndex (3,4,9),true,(298813/1000000)⟩, ⟨areaIndex (3,4,7),true,(282953/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(35711/100000)⟩, ⟨areaIndex (1,3,9),true,(10957/31250)⟩, ⟨areaIndex (1,2,3),true,(19019/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[91, 140, 126, 120, 46, 119, 79],⟨areaIndex (0,5,7),true,(11103/62500)⟩⟩, .regular ⟨.polynomial 17,[16, 52, 98, 18, 131, 112, 78],⟨areaIndex (0,5,8),true,(41737/200000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 112, 108, 10, 114, 97, 36],⟨areaIndex (4,7,9),true,(9149/62500)⟩⟩, .regular ⟨.polynomial 18,[123, 95, 12, 103, 13, 97, 42],⟨areaIndex (1,4,8),true,(19403/125000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 96, 110, 104, 116, 98, 43],⟨areaIndex (2,4,8),true,(31837/250000)⟩⟩, .regular ⟨.polynomial 20,[107, 36, 116, 7, 23, 97, 82],⟨areaIndex (5,8,9),true,(212823/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[6, 35, 116],⟨areaIndex (0,2,4),true,(116083/250000)⟩⟩, .regular ⟨.polynomial 51,[7, 34, 26],⟨areaIndex (0,2,8),true,(92863/250000)⟩⟩,
   .regular ⟨.polynomial 21,[138, 9, 108],⟨areaIndex (0,3,4),true,(167357/500000)⟩⟩, .regular ⟨.polynomial 22,[139, 7, 106],⟨areaIndex (0,3,5),true,(78937/200000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 136, 31],⟨areaIndex (0,3,9),true,(449679/1000000)⟩⟩, .regular ⟨.polynomial 52,[40, 137, 8],⟨areaIndex (0,4,9),true,(123967/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(123967/250000)⟩, ⟨areaIndex (0,3,9),true,(449679/1000000)⟩, ⟨areaIndex (0,3,5),true,(78937/200000)⟩,
   ⟨areaIndex (0,3,4),true,(167357/500000)⟩, ⟨areaIndex (0,2,8),true,(92863/250000)⟩, ⟨areaIndex (0,2,4),true,(116083/250000)⟩,
   ⟨areaIndex (5,8,9),true,(212823/1000000)⟩, ⟨areaIndex (2,4,8),true,(31837/250000)⟩, ⟨areaIndex (1,4,8),true,(19403/125000)⟩,
   ⟨areaIndex (4,7,9),true,(9149/62500)⟩, ⟨areaIndex (0,5,8),true,(41737/200000)⟩, ⟨areaIndex (0,5,7),true,(11103/62500)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[11, 138, 103],⟨areaIndex (0,5,9),true,(5682/15625)⟩⟩, .regular ⟨.polynomial 26,[43, 132, 18],⟨areaIndex (1,2,3),true,(11943/31250)⟩⟩,
   .regular ⟨.polynomial 53,[80, 10, 114],⟨areaIndex (1,3,4),true,(391919/1000000)⟩⟩, .regular ⟨.polynomial 27,[18, 10, 115],⟨areaIndex (2,3,4),true,(393363/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[116, 18, 108],⟨areaIndex (3,4,9),true,(31273/100000)⟩⟩, .regular ⟨.polynomial 30,[114, 19, 11],⟨areaIndex (3,5,9),true,(432553/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[4],⟨areaIndex (1,2,5),true,(11943/31250)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(606637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[108, 130, 49, 20, 32, 51, 112],⟨areaIndex (7,8,9),true,(133199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[108, 121, 22, 151, 10, 4],⟨areaIndex (3,8,9),true,(130301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[106, 113, 148, 21, 163, 3, 144],⟨areaIndex (1,2,7),true,(26987/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[107, 114, 149, 22, 24, 117, 115],⟨areaIndex (4,7,8),true,(101079/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(101079/1000000)⟩, ⟨areaIndex (1,2,7),true,(26987/200000)⟩, ⟨areaIndex (3,8,9),true,(130301/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(133199/1000000)⟩, ⟨areaIndex (2,4,5),false,(606637/1000000)⟩, ⟨areaIndex (1,2,5),true,(11943/31250)⟩,
   ⟨areaIndex (3,5,9),true,(432553/1000000)⟩, ⟨areaIndex (3,4,9),true,(31273/100000)⟩, ⟨areaIndex (2,3,4),true,(393363/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(391919/1000000)⟩, ⟨areaIndex (1,2,3),true,(11943/31250)⟩, ⟨areaIndex (0,5,9),true,(5682/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[107, 29, 143, 1, 163, 17, 15],⟨areaIndex (0,4,7),true,(26743/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[108, 30, 144, 2, 162, 17, 155],⟨areaIndex (0,7,8),true,(81583/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 121, 134, 136, 10, 44],⟨areaIndex (2,3,7),true,(84257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 122, 135, 137, 139, 10, 9],⟨areaIndex (3,7,9),true,(8937/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[101, 120, 6, 128, 19, 16],⟨areaIndex (0,4,8),true,(38243/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[102, 121, 7, 129, 2, 139, 133],⟨areaIndex (2,7,8),true,(106907/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 126],⟨areaIndex (2,3,5),true,(706757/1000000)⟩⟩, .regular ⟨.polynomial 39,[31, 6, 141],⟨areaIndex (0,2,4),true,(237639/500000)⟩⟩,
   .regular ⟨.polynomial 0,[162, 3, 132],⟨areaIndex (0,3,4),true,(84743/250000)⟩⟩, .regular ⟨.polynomial 41,[37, 159, 5],⟨areaIndex (0,3,9),true,(92759/200000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 160, 31],⟨areaIndex (0,4,9),true,(253407/500000)⟩⟩, .regular ⟨.polynomial 42,[9, 161, 14],⟨areaIndex (0,8,9),true,(77873/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(77873/200000)⟩, ⟨areaIndex (0,4,9),true,(253407/500000)⟩, ⟨areaIndex (0,3,9),true,(92759/200000)⟩,
   ⟨areaIndex (0,3,4),true,(84743/250000)⟩, ⟨areaIndex (0,2,4),true,(237639/500000)⟩, ⟨areaIndex (2,3,5),true,(706757/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(106907/1000000)⟩, ⟨areaIndex (0,4,8),true,(38243/250000)⟩, ⟨areaIndex (3,7,9),true,(8937/50000)⟩,
   ⟨areaIndex (2,3,7),true,(84257/500000)⟩, ⟨areaIndex (0,7,8),true,(81583/500000)⟩, ⟨areaIndex (0,4,7),true,(26743/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 43,[13, 155, 9],⟨areaIndex (1,2,3),true,(396449/1000000)⟩⟩, .regular ⟨.polynomial 45,[137, 133, 13],⟨areaIndex (3,4,7),true,(287079/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[138, 16, 130],⟨areaIndex (3,4,9),true,(316301/1000000)⟩⟩, .regular ⟨.polynomial 47,[136, 17, 33],⟨areaIndex (3,5,9),true,(109031/250000)⟩⟩,
   .regular ⟨.polynomial 3,[24, 148, 9, 150, 20],⟨areaIndex (2,3,7),true,(168653/1000000)⟩⟩, .regular ⟨.polynomial 4,[181, 3, 8, 160, 122],⟨areaIndex (0,3,7),true,(12321/62500)⟩⟩,
   .regular ⟨.polynomial 6,[177, 139, 172, 11, 128],⟨areaIndex (2,3,8),true,(34629/200000)⟩⟩, .regular ⟨.polynomial 48,[173, 4, 9, 143, 130],⟨areaIndex (3,8,9),true,(33331/250000)⟩⟩,
   .regular ⟨.polynomial 8,[11, 136, 9, 144, 117],⟨areaIndex (0,4,8),true,(38943/250000)⟩⟩, .regular ⟨.polynomial 14,[149, 185, 171, 8, 83, 164, 124],⟨areaIndex (0,2,7),true,(11697/100000)⟩⟩,
   .regular ⟨.polynomial 15,[137, 186, 172, 166, 33, 165, 125],⟨areaIndex (0,5,7),true,(178953/1000000)⟩⟩, .regular ⟨.polynomial 54,[158, 166, 155, 32, 157, 167, 130],⟨areaIndex (4,5,7),true,(93183/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(93183/500000)⟩, ⟨areaIndex (0,5,7),true,(178953/1000000)⟩, ⟨areaIndex (0,2,7),true,(11697/100000)⟩,
   ⟨areaIndex (0,4,8),true,(38943/250000)⟩, ⟨areaIndex (3,8,9),true,(33331/250000)⟩, ⟨areaIndex (2,3,8),true,(34629/200000)⟩,
   ⟨areaIndex (0,3,7),true,(12321/62500)⟩, ⟨areaIndex (2,3,7),true,(168653/1000000)⟩, ⟨areaIndex (3,5,9),true,(109031/250000)⟩,
   ⟨areaIndex (3,4,9),true,(316301/1000000)⟩, ⟨areaIndex (3,4,7),true,(287079/1000000)⟩, ⟨areaIndex (1,2,3),true,(396449/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 17,[38, 43, 145, 16, 178, 159, 125],⟨areaIndex (0,5,8),true,(13749/62500)⟩⟩, .regular ⟨.polynomial 55,[34, 157, 11, 30, 168, 160, 83],⟨areaIndex (1,4,7),true,(201421/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 160, 156, 12, 162, 2, 84],⟨areaIndex (4,7,9),true,(30427/200000)⟩⟩, .regular ⟨.polynomial 56,[14, 145, 171, 46, 32, 151, 85],⟨areaIndex (1,4,8),true,(164931/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 144, 158, 152, 164, 146, 91],⟨areaIndex (2,4,8),true,(63727/500000)⟩⟩, .regular ⟨.polynomial 57,[194, 25, 16, 179, 193, 157, 142],⟨areaIndex (1,7,9),true,(51291/500000)⟩⟩,
   .regular ⟨.polynomial 20,[156, 85, 165, 10, 23, 146, 131],⟨areaIndex (5,8,9),true,(217313/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 30, 165],⟨areaIndex (0,2,4),true,(2387/5000)⟩⟩,
   .regular ⟨.polynomial 21,[186, 11, 156],⟨areaIndex (0,3,4),true,(85443/250000)⟩⟩, .regular ⟨.polynomial 22,[187, 8, 154],⟨areaIndex (0,3,5),true,(12687/31250)⟩⟩,
   .regular ⟨.polynomial 23,[16, 184, 30],⟨areaIndex (0,3,9),true,(117219/250000)⟩⟩, .regular ⟨.polynomial 52,[34, 185, 8],⟨areaIndex (0,4,9),true,(102513/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(102513/200000)⟩, ⟨areaIndex (0,3,9),true,(117219/250000)⟩, ⟨areaIndex (0,3,5),true,(12687/31250)⟩,
   ⟨areaIndex (0,3,4),true,(85443/250000)⟩, ⟨areaIndex (0,2,4),true,(2387/5000)⟩, ⟨areaIndex (5,8,9),true,(217313/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(51291/500000)⟩, ⟨areaIndex (2,4,8),true,(63727/500000)⟩, ⟨areaIndex (1,4,8),true,(164931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(30427/200000)⟩, ⟨areaIndex (1,4,7),true,(201421/1000000)⟩, ⟨areaIndex (0,5,8),true,(13749/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[13, 186, 151],⟨areaIndex (0,5,9),true,(364953/1000000)⟩⟩, .regular ⟨.polynomial 26,[38, 180, 20],⟨areaIndex (1,2,3),true,(99147/250000)⟩⟩,
   .regular ⟨.polynomial 53,[128, 10, 162],⟨areaIndex (1,3,4),true,(200813/500000)⟩⟩, .regular ⟨.polynomial 58,[13, 9, 12],⟨areaIndex (1,4,9),true,(228069/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 11, 164],⟨areaIndex (2,3,4),true,(393599/1000000)⟩⟩, .regular ⟨.polynomial 28,[165, 21, 157],⟨areaIndex (3,4,9),true,(79831/250000)⟩⟩,
   .regular ⟨.polynomial 30,[163, 22, 11],⟨areaIndex (3,5,9),true,(443637/1000000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(99147/250000)⟩⟩,
   .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(606401/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[157, 179, 44, 23, 33, 100, 161],⟨areaIndex (7,8,9),true,(68253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[157, 170, 25, 200, 94, 189, 20],⟨areaIndex (1,7,8),true,(29161/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[158, 171, 26, 201, 12, 5],⟨areaIndex (3,8,9),true,(134709/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134709/1000000)⟩, ⟨areaIndex (1,7,8),true,(29161/250000)⟩, ⟨areaIndex (7,8,9),true,(68253/500000)⟩,
   ⟨areaIndex (2,4,5),false,(606401/1000000)⟩, ⟨areaIndex (1,2,5),true,(99147/250000)⟩, ⟨areaIndex (3,5,9),true,(443637/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(79831/250000)⟩, ⟨areaIndex (2,3,4),true,(393599/1000000)⟩, ⟨areaIndex (1,4,9),true,(228069/500000)⟩,
   ⟨areaIndex (1,3,4),true,(200813/500000)⟩, ⟨areaIndex (1,2,3),true,(99147/250000)⟩, ⟨areaIndex (0,5,9),true,(364953/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[156, 163, 198, 25, 213, 4, 194],⟨areaIndex (1,2,7),true,(5481/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[157, 164, 199, 26, 28, 167, 165],⟨areaIndex (4,7,8),true,(51051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[157, 33, 193, 1, 213, 18, 17],⟨areaIndex (0,4,7),true,(54191/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[154, 47, 21, 194, 212, 205, 39],⟨areaIndex (0,7,8),true,(10447/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 28, 184, 186, 11, 45],⟨areaIndex (2,3,7),true,(84377/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 29, 185, 187, 189, 11, 10],⟨areaIndex (3,7,9),true,(45371/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[151, 170, 6, 178, 21, 18],⟨areaIndex (0,4,8),true,(157347/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[152, 171, 7, 179, 2, 189, 183],⟨areaIndex (2,7,8),true,(106951/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[0, 176],⟨areaIndex (2,3,5),true,(706801/1000000)⟩⟩, .regular ⟨.polynomial 39,[35, 6, 191],⟨areaIndex (0,2,4),true,(19237/40000)⟩⟩,
   .regular ⟨.polynomial 0,[212, 3, 182],⟨areaIndex (0,3,4),true,(343347/1000000)⟩⟩, .regular ⟨.polynomial 41,[41, 209, 5],⟨areaIndex (0,3,9),true,(23581/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(23581/50000)⟩, ⟨areaIndex (0,3,4),true,(343347/1000000)⟩, ⟨areaIndex (0,2,4),true,(19237/40000)⟩,
   ⟨areaIndex (2,3,5),true,(706801/1000000)⟩, ⟨areaIndex (2,7,8),true,(106951/1000000)⟩, ⟨areaIndex (0,4,8),true,(157347/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(45371/250000)⟩, ⟨areaIndex (2,3,7),true,(84377/500000)⟩, ⟨areaIndex (0,7,8),true,(10447/62500)⟩,
   ⟨areaIndex (0,4,7),true,(54191/200000)⟩, ⟨areaIndex (4,7,8),true,(51051/500000)⟩, ⟨areaIndex (1,2,7),true,(5481/40000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 1,[9, 210, 33],⟨areaIndex (0,4,9),true,(51609/100000)⟩⟩, .regular ⟨.polynomial 42,[9, 211, 15],⟨areaIndex (0,8,9),true,(198329/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 205, 9],⟨areaIndex (1,2,3),true,(398779/1000000)⟩⟩, .regular ⟨.polynomial 59,[16, 33, 17],⟨areaIndex (1,8,9),true,(88933/250000)⟩⟩,
   .regular ⟨.polynomial 45,[188, 184, 14],⟨areaIndex (3,4,7),true,(144051/500000)⟩⟩, .regular ⟨.polynomial 46,[189, 17, 181],⟨areaIndex (3,4,9),true,(320709/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[187, 18, 35],⟨areaIndex (3,5,9),true,(222511/500000)⟩⟩, .regular ⟨.polynomial 3,[26, 199, 10, 201, 22],⟨areaIndex (2,3,7),true,(168761/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[232, 3, 9, 211, 173],⟨areaIndex (0,3,7),true,(198247/1000000)⟩⟩, .regular ⟨.polynomial 6,[228, 190, 223, 12, 179],⟨areaIndex (2,3,8),true,(5411/31250)⟩⟩,
   .regular ⟨.polynomial 48,[224, 4, 10, 194, 181],⟨areaIndex (3,8,9),true,(27083/200000)⟩⟩, .regular ⟨.polynomial 8,[12, 187, 10, 195, 168],⟨areaIndex (0,4,8),true,(79143/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(79143/500000)⟩, ⟨areaIndex (3,8,9),true,(27083/200000)⟩, ⟨areaIndex (2,3,8),true,(5411/31250)⟩,
   ⟨areaIndex (0,3,7),true,(198247/1000000)⟩, ⟨areaIndex (2,3,7),true,(168761/1000000)⟩, ⟨areaIndex (3,5,9),true,(222511/500000)⟩,
   ⟨areaIndex (3,4,9),true,(320709/1000000)⟩, ⟨areaIndex (3,4,7),true,(144051/500000)⟩, ⟨areaIndex (1,8,9),true,(88933/250000)⟩,
   ⟨areaIndex (1,2,3),true,(398779/1000000)⟩, ⟨areaIndex (0,8,9),true,(198329/500000)⟩, ⟨areaIndex (0,4,9),true,(51609/100000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[200, 236, 222, 9, 134, 215, 175],⟨areaIndex (0,2,7),true,(58639/500000)⟩⟩, .regular ⟨.polynomial 15,[188, 237, 223, 217, 36, 216, 176],⟨areaIndex (0,5,7),true,(89563/500000)⟩⟩,
   .regular ⟨.polynomial 54,[209, 217, 206, 35, 208, 218, 181],⟨areaIndex (4,5,7),true,(187667/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 46, 196, 17, 229, 210, 176],⟨areaIndex (0,5,8),true,(111677/500000)⟩⟩,
   .regular ⟨.polynomial 55,[37, 208, 11, 32, 219, 211, 134],⟨areaIndex (1,4,7),true,(8297/40000)⟩⟩, .regular ⟨.polynomial 60,[193, 221, 13, 203, 37, 198, 140],⟨areaIndex (1,4,8),true,(20941/125000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 212, 208, 13, 214, 3, 136],⟨areaIndex (4,7,9),true,(30699/200000)⟩⟩, .regular ⟨.polynomial 19,[22, 195, 209, 203, 215, 197, 142],⟨areaIndex (2,4,8),true,(6373/50000)⟩⟩,
   .regular ⟨.polynomial 57,[245, 26, 17, 230, 244, 208, 193],⟨areaIndex (1,7,9),true,(25781/250000)⟩⟩, .regular ⟨.polynomial 20,[207, 136, 216, 10, 24, 197, 182],⟨areaIndex (5,8,9),true,(218699/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 31, 216],⟨areaIndex (0,2,4),true,(481233/1000000)⟩⟩, .regular ⟨.polynomial 21,[237, 11, 207],⟨areaIndex (0,3,4),true,(172143/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(172143/500000)⟩, ⟨areaIndex (0,2,4),true,(481233/1000000)⟩, ⟨areaIndex (5,8,9),true,(218699/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(25781/250000)⟩, ⟨areaIndex (2,4,8),true,(6373/50000)⟩, ⟨areaIndex (4,7,9),true,(30699/200000)⟩,
   ⟨areaIndex (1,4,8),true,(20941/125000)⟩, ⟨areaIndex (1,4,7),true,(8297/40000)⟩, ⟨areaIndex (0,5,8),true,(111677/500000)⟩,
   ⟨areaIndex (4,5,7),true,(187667/1000000)⟩, ⟨areaIndex (0,5,7),true,(89563/500000)⟩, ⟨areaIndex (0,2,7),true,(58639/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 22,[238, 8, 205],⟨areaIndex (0,3,5),true,(204677/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 235, 31],⟨areaIndex (0,3,9),true,(472731/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[35, 236, 7],⟨areaIndex (0,4,9),true,(10349/20000)⟩⟩, .regular ⟨.polynomial 24,[13, 237, 202],⟨areaIndex (0,5,9),true,(182563/500000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 231, 20],⟨areaIndex (1,2,3),true,(199393/500000)⟩⟩, .regular ⟨.polynomial 53,[179, 11, 213],⟨areaIndex (1,3,4),true,(404223/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[13, 9, 11],⟨areaIndex (1,4,9),true,(116011/250000)⟩⟩, .regular ⟨.polynomial 27,[21, 11, 215],⟨areaIndex (2,3,4),true,(98403/250000)⟩⟩,
   .regular ⟨.polynomial 28,[216, 21, 208],⟨areaIndex (3,4,9),true,(64283/200000)⟩⟩, .regular ⟨.polynomial 30,[214, 22, 11],⟨areaIndex (3,5,9),true,(223557/500000)⟩⟩,
   .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(199393/500000)⟩⟩, .regular ⟨.polynomial 37,[3],⟨areaIndex (2,4,5),false,(151597/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(151597/250000)⟩, ⟨areaIndex (1,2,5),true,(199393/500000)⟩, ⟨areaIndex (3,5,9),true,(223557/500000)⟩,
   ⟨areaIndex (3,4,9),true,(64283/200000)⟩, ⟨areaIndex (2,3,4),true,(98403/250000)⟩, ⟨areaIndex (1,4,9),true,(116011/250000)⟩,
   ⟨areaIndex (1,3,4),true,(404223/1000000)⟩, ⟨areaIndex (1,2,3),true,(199393/500000)⟩, ⟨areaIndex (0,5,9),true,(182563/500000)⟩,
   ⟨areaIndex (0,4,9),true,(10349/20000)⟩, ⟨areaIndex (0,3,9),true,(472731/1000000)⟩, ⟨areaIndex (0,3,5),true,(204677/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[208, 230, 45, 23, 34, 151, 212],⟨areaIndex (7,8,9),true,(137469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[208, 221, 25, 251, 145, 240, 20],⟨areaIndex (1,7,8),true,(11767/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[209, 222, 26, 252, 12, 5],⟨areaIndex (3,8,9),true,(5429/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[207, 214, 249, 25, 264, 4, 245],⟨areaIndex (1,2,7),true,(137343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[208, 215, 250, 26, 28, 218, 216],⟨areaIndex (4,7,8),true,(102467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[208, 33, 244, 1, 264, 18, 17],⟨areaIndex (0,4,7),true,(272027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[205, 48, 21, 245, 263, 256, 40],⟨areaIndex (0,7,8),true,(168653/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 28, 235, 237, 11, 46],⟨areaIndex (2,3,7),true,(168767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[8, 29, 236, 238, 240, 11, 10],⟨areaIndex (3,7,9),true,(9117/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[202, 221, 6, 229, 21, 18],⟨areaIndex (0,4,8),true,(15871/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[203, 222, 7, 230, 2, 240, 234],⟨areaIndex (2,7,8),true,(53477/500000)⟩⟩, .regular ⟨.polynomial 38,[0, 227],⟨areaIndex (2,3,5),true,(176701/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(176701/250000)⟩, ⟨areaIndex (2,7,8),true,(53477/500000)⟩, ⟨areaIndex (0,4,8),true,(15871/100000)⟩,
   ⟨areaIndex (3,7,9),true,(9117/50000)⟩, ⟨areaIndex (2,3,7),true,(168767/1000000)⟩, ⟨areaIndex (0,7,8),true,(168653/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(272027/1000000)⟩, ⟨areaIndex (4,7,8),true,(102467/1000000)⟩, ⟨areaIndex (1,2,7),true,(137343/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5429/40000)⟩, ⟨areaIndex (1,7,8),true,(11767/100000)⟩, ⟨areaIndex (7,8,9),true,(137469/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 39,[35, 6, 242],⟨areaIndex (0,2,4),true,(96461/200000)⟩⟩, .regular ⟨.polynomial 0,[263, 3, 233],⟨areaIndex (0,3,4),true,(34471/100000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 260, 5],⟨areaIndex (0,3,9),true,(473587/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 261, 32],⟨areaIndex (0,4,9),true,(259261/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 262, 15],⟨areaIndex (0,8,9),true,(199561/500000)⟩⟩, .regular ⟨.polynomial 43,[13, 256, 9],⟨areaIndex (1,2,3),true,(39911/100000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 33, 17],⟨areaIndex (1,8,9),true,(358263/1000000)⟩⟩, .regular ⟨.polynomial 45,[239, 235, 14],⟨areaIndex (3,4,7),true,(288467/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[240, 17, 232],⟨areaIndex (3,4,9),true,(12869/40000)⟩⟩, .regular ⟨.polynomial 47,[238, 18, 35],⟨areaIndex (3,5,9),true,(6991/15625)⟩⟩,
   .regular ⟨.polynomial 4,[282, 2, 8, 261, 223],⟨areaIndex (0,3,7),true,(99309/500000)⟩⟩, .regular ⟨.polynomial 48,[273, 2, 8, 243, 230],⟨areaIndex (3,8,9),true,(33981/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(33981/250000)⟩, ⟨areaIndex (0,3,7),true,(99309/500000)⟩, ⟨areaIndex (3,5,9),true,(6991/15625)⟩,
   ⟨areaIndex (3,4,9),true,(12869/40000)⟩, ⟨areaIndex (3,4,7),true,(288467/1000000)⟩, ⟨areaIndex (1,8,9),true,(358263/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(39911/100000)⟩, ⟨areaIndex (0,8,9),true,(199561/500000)⟩, ⟨areaIndex (0,4,9),true,(259261/500000)⟩,
   ⟨areaIndex (0,3,9),true,(473587/1000000)⟩, ⟨areaIndex (0,3,4),true,(34471/100000)⟩, ⟨areaIndex (0,2,4),true,(96461/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[10, 236, 8, 244, 217],⟨areaIndex (0,4,8),true,(31797/200000)⟩⟩, .regular ⟨.polynomial 14,[249, 285, 271, 7, 183, 264, 224],⟨areaIndex (0,2,7),true,(58661/500000)⟩⟩,
   .regular ⟨.polynomial 15,[237, 286, 272, 266, 34, 265, 225],⟨areaIndex (0,5,7),true,(44787/250000)⟩⟩, .regular ⟨.polynomial 54,[258, 266, 255, 33, 257, 267, 230],⟨areaIndex (4,5,7),true,(37603/200000)⟩⟩,
   .regular ⟨.polynomial 17,[39, 44, 245, 15, 278, 259, 225],⟨areaIndex (0,5,8),true,(44859/200000)⟩⟩, .regular ⟨.polynomial 55,[35, 257, 9, 30, 268, 260, 183],⟨areaIndex (1,4,7),true,(4171/20000)⟩⟩,
   .regular ⟨.polynomial 60,[242, 270, 11, 252, 35, 247, 189],⟨areaIndex (1,4,8),true,(168761/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 261, 257, 11, 263, 3, 185],⟨areaIndex (4,7,9),true,(153889/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[293, 23, 14, 278, 292, 256, 241],⟨areaIndex (1,7,9),true,(103251/1000000)⟩⟩, .regular ⟨.polynomial 20,[255, 184, 264, 9, 21, 245, 230],⟨areaIndex (5,8,9),true,(43807/200000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 28, 264],⟨areaIndex (0,2,4),true,(482349/1000000)⟩⟩, .regular ⟨.polynomial 21,[285, 10, 255],⟨areaIndex (0,3,4),true,(68997/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(68997/200000)⟩, ⟨areaIndex (0,2,4),true,(482349/1000000)⟩, ⟨areaIndex (5,8,9),true,(43807/200000)⟩,
   ⟨areaIndex (1,7,9),true,(103251/1000000)⟩, ⟨areaIndex (4,7,9),true,(153889/1000000)⟩, ⟨areaIndex (1,4,8),true,(168761/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(4171/20000)⟩, ⟨areaIndex (0,5,8),true,(44859/200000)⟩, ⟨areaIndex (4,5,7),true,(37603/200000)⟩,
   ⟨areaIndex (0,5,7),true,(44787/250000)⟩, ⟨areaIndex (0,2,7),true,(58661/500000)⟩, ⟨areaIndex (0,4,8),true,(31797/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[286, 7, 253],⟨areaIndex (0,3,5),true,(82059/200000)⟩⟩, .regular ⟨.polynomial 23,[14, 283, 28],⟨areaIndex (0,3,9),true,(236979/500000)⟩⟩,
   .regular ⟨.polynomial 52,[32, 284, 6],⟨areaIndex (0,4,9),true,(129729/250000)⟩⟩, .regular ⟨.polynomial 24,[12, 285, 250],⟨areaIndex (0,5,9),true,(91287/250000)⟩⟩,
   .regular ⟨.polynomial 53,[226, 9, 260],⟨areaIndex (1,3,4),true,(25341/62500)⟩⟩, .regular ⟨.polynomial 58,[11, 8, 9],⟨areaIndex (1,4,9),true,(46569/100000)⟩⟩,
   .regular ⟨.polynomial 28,[262, 18, 254],⟨areaIndex (3,4,9),true,(80481/250000)⟩⟩, .regular ⟨.polynomial 30,[260, 19, 9],⟨areaIndex (3,5,9),true,(447959/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[26],⟨areaIndex (1,2,5),true,(39911/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[253, 275, 39, 19, 28, 196, 257],⟨areaIndex (7,8,9),true,(13779/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[253, 266, 21, 296, 190, 285, 16],⟨areaIndex (1,7,8),true,(58931/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[254, 267, 22, 297, 9, 4],⟨areaIndex (3,8,9),true,(68011/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(68011/500000)⟩, ⟨areaIndex (1,7,8),true,(58931/500000)⟩, ⟨areaIndex (7,8,9),true,(13779/100000)⟩,
   ⟨areaIndex (1,2,5),true,(39911/100000)⟩, ⟨areaIndex (3,5,9),true,(447959/1000000)⟩, ⟨areaIndex (3,4,9),true,(80481/250000)⟩,
   ⟨areaIndex (1,4,9),true,(46569/100000)⟩, ⟨areaIndex (1,3,4),true,(25341/62500)⟩, ⟨areaIndex (0,5,9),true,(91287/250000)⟩,
   ⟨areaIndex (0,4,9),true,(129729/250000)⟩, ⟨areaIndex (0,3,9),true,(236979/500000)⟩, ⟨areaIndex (0,3,5),true,(82059/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[252, 259, 294, 21, 309, 3, 290],⟨areaIndex (1,2,7),true,(13739/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[253, 260, 295, 22, 24, 263, 261],⟨areaIndex (4,7,8),true,(12821/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[253, 42, 289, 1, 309, 15, 14],⟨areaIndex (0,4,7),true,(68081/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[250, 42, 18, 290, 308, 301, 34],⟨areaIndex (0,7,8),true,(84573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 24, 280, 282, 284, 9, 8],⟨areaIndex (3,7,9),true,(45637/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[246, 265, 5, 273, 17, 14],⟨areaIndex (0,4,8),true,(39777/250000)⟩⟩,
   .regular ⟨.polynomial 39,[28, 3, 284],⟨areaIndex (0,2,4),true,(241323/500000)⟩⟩, .regular ⟨.polynomial 0,[305, 1, 275],⟨areaIndex (0,3,4),true,(86277/250000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 302, 3],⟨areaIndex (0,3,9),true,(237083/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 303, 25],⟨areaIndex (0,4,9),true,(519213/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[6, 304, 12],⟨areaIndex (0,8,9),true,(6249/15625)⟩⟩, .regular ⟨.polynomial 43,[10, 298, 51],⟨areaIndex (1,2,3),true,(399157/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(399157/1000000)⟩, ⟨areaIndex (0,8,9),true,(6249/15625)⟩, ⟨areaIndex (0,4,9),true,(519213/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(237083/500000)⟩, ⟨areaIndex (0,3,4),true,(86277/250000)⟩, ⟨areaIndex (0,2,4),true,(241323/500000)⟩,
   ⟨areaIndex (0,4,8),true,(39777/250000)⟩, ⟨areaIndex (3,7,9),true,(45637/250000)⟩, ⟨areaIndex (0,7,8),true,(84573/500000)⟩,
   ⟨areaIndex (0,4,7),true,(68081/250000)⟩, ⟨areaIndex (4,7,8),true,(12821/125000)⟩, ⟨areaIndex (1,2,7),true,(13739/100000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 59,[13, 27, 14],⟨areaIndex (1,8,9),true,(358903/1000000)⟩⟩, .regular ⟨.polynomial 45,[281, 277, 11],⟨areaIndex (3,4,7),true,(36071/125000)⟩⟩,
   .regular ⟨.polynomial 46,[282, 14, 274],⟨areaIndex (3,4,9),true,(161011/500000)⟩⟩, .regular ⟨.polynomial 47,[280, 15, 29],⟨areaIndex (3,5,9),true,(448057/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[324, 2, 8, 303, 265],⟨areaIndex (0,3,7),true,(198723/1000000)⟩⟩, .regular ⟨.polynomial 48,[315, 2, 8, 285, 272],⟨areaIndex (3,8,9),true,(68037/500000)⟩⟩,
   .regular ⟨.polynomial 8,[10, 278, 8, 286, 259],⟨areaIndex (0,4,8),true,(79593/500000)⟩⟩, .regular ⟨.polynomial 14,[291, 327, 313, 7, 225, 306, 266],⟨areaIndex (0,2,7),true,(7333/62500)⟩⟩,
   .regular ⟨.polynomial 15,[279, 328, 314, 308, 28, 307, 267],⟨areaIndex (0,5,7),true,(179151/1000000)⟩⟩, .regular ⟨.polynomial 54,[300, 308, 297, 28, 299, 309, 272],⟨areaIndex (4,5,7),true,(9409/50000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 86, 287, 15, 320, 301, 267],⟨areaIndex (0,5,8),true,(4491/20000)⟩⟩, .regular ⟨.polynomial 55,[30, 299, 9, 26, 310, 302, 225],⟨areaIndex (1,4,7),true,(26103/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(26103/125000)⟩, ⟨areaIndex (0,5,8),true,(4491/20000)⟩, ⟨areaIndex (4,5,7),true,(9409/50000)⟩,
   ⟨areaIndex (0,5,7),true,(179151/1000000)⟩, ⟨areaIndex (0,2,7),true,(7333/62500)⟩, ⟨areaIndex (0,4,8),true,(79593/500000)⟩,
   ⟨areaIndex (3,8,9),true,(68037/500000)⟩, ⟨areaIndex (0,3,7),true,(198723/1000000)⟩, ⟨areaIndex (3,5,9),true,(448057/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(161011/500000)⟩, ⟨areaIndex (3,4,7),true,(36071/125000)⟩, ⟨areaIndex (1,8,9),true,(358903/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[284, 312, 11, 294, 30, 289, 231],⟨areaIndex (1,4,8),true,(169031/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 303, 299, 11, 305, 3, 227],⟨areaIndex (4,7,9),true,(77001/500000)⟩⟩,
   .regular ⟨.polynomial 57,[335, 21, 14, 320, 334, 298, 283],⟨areaIndex (1,7,9),true,(51639/500000)⟩⟩, .regular ⟨.polynomial 20,[297, 226, 306, 9, 63, 287, 272],⟨areaIndex (5,8,9),true,(109567/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 25, 306],⟨areaIndex (0,2,4),true,(120663/250000)⟩⟩, .regular ⟨.polynomial 21,[327, 10, 297],⟨areaIndex (0,3,4),true,(172593/500000)⟩⟩,
   .regular ⟨.polynomial 22,[328, 7, 295],⟨areaIndex (0,3,5),true,(8211/20000)⟩⟩, .regular ⟨.polynomial 23,[14, 325, 26],⟨areaIndex (0,3,9),true,(474271/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[29, 326, 6],⟨areaIndex (0,4,9),true,(259663/500000)⟩⟩, .regular ⟨.polynomial 24,[12, 327, 292],⟨areaIndex (0,5,9),true,(365151/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[268, 9, 302],⟨areaIndex (1,3,4),true,(202863/500000)⟩⟩, .regular ⟨.polynomial 58,[11, 8, 9],⟨areaIndex (1,4,9),true,(58263/125000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(58263/125000)⟩, ⟨areaIndex (1,3,4),true,(202863/500000)⟩, ⟨areaIndex (0,5,9),true,(365151/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(259663/500000)⟩, ⟨areaIndex (0,3,9),true,(474271/1000000)⟩, ⟨areaIndex (0,3,5),true,(8211/20000)⟩,
   ⟨areaIndex (0,3,4),true,(172593/500000)⟩, ⟨areaIndex (0,2,4),true,(120663/250000)⟩, ⟨areaIndex (5,8,9),true,(109567/500000)⟩,
   ⟨areaIndex (1,7,9),true,(51639/500000)⟩, ⟨areaIndex (4,7,9),true,(77001/500000)⟩, ⟨areaIndex (1,4,8),true,(169031/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 28,[304, 18, 296],⟨areaIndex (3,4,9),true,(161037/500000)⟩⟩, .regular ⟨.polynomial 30,[302, 19, 9],⟨areaIndex (3,5,9),true,(28013/62500)⟩⟩,
   .regular ⟨.polynomial 35,[26],⟨areaIndex (1,2,5),true,(399157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[295, 317, 36, 19, 28, 238, 299],⟨areaIndex (7,8,9),true,(68947/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[295, 308, 21, 338, 232, 327, 16],⟨areaIndex (1,7,8),true,(117909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[296, 309, 22, 339, 9, 4],⟨areaIndex (3,8,9),true,(136101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[294, 301, 336, 21, 351, 3, 332],⟨areaIndex (1,2,7),true,(137397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[295, 302, 337, 22, 24, 305, 303],⟨areaIndex (4,7,8),true,(51299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[295, 84, 331, 1, 351, 15, 14],⟨areaIndex (0,4,7),true,(136203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[292, 40, 18, 332, 350, 343, 34],⟨areaIndex (0,7,8),true,(84647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[94, 24, 322, 324, 326, 9, 8],⟨areaIndex (3,7,9),true,(182609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[288, 307, 5, 315, 17, 14],⟨areaIndex (0,4,8),true,(159221/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(159221/1000000)⟩, ⟨areaIndex (3,7,9),true,(182609/1000000)⟩, ⟨areaIndex (0,7,8),true,(84647/500000)⟩,
   ⟨areaIndex (0,4,7),true,(136203/500000)⟩, ⟨areaIndex (4,7,8),true,(51299/500000)⟩, ⟨areaIndex (1,2,7),true,(137397/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(136101/1000000)⟩, ⟨areaIndex (1,7,8),true,(117909/1000000)⟩, ⟨areaIndex (7,8,9),true,(68947/500000)⟩,
   ⟨areaIndex (1,2,5),true,(399157/1000000)⟩, ⟨areaIndex (3,5,9),true,(28013/62500)⟩, ⟨areaIndex (3,4,9),true,(161037/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[28, 3, 326],⟨areaIndex (0,2,4),true,(241367/500000)⟩⟩, .regular ⟨.polynomial 0,[347, 1, 317],⟨areaIndex (0,3,4),true,(345221/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[33, 344, 3],⟨areaIndex (0,3,9),true,(118583/250000)⟩⟩, .regular ⟨.polynomial 1,[6, 345, 25],⟨areaIndex (0,4,9),true,(32463/62500)⟩⟩,
   .regular ⟨.polynomial 42,[6, 346, 12],⟨areaIndex (0,8,9),true,(100047/250000)⟩⟩, .regular ⟨.polynomial 43,[10, 340, 93],⟨areaIndex (1,2,3),true,(99791/250000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 27, 14],⟨areaIndex (1,8,9),true,(359081/1000000)⟩⟩, .regular ⟨.polynomial 45,[323, 319, 11],⟨areaIndex (3,4,7),true,(144299/500000)⟩⟩,
   .regular ⟨.polynomial 46,[324, 14, 316],⟨areaIndex (3,4,9),true,(322101/1000000)⟩⟩, .regular ⟨.polynomial 47,[322, 15, 29],⟨areaIndex (3,5,9),true,(89647/200000)⟩⟩,
   .regular ⟨.polynomial 4,[366, 2, 8, 345, 307],⟨areaIndex (0,3,7),true,(99377/500000)⟩⟩, .regular ⟨.polynomial 48,[357, 2, 8, 327, 314],⟨areaIndex (3,8,9),true,(34029/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(34029/250000)⟩, ⟨areaIndex (0,3,7),true,(99377/500000)⟩, ⟨areaIndex (3,5,9),true,(89647/200000)⟩,
   ⟨areaIndex (3,4,9),true,(322101/1000000)⟩, ⟨areaIndex (3,4,7),true,(144299/500000)⟩, ⟨areaIndex (1,8,9),true,(359081/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(99791/250000)⟩, ⟨areaIndex (0,8,9),true,(100047/250000)⟩, ⟨areaIndex (0,4,9),true,(32463/62500)⟩,
   ⟨areaIndex (0,3,9),true,(118583/250000)⟩, ⟨areaIndex (0,3,4),true,(345221/1000000)⟩, ⟨areaIndex (0,2,4),true,(241367/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 8,[10, 320, 8, 328, 301],⟨areaIndex (0,4,8),true,(79621/500000)⟩⟩, .regular ⟨.polynomial 14,[333, 369, 355, 7, 267, 348, 308],⟨areaIndex (0,2,7),true,(117329/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[321, 370, 356, 350, 28, 349, 309],⟨areaIndex (0,5,7),true,(11197/62500)⟩⟩, .regular ⟨.polynomial 54,[342, 350, 339, 28, 341, 351, 314],⟨areaIndex (4,5,7),true,(23527/125000)⟩⟩,
   .regular ⟨.polynomial 17,[33, 128, 329, 15, 362, 343, 309],⟨areaIndex (0,5,8),true,(112309/500000)⟩⟩, .regular ⟨.polynomial 55,[30, 341, 9, 26, 352, 344, 267],⟨areaIndex (1,4,7),true,(2611/12500)⟩⟩,
   .regular ⟨.polynomial 60,[326, 354, 11, 336, 30, 331, 273],⟨areaIndex (1,4,8),true,(169101/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 345, 341, 11, 347, 3, 269],⟨areaIndex (4,7,9),true,(154033/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[377, 21, 14, 362, 376, 340, 325],⟨areaIndex (1,7,9),true,(20657/200000)⟩⟩, .regular ⟨.polynomial 20,[339, 268, 348, 9, 105, 329, 314],⟨areaIndex (5,8,9),true,(109581/500000)⟩⟩,
   .regular ⟨.polynomial 50,[8, 25, 348],⟨areaIndex (0,2,4),true,(96547/200000)⟩⟩, .regular ⟨.polynomial 21,[369, 10, 339],⟨areaIndex (0,3,4),true,(172621/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(172621/500000)⟩, ⟨areaIndex (0,2,4),true,(96547/200000)⟩, ⟨areaIndex (5,8,9),true,(109581/500000)⟩,
   ⟨areaIndex (1,7,9),true,(20657/200000)⟩, ⟨areaIndex (4,7,9),true,(154033/1000000)⟩, ⟨areaIndex (1,4,8),true,(169101/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(2611/12500)⟩, ⟨areaIndex (0,5,8),true,(112309/500000)⟩, ⟨areaIndex (4,5,7),true,(23527/125000)⟩,
   ⟨areaIndex (0,5,7),true,(11197/62500)⟩, ⟨areaIndex (0,2,7),true,(117329/1000000)⟩, ⟨areaIndex (0,4,8),true,(79621/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 22,[370, 7, 337],⟨areaIndex (0,3,5),true,(205309/500000)⟩⟩, .regular ⟨.polynomial 23,[14, 367, 26],⟨areaIndex (0,3,9),true,(474363/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[29, 368, 6],⟨areaIndex (0,4,9),true,(519439/1000000)⟩⟩, .regular ⟨.polynomial 24,[12, 369, 334],⟨areaIndex (0,5,9),true,(11411/31250)⟩⟩,
   .regular ⟨.polynomial 53,[310, 9, 344],⟨areaIndex (1,3,4),true,(101449/250000)⟩⟩, .regular ⟨.polynomial 58,[11, 8, 9],⟨areaIndex (1,4,9),true,(233099/500000)⟩⟩,
   .regular ⟨.polynomial 28,[346, 18, 338],⟨areaIndex (3,4,9),true,(80529/250000)⟩⟩, .regular ⟨.polynomial 30,[344, 19, 9],⟨areaIndex (3,5,9),true,(224139/500000)⟩⟩,
   .regular ⟨.polynomial 35,[26],⟨areaIndex (1,2,5),true,(99791/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[337, 359, 36, 19, 28, 280, 341],⟨areaIndex (7,8,9),true,(5517/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[337, 350, 21, 380, 274, 369, 16],⟨areaIndex (1,7,8),true,(58959/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[338, 351, 22, 381, 9, 4],⟨areaIndex (3,8,9),true,(34031/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(34031/250000)⟩, ⟨areaIndex (1,7,8),true,(58959/500000)⟩, ⟨areaIndex (7,8,9),true,(5517/40000)⟩,
   ⟨areaIndex (1,2,5),true,(99791/250000)⟩, ⟨areaIndex (3,5,9),true,(224139/500000)⟩, ⟨areaIndex (3,4,9),true,(80529/250000)⟩,
   ⟨areaIndex (1,4,9),true,(233099/500000)⟩, ⟨areaIndex (1,3,4),true,(101449/250000)⟩, ⟨areaIndex (0,5,9),true,(11411/31250)⟩,
   ⟨areaIndex (0,4,9),true,(519439/1000000)⟩, ⟨areaIndex (0,3,9),true,(474363/1000000)⟩, ⟨areaIndex (0,3,5),true,(205309/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[336, 343, 378, 21, 393, 3, 374],⟨areaIndex (1,2,7),true,(68699/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[337, 344, 379, 22, 24, 347, 345],⟨areaIndex (4,7,8),true,(51303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[337, 126, 373, 1, 393, 15, 14],⟨areaIndex (0,4,7),true,(68107/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[135, 23, 363, 365, 367, 8, 7],⟨areaIndex (3,7,9),true,(91313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[329, 348, 4, 356, 16, 13],⟨areaIndex (0,4,8),true,(39813/250000)⟩⟩, .regular ⟨.polynomial 39,[27, 2, 367],⟨areaIndex (0,2,4),true,(482757/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[388, 1, 358],⟨areaIndex (0,3,4),true,(86313/250000)⟩⟩, .regular ⟨.polynomial 41,[32, 385, 3],⟨areaIndex (0,3,9),true,(23719/50000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 386, 24],⟨areaIndex (0,4,9),true,(519461/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 380, 133],⟨areaIndex (1,2,3),true,(79833/200000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 25, 12],⟨areaIndex (1,8,9),true,(44891/125000)⟩⟩, .regular ⟨.polynomial 45,[363, 359, 9],⟨areaIndex (3,4,7),true,(144303/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(144303/500000)⟩, ⟨areaIndex (1,8,9),true,(44891/125000)⟩, ⟨areaIndex (1,2,3),true,(79833/200000)⟩,
   ⟨areaIndex (0,4,9),true,(519461/1000000)⟩, ⟨areaIndex (0,3,9),true,(23719/50000)⟩, ⟨areaIndex (0,3,4),true,(86313/250000)⟩,
   ⟨areaIndex (0,2,4),true,(482757/1000000)⟩, ⟨areaIndex (0,4,8),true,(39813/250000)⟩, ⟨areaIndex (3,7,9),true,(91313/500000)⟩,
   ⟨areaIndex (0,4,7),true,(68107/250000)⟩, ⟨areaIndex (4,7,8),true,(51303/500000)⟩, ⟨areaIndex (1,2,7),true,(68699/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[364, 12, 356],⟨areaIndex (3,4,9),true,(80531/250000)⟩⟩, .regular ⟨.polynomial 47,[362, 13, 27],⟨areaIndex (3,5,9),true,(224143/500000)⟩⟩,
   .regular ⟨.polynomial 4,[406, 2, 7, 385, 347],⟨areaIndex (0,3,7),true,(99381/500000)⟩⟩, .regular ⟨.polynomial 48,[397, 2, 7, 367, 354],⟨areaIndex (3,8,9),true,(2127/15625)⟩⟩,
   .regular ⟨.polynomial 8,[9, 360, 7, 368, 341],⟨areaIndex (0,4,8),true,(79629/500000)⟩⟩, .regular ⟨.polynomial 54,[380, 388, 377, 24, 379, 389, 352],⟨areaIndex (4,5,7),true,(94113/500000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 166, 367, 12, 400, 381, 347],⟨areaIndex (0,5,8),true,(224637/1000000)⟩⟩, .regular ⟨.polynomial 55,[26, 379, 7, 22, 390, 382, 305],⟨areaIndex (1,4,7),true,(208893/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[364, 392, 9, 374, 26, 369, 311],⟨areaIndex (1,4,8),true,(169117/1000000)⟩⟩, .regular ⟨.polynomial 49,[7, 383, 379, 9, 385, 3, 307],⟨areaIndex (4,7,9),true,(77021/500000)⟩⟩,
   .regular ⟨.polynomial 20,[376, 305, 385, 6, 142, 366, 351],⟨areaIndex (5,8,9),true,(21917/100000)⟩⟩, .regular ⟨.polynomial 21,[405, 6, 375],⟨areaIndex (0,3,4),true,(172629/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(172629/500000)⟩, ⟨areaIndex (5,8,9),true,(21917/100000)⟩, ⟨areaIndex (4,7,9),true,(77021/500000)⟩,
   ⟨areaIndex (1,4,8),true,(169117/1000000)⟩, ⟨areaIndex (1,4,7),true,(208893/1000000)⟩, ⟨areaIndex (0,5,8),true,(224637/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(94113/500000)⟩, ⟨areaIndex (0,4,8),true,(79629/500000)⟩, ⟨areaIndex (3,8,9),true,(2127/15625)⟩,
   ⟨areaIndex (0,3,7),true,(99381/500000)⟩, ⟨areaIndex (3,5,9),true,(224143/500000)⟩, ⟨areaIndex (3,4,9),true,(80531/250000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 22,[406, 5, 373],⟨areaIndex (0,3,5),true,(410637/1000000)⟩⟩, .regular ⟨.polynomial 23,[10, 403, 21],⟨areaIndex (0,3,9),true,(118597/250000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 404, 4],⟨areaIndex (0,4,9),true,(51947/100000)⟩⟩, .regular ⟨.polynomial 53,[345, 6, 379],⟨areaIndex (1,3,4),true,(101453/250000)⟩⟩,
   .regular ⟨.polynomial 28,[380, 12, 372],⟨areaIndex (3,4,9),true,(20133/62500)⟩⟩, .regular ⟨.polynomial 30,[378, 13, 6],⟨areaIndex (3,5,9),true,(224149/500000)⟩⟩,
   .regular ⟨.polynomial 35,[20],⟨areaIndex (1,2,5),true,(79833/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[370, 383, 14, 413, 307, 402, 11],⟨areaIndex (1,7,8),true,(117921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[371, 384, 15, 414, 6, 3],⟨areaIndex (3,8,9),true,(13613/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[369, 376, 411, 54, 16, 379, 377],⟨areaIndex (4,7,8),true,(6413/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[369, 158, 405, 33, 425, 28, 10],⟨areaIndex (0,4,7),true,(136217/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[167, 17, 395, 397, 399, 6, 5],⟨areaIndex (3,7,9),true,(182631/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(182631/1000000)⟩, ⟨areaIndex (0,4,7),true,(136217/500000)⟩, ⟨areaIndex (4,7,8),true,(6413/62500)⟩,
   ⟨areaIndex (3,8,9),true,(13613/100000)⟩, ⟨areaIndex (1,7,8),true,(117921/1000000)⟩, ⟨areaIndex (1,2,5),true,(79833/200000)⟩,
   ⟨areaIndex (3,5,9),true,(224149/500000)⟩, ⟨areaIndex (3,4,9),true,(20133/62500)⟩, ⟨areaIndex (1,3,4),true,(101453/250000)⟩,
   ⟨areaIndex (0,4,9),true,(51947/100000)⟩, ⟨areaIndex (0,3,9),true,(118597/250000)⟩, ⟨areaIndex (0,3,5),true,(410637/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[361, 380, 3, 388, 12, 9],⟨areaIndex (0,4,8),true,(159261/1000000)⟩⟩, .regular ⟨.polynomial 39,[59, 2, 399],⟨areaIndex (0,2,4),true,(482763/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[420, 1, 390],⟨areaIndex (0,3,4),true,(345261/1000000)⟩⟩, .regular ⟨.polynomial 41,[24, 417, 3],⟨areaIndex (0,3,9),true,(474393/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 418, 18],⟨areaIndex (0,4,9),true,(129869/250000)⟩⟩, .regular ⟨.polynomial 61,[40, 9, 162],⟨areaIndex (1,2,8),true,(362273/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[394, 390, 8],⟨areaIndex (3,4,7),true,(9019/31250)⟩⟩, .regular ⟨.polynomial 46,[395, 10, 387],⟨areaIndex (3,4,9),true,(32213/100000)⟩⟩,
   .regular ⟨.polynomial 4,[436, 1, 5, 415, 377],⟨areaIndex (0,3,7),true,(39753/200000)⟩⟩, .regular ⟨.polynomial 48,[427, 1, 5, 397, 384],⟨areaIndex (3,8,9),true,(136131/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[7, 390, 5, 398, 371],⟨areaIndex (0,4,8),true,(79631/500000)⟩⟩, .regular ⟨.polynomial 54,[410, 418, 407, 19, 409, 419, 382],⟨areaIndex (4,5,7),true,(47057/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(47057/250000)⟩, ⟨areaIndex (0,4,8),true,(79631/500000)⟩, ⟨areaIndex (3,8,9),true,(136131/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(39753/200000)⟩, ⟨areaIndex (3,4,9),true,(32213/100000)⟩, ⟨areaIndex (3,4,7),true,(9019/31250)⟩,
   ⟨areaIndex (1,2,8),true,(362273/1000000)⟩, ⟨areaIndex (0,4,9),true,(129869/250000)⟩, ⟨areaIndex (0,3,9),true,(474393/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(345261/1000000)⟩, ⟨areaIndex (0,2,4),true,(482763/1000000)⟩, ⟨areaIndex (0,4,8),true,(159261/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 17,[23, 196, 397, 10, 430, 411, 377],⟨areaIndex (0,5,8),true,(112321/500000)⟩⟩, .regular ⟨.polynomial 20,[403, 332, 412, 3, 169, 393, 378],⟨areaIndex (5,8,9),true,(54793/250000)⟩⟩,
   .regular ⟨.polynomial 21,[432, 3, 402],⟨areaIndex (0,3,4),true,(172631/500000)⟩⟩, .regular ⟨.polynomial 22,[433, 2, 400],⟨areaIndex (0,3,5),true,(205321/500000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 430, 16],⟨areaIndex (0,3,9),true,(118599/250000)⟩⟩, .regular ⟨.polynomial 28,[405, 7, 397],⟨areaIndex (3,4,9),true,(322131/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[403, 8, 4],⟨areaIndex (3,5,9),true,(448303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[394, 407, 8, 437, 2, 1],⟨areaIndex (3,8,9),true,(34033/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[392, 399, 434, 77, 9, 402, 400],⟨areaIndex (4,7,8),true,(102609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[392, 181, 428, 56, 448, 19, 6],⟨areaIndex (0,4,7),true,(68109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[190, 10, 418, 420, 422, 4, 3],⟨areaIndex (3,7,9),true,(22829/125000)⟩⟩, .regular ⟨.polynomial 39,[81, 1, 421],⟨areaIndex (0,2,4),true,(96553/200000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(96553/200000)⟩, ⟨areaIndex (3,7,9),true,(22829/125000)⟩, ⟨areaIndex (0,4,7),true,(68109/250000)⟩,
   ⟨areaIndex (4,7,8),true,(102609/1000000)⟩, ⟨areaIndex (3,8,9),true,(34033/250000)⟩, ⟨areaIndex (3,5,9),true,(448303/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(322131/1000000)⟩, ⟨areaIndex (0,3,9),true,(118599/250000)⟩, ⟨areaIndex (0,3,5),true,(205321/500000)⟩,
   ⟨areaIndex (0,3,4),true,(172631/500000)⟩, ⟨areaIndex (5,8,9),true,(54793/250000)⟩, ⟨areaIndex (0,5,8),true,(112321/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 41,[15, 438, 1],⟨areaIndex (0,3,9),true,(474397/1000000)⟩⟩, .regular ⟨.polynomial 45,[413, 409, 4],⟨areaIndex (3,4,7),true,(288609/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[414, 6, 406],⟨areaIndex (3,4,9),true,(80533/250000)⟩⟩, .regular ⟨.polynomial 62,[453, 183, 11, 32, 395],⟨areaIndex (0,2,5),true,(115963/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12, 212, 413, 4, 446, 427, 393],⟨areaIndex (0,5,8),true,(224643/1000000)⟩⟩, .regular ⟨.polynomial 22,[447, 0, 414],⟨areaIndex (0,3,5),true,(410643/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(410643/1000000)⟩, ⟨areaIndex (0,5,8),true,(224643/1000000)⟩, ⟨areaIndex (0,2,5),true,(115963/500000)⟩,
   ⟨areaIndex (3,4,9),true,(80533/250000)⟩, ⟨areaIndex (3,4,7),true,(288609/1000000)⟩, ⟨areaIndex (0,3,9),true,(474397/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(115963/500000)⟩,
   ⟨areaIndex (0,3,5),true,(410643/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(474397/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(11411/31250)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(79833/200000)⟩,
   ⟨areaIndex (1,2,8),true,(362273/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(98403/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(151597/250000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(53477/500000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(288609/1000000)⟩, ⟨areaIndex (3,4,9),true,(80533/250000)⟩, ⟨areaIndex (3,8,9),true,(34033/250000)⟩]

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
  have hsub : exported.all (state32.contains) = true := by decide +kernel
  intro e he
  exact hb33 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage0
