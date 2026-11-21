module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120409/1000000),(116549/200000)), ((10573/100000),(102453/200000)), ((67009/125000),(877659/1000000)), ((415981/1000000),(879663/1000000)), ((67009/125000),(877659/1000000)), ((8401/15625),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((332809/1000000),(141681/200000)), ((77891/250000),(654951/1000000)), ((845329/2000000),(169873/250000)), ((563613/1000000),(907/1000)), ((71/100),(1)), ((60207/500000),(840139/2000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) false,
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(151053012831/250000000000)⟩, ⟨areaIndex (3,4,5),false,(569132180097/1000000000000)⟩, ⟨areaIndex (2,5,8),false,(86186181389/125000000000)⟩,
   ⟨areaIndex (2,4,8),false,(909989/2000000)⟩, ⟨areaIndex (2,4,5),false,(877659/1000000)⟩, ⟨areaIndex (2,3,4),false,(57991/125000)⟩,
   ⟨areaIndex (1,5,9),false,(187736789647/200000000000)⟩, ⟨areaIndex (1,3,8),false,(1358528319511/2000000000000)⟩, ⟨areaIndex (1,3,5),false,(98727676899/100000000000)⟩,
   ⟨areaIndex (1,3,4),false,(357627952249/500000000000)⟩, ⟨areaIndex (1,2,4),false,(771929/1000000)⟩, ⟨areaIndex (0,5,9),false,(879591/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(771980957469/1000000000000)⟩, ⟨areaIndex (0,3,8),false,(330831604203/500000000000)⟩, ⟨areaIndex (0,3,5),false,(879591/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(22535722713/31250000000)⟩, ⟨areaIndex (0,2,4),false,(877659/1000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(430867819903/1000000000000)⟩, ⟨areaIndex (2,3,4),true,(122341/1000000)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(39823742689/200000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(67009/125000)⟩, ⟨areaIndex (0,2,3),true,(8714277287/31250000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(195505137401/2000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(78773524939/500000000000)⟩, ⟨areaIndex (0,1,3),true,(3791495689/25000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (151053012831/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (569132180097/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (86186181389/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,8) true false
      [((1),[4, 11]), ((-1),[2, 11]), ((-1),[10]), ((1),[2])] (909989/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (877659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (57991/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (187736789647/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (1358528319511/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98727676899/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (357627952249/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (771929/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (879591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (771980957469/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,8) true false
      [((1),[11]), ((-1),[0]), ((-1),[3, 10]), ((1),[0, 10])] (330831604203/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (879591/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (22535722713/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (877659/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (430867819903/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (122341/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (39823742689/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (67009/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (8714277287/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (195505137401/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (78773524939/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (3791495689/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 3 1 2 7 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .affine (0,4,5,8)

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .affine (1,2,7,8)

def clause9 : Clause := [(relation9.index facts false).getD []]

def terms10 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause10 : Clause := [(terms10.index facts).getD []]

theorem clause10_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause10).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms10 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms10,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms11 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause11 : Clause := [(terms11.index facts).getD []]

theorem clause11_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause11).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms11 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms11,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms12 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms13 : SignedPoly := [((1),[(1,2,8),(1,3,8)]), ((-1023/1000),[(1,2,8)]), ((1023/1000),[(1,2,3)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 2) (c := 9) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms14 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,3,4) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (0,3,5) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,2,8) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (1,3,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (2,5,9) 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 7 9 2 3 4 5

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,4,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,4,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 1 7 0 2 4 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 4 7 0 1 3 5

def clause39 : Clause := [(relation39.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   clause10_holds S hbox hs,
   clause11_holds S hbox hs,
   clause12_holds S hs,
   clause13_holds S hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[38, 37, 19],⟨areaIndex (1,4,5),true,(192559/500000)⟩⟩, .regular ⟨.polynomial 1,[31, 26, 30, 29, 3],⟨areaIndex (2,4,7),true,(13269/125000)⟩⟩,
   .regular ⟨.polynomial 2,[58, 25, 54, 33, 7],⟨areaIndex (0,3,9),true,(111829/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 26, 34, 27, 8],⟨areaIndex (3,5,9),true,(142301/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[59, 23, 51, 34, 16],⟨areaIndex (2,4,8),true,(29637/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 24, 52, 32, 8],⟨areaIndex (0,5,8),true,(57027/500000)⟩⟩,
   .regular ⟨.polynomial 6,[31, 68, 42, 62, 50, 56, 19],⟨areaIndex (1,2,7),true,(49863/500000)⟩⟩, .regular ⟨.polynomial 7,[6, 57, 27, 69, 46, 58, 22],⟨areaIndex (1,5,7),true,(451/3125)⟩⟩,
   .regular ⟨.polynomial 8,[55, 2, 27],⟨areaIndex (0,4,5),true,(150027/500000)⟩⟩, .regular ⟨.polynomial 9,[2, 45, 34],⟨areaIndex (1,2,8),true,(142863/500000)⟩⟩,
   .regular ⟨.polynomial 10,[40],⟨areaIndex (2,4,9),false,(153/500)⟩⟩, .regular ⟨.polynomial 11,[37],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,2,8),true,(142863/500000)⟩,
   ⟨areaIndex (0,4,5),true,(150027/500000)⟩, ⟨areaIndex (1,5,7),true,(451/3125)⟩, ⟨areaIndex (1,2,7),true,(49863/500000)⟩,
   ⟨areaIndex (0,5,8),true,(57027/500000)⟩, ⟨areaIndex (2,4,8),true,(29637/200000)⟩, ⟨areaIndex (3,5,9),true,(142301/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(111829/1000000)⟩, ⟨areaIndex (2,4,7),true,(13269/125000)⟩, ⟨areaIndex (1,4,5),true,(192559/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.support 12 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [3, 12] ⟨areaIndex (0,5,7),true,(122833/1000000)⟩, .support 13 ⟨areaIndex (1,2,8), areaIndex (1,3,8), areaIndex (1,2,3), (1023/1000)⟩ [3, 20] ⟨areaIndex (1,2,3),true,(48003/500000)⟩,
   .support 14 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [34, 15] ⟨areaIndex (3,5,7),true,(61891/500000)⟩, .regular ⟨.polynomial 15,[6],⟨areaIndex (0,2,5),true,(150027/500000)⟩⟩,
   .regular ⟨.polynomial 16,[40],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 17,[47],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[32, 3, 5, 68, 71, 49, 44],⟨areaIndex (2,7,9),true,(22533/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[32, 40, 65, 69, 82, 5, 9],⟨areaIndex (1,2,7),true,(120511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,9, false⟩,[33, 41, 66, 70, 77, 60, 55],⟨areaIndex (1,7,9),true,(119143/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[33, 40, 15, 68, 80, 60, 13],⟨areaIndex (1,7,8),true,(49591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[34, 41, 16, 69, 6, 26],⟨areaIndex (2,5,8),false,(12601/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[35, 42, 17, 70, 20, 46, 19],⟨areaIndex (3,8,9),true,(101207/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(101207/1000000)⟩, ⟨areaIndex (2,5,8),false,(12601/20000)⟩, ⟨areaIndex (1,7,8),true,(49591/500000)⟩,
   ⟨areaIndex (1,7,9),true,(119143/1000000)⟩, ⟨areaIndex (1,2,7),true,(120511/1000000)⟩, ⟨areaIndex (2,7,9),true,(22533/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (0,2,5),true,(150027/500000)⟩,
   ⟨areaIndex (3,5,7),true,(61891/500000)⟩, ⟨areaIndex (1,2,3),true,(48003/500000)⟩, ⟨areaIndex (0,5,7),true,(122833/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[35, 41, 69, 11, 76, 48, 47],⟨areaIndex (3,4,7),true,(132331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[36, 42, 70, 12, 74, 47, 1],⟨areaIndex (3,7,8),true,(28453/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[36, 24, 65, 6, 86, 10, 17],⟨areaIndex (0,5,7),true,(150269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[36, 2, 66, 68, 85, 76, 74],⟨areaIndex (0,7,8),true,(118063/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[34, 45, 7, 20, 70, 52, 51],⟨areaIndex (3,4,7),true,(33759/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 14, 57, 61, 92, 91, 89],⟨areaIndex (0,1,7),true,(50283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[34, 49, 57, 25, 93, 91, 90],⟨areaIndex (0,1,8),true,(56759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[35, 50, 58, 26, 15, 22],⟨areaIndex (0,5,8),true,(127179/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[36, 51, 59, 27, 63, 55, 28],⟨areaIndex (3,8,9),true,(25331/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[10, 51, 58, 61, 63, 28],⟨areaIndex (2,4,7),true,(15539/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[11, 52, 59, 62, 65, 30, 1],⟨areaIndex (3,7,9),true,(20301/200000)⟩⟩, .regular ⟨.polynomial 18,[85, 83, 6],⟨areaIndex (0,3,4),true,(80259/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(80259/250000)⟩, ⟨areaIndex (3,7,9),true,(20301/200000)⟩, ⟨areaIndex (2,4,7),true,(15539/125000)⟩,
   ⟨areaIndex (3,8,9),true,(25331/250000)⟩, ⟨areaIndex (0,5,8),true,(127179/1000000)⟩, ⟨areaIndex (0,1,8),true,(56759/500000)⟩,
   ⟨areaIndex (0,1,7),true,(50283/500000)⟩, ⟨areaIndex (3,4,7),true,(33759/250000)⟩, ⟨areaIndex (0,7,8),true,(118063/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(150269/1000000)⟩, ⟨areaIndex (3,7,8),true,(28453/250000)⟩, ⟨areaIndex (3,4,7),true,(132331/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 19,[86, 9, 21],⟨areaIndex (0,3,5),true,(367051/1000000)⟩⟩, .regular ⟨.polynomial 20,[87, 9, 11],⟨areaIndex (0,3,8),true,(2599/8000)⟩⟩,
   .regular ⟨.polynomial 21,[85, 6, 57],⟨areaIndex (0,4,5),true,(313179/1000000)⟩⟩, .regular ⟨.polynomial 22,[19, 78, 5],⟨areaIndex (1,2,4),true,(337823/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[20, 18, 65],⟨areaIndex (1,2,8),true,(312693/1000000)⟩⟩, .regular ⟨.polynomial 24,[82, 80, 12],⟨areaIndex (1,3,4),true,(80259/250000)⟩⟩,
   .regular ⟨.polynomial 25,[70, 23, 59],⟨areaIndex (2,5,9),true,(59733/200000)⟩⟩, .regular ⟨.polynomial 26,[3, 74, 86, 77, 32],⟨areaIndex (1,2,3),true,(139853/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[78, 1, 75, 74, 27],⟨areaIndex (2,4,9),true,(28039/200000)⟩⟩, .regular ⟨.polynomial 2,[101, 68, 9, 76, 27],⟨areaIndex (0,3,9),true,(2279/12500)⟩⟩,
   .regular ⟨.polynomial 28,[2, 69, 4, 77, 28],⟨areaIndex (1,3,9),true,(70037/500000)⟩⟩, .regular ⟨.polynomial 3,[80, 70, 78, 71, 29],⟨areaIndex (3,5,9),true,(3371/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(3371/15625)⟩, ⟨areaIndex (1,3,9),true,(70037/500000)⟩, ⟨areaIndex (0,3,9),true,(2279/12500)⟩,
   ⟨areaIndex (2,4,9),true,(28039/200000)⟩, ⟨areaIndex (1,2,3),true,(139853/1000000)⟩, ⟨areaIndex (2,5,9),true,(59733/200000)⟩,
   ⟨areaIndex (1,3,4),true,(80259/250000)⟩, ⟨areaIndex (1,2,8),true,(312693/1000000)⟩, ⟨areaIndex (1,2,4),true,(337823/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(313179/1000000)⟩, ⟨areaIndex (0,3,8),true,(2599/8000)⟩, ⟨areaIndex (0,3,5),true,(367051/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 29,[78, 71, 3, 72, 36],⟨areaIndex (2,3,4),true,(143767/1000000)⟩⟩, .regular ⟨.polynomial 30,[33, 68, 10, 76, 53],⟨areaIndex (0,5,8),true,(131351/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[49, 100, 70, 112, 89, 13, 65],⟨areaIndex (1,5,7),true,(38919/250000)⟩⟩, .regular ⟨.polynomial 31,[101, 8, 16, 35, 5, 79, 34],⟨areaIndex (0,7,9),true,(104283/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 69, 75, 80, 83, 72, 41],⟨areaIndex (3,5,7),true,(9797/62500)⟩⟩, .regular ⟨.polynomial 33,[4, 70, 77, 34, 83, 18, 36],⟨areaIndex (4,7,9),true,(31969/200000)⟩⟩,
   .regular ⟨.polynomial 34,[104, 27, 1],⟨areaIndex (0,3,5),true,(400021/1000000)⟩⟩, .regular ⟨.polynomial 8,[102, 5, 74],⟨areaIndex (0,4,5),true,(317351/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 35, 2],⟨areaIndex (1,4,9),true,(92997/250000)⟩⟩, .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(140267/200000)⟩⟩,
   .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(317351/1000000)⟩⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (2,4,5),false,(856233/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(856233/1000000)⟩, ⟨areaIndex (0,2,5),true,(317351/1000000)⟩, ⟨areaIndex (4,5,9),false,(140267/200000)⟩,
   ⟨areaIndex (1,4,9),true,(92997/250000)⟩, ⟨areaIndex (0,4,5),true,(317351/1000000)⟩, ⟨areaIndex (0,3,5),true,(400021/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(31969/200000)⟩, ⟨areaIndex (3,5,7),true,(9797/62500)⟩, ⟨areaIndex (0,7,9),true,(104283/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(38919/250000)⟩, ⟨areaIndex (0,5,8),true,(131351/1000000)⟩, ⟨areaIndex (2,3,4),true,(143767/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[75, 31, 108, 110, 117, 13, 3],⟨areaIndex (1,7,9),true,(135049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[75, 8, 34, 111, 114, 92, 18],⟨areaIndex (2,7,9),true,(22949/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[75, 36, 34, 112, 125, 18, 21],⟨areaIndex (1,2,7),true,(132239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[75, 82, 13, 110, 33, 102, 12],⟨areaIndex (1,7,8),true,(50731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[76, 83, 14, 111, 5, 4],⟨areaIndex (2,5,8),false,(611703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[77, 84, 15, 112, 19, 88, 17],⟨areaIndex (3,8,9),true,(118547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[77, 83, 14, 39, 30, 90, 89],⟨areaIndex (3,4,7),true,(69581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[78, 84, 15, 40, 29, 89, 1],⟨areaIndex (3,7,8),true,(3047/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[77, 1, 107, 109, 128, 13, 12],⟨areaIndex (0,5,7),true,(16209/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[78, 2, 108, 110, 38, 31, 116],⟨areaIndex (0,7,8),true,(127141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[76, 87, 9, 19, 28, 94, 93],⟨areaIndex (3,4,7),true,(8897/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 90, 98, 66, 134, 132, 131],⟨areaIndex (0,1,8),true,(7127/62500)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(7127/62500)⟩, ⟨areaIndex (3,4,7),true,(8897/62500)⟩, ⟨areaIndex (0,7,8),true,(127141/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(16209/100000)⟩, ⟨areaIndex (3,7,8),true,(3047/25000)⟩, ⟨areaIndex (3,4,7),true,(69581/500000)⟩,
   ⟨areaIndex (3,8,9),true,(118547/1000000)⟩, ⟨areaIndex (2,5,8),false,(611703/1000000)⟩, ⟨areaIndex (1,7,8),true,(50731/500000)⟩,
   ⟨areaIndex (1,2,7),true,(132239/1000000)⟩, ⟨areaIndex (2,7,9),true,(22949/200000)⟩, ⟨areaIndex (1,7,9),true,(135049/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 91, 99, 67, 13, 16],⟨areaIndex (0,5,8),true,(34469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 91, 98, 101, 103, 68],⟨areaIndex (2,4,7),true,(128041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 92, 99, 102, 105, 26, 8],⟨areaIndex (3,7,9),true,(23109/200000)⟩⟩, .regular ⟨.polynomial 18,[125, 123, 4],⟨areaIndex (0,3,4),true,(10261/31250)⟩⟩,
   .regular ⟨.polynomial 19,[126, 7, 23],⟨areaIndex (0,3,5),true,(205921/500000)⟩⟩, .regular ⟨.polynomial 20,[127, 7, 9],⟨areaIndex (0,3,8),true,(342021/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[125, 5, 97],⟨areaIndex (0,4,5),true,(80969/250000)⟩⟩, .regular ⟨.polynomial 22,[16, 118, 5],⟨areaIndex (1,2,4),true,(1104/3125)⟩⟩,
   .regular ⟨.polynomial 23,[17, 16, 105],⟨areaIndex (1,2,8),true,(326701/1000000)⟩⟩, .regular ⟨.polynomial 24,[122, 120, 10],⟨areaIndex (1,3,4),true,(10261/31250)⟩⟩,
   .regular ⟨.polynomial 36,[121, 21, 28],⟨areaIndex (1,4,9),true,(193947/500000)⟩⟩, .regular ⟨.polynomial 25,[111, 21, 100],⟨areaIndex (2,5,9),true,(60149/200000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(60149/200000)⟩, ⟨areaIndex (1,4,9),true,(193947/500000)⟩, ⟨areaIndex (1,3,4),true,(10261/31250)⟩,
   ⟨areaIndex (1,2,8),true,(326701/1000000)⟩, ⟨areaIndex (1,2,4),true,(1104/3125)⟩, ⟨areaIndex (0,4,5),true,(80969/250000)⟩,
   ⟨areaIndex (0,3,8),true,(342021/1000000)⟩, ⟨areaIndex (0,3,5),true,(205921/500000)⟩, ⟨areaIndex (0,3,4),true,(10261/31250)⟩,
   ⟨areaIndex (3,7,9),true,(23109/200000)⟩, ⟨areaIndex (2,4,7),true,(128041/1000000)⟩, ⟨areaIndex (0,5,8),true,(34469/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 26,[4, 115, 127, 35, 73],⟨areaIndex (1,2,3),true,(151063/1000000)⟩⟩, .regular ⟨.polynomial 27,[36, 1, 116, 115, 68],⟨areaIndex (2,4,9),true,(29897/200000)⟩⟩,
   .regular ⟨.polynomial 2,[142, 109, 10, 117, 68],⟨areaIndex (0,3,9),true,(184543/1000000)⟩⟩, .regular ⟨.polynomial 29,[117, 110, 1, 111, 29],⟨areaIndex (2,3,4),true,(75747/500000)⟩⟩,
   .regular ⟨.polynomial 30,[29, 107, 9, 115, 28],⟨areaIndex (0,5,8),true,(70001/500000)⟩⟩, .regular ⟨.polynomial 37,[132, 112, 6, 120, 78],⟨areaIndex (1,3,9),true,(73077/500000)⟩⟩,
   .regular ⟨.polynomial 38,[120, 60, 11, 27, 31, 129, 106],⟨areaIndex (1,5,7),true,(40487/250000)⟩⟩, .regular ⟨.polynomial 31,[141, 7, 16, 32, 4, 119, 74],⟨areaIndex (0,7,9),true,(113453/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[154, 112, 15, 131, 152, 21, 100],⟨areaIndex (0,4,7),true,(47531/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 110, 116, 121, 124, 113, 82],⟨areaIndex (3,5,7),true,(159101/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 111, 118, 32, 124, 19, 77],⟨areaIndex (4,7,9),true,(4379/25000)⟩⟩, .regular ⟨.polynomial 34,[145, 26, 1],⟨areaIndex (0,3,5),true,(414191/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(414191/1000000)⟩, ⟨areaIndex (4,7,9),true,(4379/25000)⟩, ⟨areaIndex (3,5,7),true,(159101/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(47531/500000)⟩, ⟨areaIndex (0,7,9),true,(113453/1000000)⟩, ⟨areaIndex (1,5,7),true,(40487/250000)⟩,
   ⟨areaIndex (1,3,9),true,(73077/500000)⟩, ⟨areaIndex (0,5,8),true,(70001/500000)⟩, ⟨areaIndex (2,3,4),true,(75747/500000)⟩,
   ⟨areaIndex (0,3,9),true,(184543/1000000)⟩, ⟨areaIndex (2,4,9),true,(29897/200000)⟩, ⟨areaIndex (1,2,3),true,(151063/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[143, 7, 115],⟨areaIndex (0,4,5),true,(163001/500000)⟩⟩, .regular ⟨.polynomial 35,[136, 36, 2],⟨areaIndex (1,4,9),true,(403209/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(139851/200000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(163001/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(424253/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[116, 30, 8, 151, 158, 11, 3],⟨areaIndex (1,7,9),true,(140011/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[116, 8, 33, 152, 155, 133, 18],⟨areaIndex (2,7,9),true,(22993/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[116, 35, 33, 153, 166, 18, 22],⟨areaIndex (1,2,7),true,(34251/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[116, 123, 15, 151, 74, 143, 13],⟨areaIndex (1,7,8),true,(102217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[117, 124, 16, 152, 5, 4],⟨areaIndex (2,5,8),false,(120959/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[118, 125, 17, 153, 19, 129, 58],⟨areaIndex (3,8,9),true,(23763/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[118, 124, 15, 38, 29, 129, 0],⟨areaIndex (3,7,8),true,(62043/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(62043/500000)⟩, ⟨areaIndex (3,8,9),true,(23763/200000)⟩, ⟨areaIndex (2,5,8),false,(120959/200000)⟩,
   ⟨areaIndex (1,7,8),true,(102217/1000000)⟩, ⟨areaIndex (1,2,7),true,(34251/250000)⟩, ⟨areaIndex (2,7,9),true,(22993/200000)⟩,
   ⟨areaIndex (1,7,9),true,(140011/1000000)⟩, ⟨areaIndex (2,4,5),false,(424253/500000)⟩, ⟨areaIndex (0,2,5),true,(163001/500000)⟩,
   ⟨areaIndex (4,5,9),false,(139851/200000)⟩, ⟨areaIndex (1,4,9),true,(403209/1000000)⟩, ⟨areaIndex (0,4,5),true,(163001/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[117, 37, 147, 149, 168, 12, 11],⟨areaIndex (0,5,7),true,(82529/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[118, 38, 148, 150, 37, 31, 156],⟨areaIndex (0,7,8),true,(32391/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[116, 127, 8, 19, 28, 134, 133],⟨areaIndex (3,4,7),true,(7203/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 130, 138, 106, 174, 172, 171],⟨areaIndex (0,1,8),true,(114223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 131, 139, 107, 12, 15],⟨areaIndex (0,5,8),true,(5717/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 131, 138, 141, 143, 108],⟨areaIndex (2,4,7),true,(129503/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 132, 139, 142, 145, 66, 7],⟨areaIndex (3,7,9),true,(28961/250000)⟩⟩, .regular ⟨.polynomial 18,[165, 22, 4],⟨areaIndex (0,3,4),true,(166061/500000)⟩⟩,
   .regular ⟨.polynomial 19,[166, 7, 22],⟨areaIndex (0,3,5),true,(417159/1000000)⟩⟩, .regular ⟨.polynomial 20,[167, 7, 9],⟨areaIndex (0,3,8),true,(6933/20000)⟩⟩,
   .regular ⟨.polynomial 21,[165, 5, 137],⟨areaIndex (0,4,5),true,(13157/40000)⟩⟩, .regular ⟨.polynomial 22,[15, 158, 5],⟨areaIndex (1,2,4),true,(359507/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(359507/1000000)⟩, ⟨areaIndex (0,4,5),true,(13157/40000)⟩, ⟨areaIndex (0,3,8),true,(6933/20000)⟩,
   ⟨areaIndex (0,3,5),true,(417159/1000000)⟩, ⟨areaIndex (0,3,4),true,(166061/500000)⟩, ⟨areaIndex (3,7,9),true,(28961/250000)⟩,
   ⟨areaIndex (2,4,7),true,(129503/1000000)⟩, ⟨areaIndex (0,5,8),true,(5717/40000)⟩, ⟨areaIndex (0,1,8),true,(114223/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7203/50000)⟩, ⟨areaIndex (0,7,8),true,(32391/250000)⟩, ⟨areaIndex (0,5,7),true,(82529/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[16, 15, 145],⟨areaIndex (1,2,8),true,(332221/1000000)⟩⟩, .regular ⟨.polynomial 24,[162, 160, 10],⟨areaIndex (1,3,4),true,(16503/50000)⟩⟩,
   .regular ⟨.polynomial 36,[161, 20, 27],⟨areaIndex (1,4,9),true,(408171/1000000)⟩⟩, .regular ⟨.polynomial 25,[151, 20, 140],⟨areaIndex (2,5,9),true,(60193/200000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 155, 167, 36, 113],⟨areaIndex (1,2,3),true,(19413/125000)⟩⟩, .regular ⟨.polynomial 27,[37, 1, 156, 155, 108],⟨areaIndex (2,4,9),true,(30551/200000)⟩⟩,
   .regular ⟨.polynomial 2,[182, 149, 10, 157, 108],⟨areaIndex (0,3,9),true,(185689/1000000)⟩⟩, .regular ⟨.polynomial 29,[157, 150, 1, 151, 28],⟨areaIndex (2,3,4),true,(153249/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 147, 9, 155, 27],⟨areaIndex (0,5,8),true,(71943/500000)⟩⟩, .regular ⟨.polynomial 37,[172, 152, 6, 160, 118],⟨areaIndex (1,3,9),true,(38079/250000)⟩⟩,
   .regular ⟨.polynomial 38,[160, 100, 11, 26, 30, 169, 146],⟨areaIndex (1,5,7),true,(165411/1000000)⟩⟩, .regular ⟨.polynomial 31,[181, 7, 16, 31, 4, 159, 114],⟨areaIndex (0,7,9),true,(115151/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(115151/1000000)⟩, ⟨areaIndex (1,5,7),true,(165411/1000000)⟩, ⟨areaIndex (1,3,9),true,(38079/250000)⟩,
   ⟨areaIndex (0,5,8),true,(71943/500000)⟩, ⟨areaIndex (2,3,4),true,(153249/1000000)⟩, ⟨areaIndex (0,3,9),true,(185689/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(30551/200000)⟩, ⟨areaIndex (1,2,3),true,(19413/125000)⟩, ⟨areaIndex (2,5,9),true,(60193/200000)⟩,
   ⟨areaIndex (1,4,9),true,(408171/1000000)⟩, ⟨areaIndex (1,3,4),true,(16503/50000)⟩, ⟨areaIndex (1,2,8),true,(332221/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[194, 152, 15, 171, 192, 21, 140],⟨areaIndex (0,4,7),true,(23931/250000)⟩⟩, .regular ⟨.polynomial 32,[5, 150, 156, 161, 164, 153, 122],⟨areaIndex (3,5,7),true,(79817/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 151, 158, 31, 164, 19, 117],⟨areaIndex (4,7,9),true,(2197/12500)⟩⟩, .regular ⟨.polynomial 34,[185, 26, 1],⟨areaIndex (0,3,5),true,(104423/250000)⟩⟩,
   .regular ⟨.polynomial 8,[183, 7, 155],⟨areaIndex (0,4,5),true,(164943/500000)⟩⟩, .regular ⟨.polynomial 35,[176, 35, 2],⟨areaIndex (1,4,9),true,(408771/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(139807/200000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(164943/500000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(846751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[156, 30, 8, 191, 198, 11, 3],⟨areaIndex (1,7,9),true,(28319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[156, 8, 33, 192, 195, 173, 18],⟨areaIndex (2,7,9),true,(28747/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[156, 35, 33, 193, 206, 18, 22],⟨areaIndex (1,2,7),true,(138823/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(138823/1000000)⟩, ⟨areaIndex (2,7,9),true,(28747/250000)⟩, ⟨areaIndex (1,7,9),true,(28319/200000)⟩,
   ⟨areaIndex (2,4,5),false,(846751/1000000)⟩, ⟨areaIndex (0,2,5),true,(164943/500000)⟩, ⟨areaIndex (4,5,9),false,(139807/200000)⟩,
   ⟨areaIndex (1,4,9),true,(408771/1000000)⟩, ⟨areaIndex (0,4,5),true,(164943/500000)⟩, ⟨areaIndex (0,3,5),true,(104423/250000)⟩,
   ⟨areaIndex (4,7,9),true,(2197/12500)⟩, ⟨areaIndex (3,5,7),true,(79817/500000)⟩, ⟨areaIndex (0,4,7),true,(23931/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[156, 163, 15, 191, 114, 183, 13],⟨areaIndex (1,7,8),true,(51317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[157, 164, 16, 192, 5, 4],⟨areaIndex (2,5,8),false,(120599/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[158, 165, 17, 193, 19, 169, 98],⟨areaIndex (3,8,9),true,(118953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[158, 164, 15, 38, 29, 169, 0],⟨areaIndex (3,7,8),true,(7793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[157, 37, 187, 189, 208, 12, 11],⟨areaIndex (0,5,7),true,(83009/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[158, 38, 188, 190, 37, 31, 196],⟨areaIndex (0,7,8),true,(65127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[156, 167, 8, 19, 28, 174, 173],⟨areaIndex (3,4,7),true,(144543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 170, 178, 146, 214, 212, 211],⟨areaIndex (0,1,8),true,(114267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 171, 179, 147, 12, 15],⟨areaIndex (0,5,8),true,(144927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 171, 178, 181, 183, 148],⟨areaIndex (2,4,7),true,(12989/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 172, 179, 182, 185, 106, 7],⟨areaIndex (3,7,9),true,(115933/1000000)⟩⟩, .regular ⟨.polynomial 18,[205, 22, 4],⟨areaIndex (0,3,4),true,(333267/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(333267/1000000)⟩, ⟨areaIndex (3,7,9),true,(115933/1000000)⟩, ⟨areaIndex (2,4,7),true,(12989/100000)⟩,
   ⟨areaIndex (0,5,8),true,(144927/1000000)⟩, ⟨areaIndex (0,1,8),true,(114267/1000000)⟩, ⟨areaIndex (3,4,7),true,(144543/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(65127/500000)⟩, ⟨areaIndex (0,5,7),true,(83009/500000)⟩, ⟨areaIndex (3,7,8),true,(7793/62500)⟩,
   ⟨areaIndex (3,8,9),true,(118953/1000000)⟩, ⟨areaIndex (2,5,8),false,(120599/200000)⟩, ⟨areaIndex (1,7,8),true,(51317/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[206, 7, 22],⟨areaIndex (0,3,5),true,(104663/250000)⟩⟩, .regular ⟨.polynomial 20,[207, 7, 9],⟨areaIndex (0,3,8),true,(173971/500000)⟩⟩,
   .regular ⟨.polynomial 21,[205, 5, 177],⟨areaIndex (0,4,5),true,(330927/1000000)⟩⟩, .regular ⟨.polynomial 22,[15, 198, 5],⟨areaIndex (1,2,4),true,(361713/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 15, 185],⟨areaIndex (1,2,8),true,(334457/1000000)⟩⟩, .regular ⟨.polynomial 24,[202, 200, 10],⟨areaIndex (1,3,4),true,(330543/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[201, 20, 27],⟨areaIndex (1,4,9),true,(82071/200000)⟩⟩, .regular ⟨.polynomial 25,[191, 20, 180],⟨areaIndex (2,5,9),true,(75247/250000)⟩⟩,
   .regular ⟨.polynomial 26,[4, 195, 207, 36, 153],⟨areaIndex (1,2,3),true,(39127/250000)⟩⟩, .regular ⟨.polynomial 27,[37, 1, 196, 195, 148],⟨areaIndex (2,4,9),true,(38373/250000)⟩⟩,
   .regular ⟨.polynomial 2,[222, 189, 10, 197, 148],⟨areaIndex (0,3,9),true,(186037/1000000)⟩⟩, .regular ⟨.polynomial 29,[197, 190, 1, 191, 28],⟨areaIndex (2,3,4),true,(19199/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(19199/125000)⟩, ⟨areaIndex (0,3,9),true,(186037/1000000)⟩, ⟨areaIndex (2,4,9),true,(38373/250000)⟩,
   ⟨areaIndex (1,2,3),true,(39127/250000)⟩, ⟨areaIndex (2,5,9),true,(75247/250000)⟩, ⟨areaIndex (1,4,9),true,(82071/200000)⟩,
   ⟨areaIndex (1,3,4),true,(330543/1000000)⟩, ⟨areaIndex (1,2,8),true,(334457/1000000)⟩, ⟨areaIndex (1,2,4),true,(361713/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(330927/1000000)⟩, ⟨areaIndex (0,3,8),true,(173971/500000)⟩, ⟨areaIndex (0,3,5),true,(104663/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[28, 187, 9, 195, 27],⟨areaIndex (0,5,8),true,(14527/100000)⟩⟩, .regular ⟨.polynomial 37,[212, 192, 6, 200, 158],⟨areaIndex (1,3,9),true,(7649/50000)⟩⟩,
   .regular ⟨.polynomial 38,[200, 140, 11, 26, 30, 209, 186],⟨areaIndex (1,5,7),true,(166821/1000000)⟩⟩, .regular ⟨.polynomial 31,[221, 7, 16, 31, 4, 199, 154],⟨areaIndex (0,7,9),true,(14483/125000)⟩⟩,
   .regular ⟨.polynomial 39,[234, 192, 15, 211, 232, 21, 180],⟨areaIndex (0,4,7),true,(9591/100000)⟩⟩, .regular ⟨.polynomial 32,[5, 190, 196, 201, 204, 193, 162],⟨areaIndex (3,5,7),true,(79869/500000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 191, 198, 31, 204, 19, 157],⟨areaIndex (4,7,9),true,(175899/1000000)⟩⟩, .regular ⟨.polynomial 34,[225, 26, 1],⟨areaIndex (0,3,5),true,(104689/250000)⟩⟩,
   .regular ⟨.polynomial 8,[223, 7, 195],⟨areaIndex (0,4,5),true,(33127/100000)⟩⟩, .regular ⟨.polynomial 35,[216, 35, 2],⟨areaIndex (1,4,9),true,(205247/500000)⟩⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(174753/250000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(33127/100000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(33127/100000)⟩, ⟨areaIndex (4,5,9),false,(174753/250000)⟩, ⟨areaIndex (1,4,9),true,(205247/500000)⟩,
   ⟨areaIndex (0,4,5),true,(33127/100000)⟩, ⟨areaIndex (0,3,5),true,(104689/250000)⟩, ⟨areaIndex (4,7,9),true,(175899/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(79869/500000)⟩, ⟨areaIndex (0,4,7),true,(9591/100000)⟩, ⟨areaIndex (0,7,9),true,(14483/125000)⟩,
   ⟨areaIndex (1,5,7),true,(166821/1000000)⟩, ⟨areaIndex (1,3,9),true,(7649/50000)⟩, ⟨areaIndex (0,5,8),true,(14527/100000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(105801/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[196, 30, 8, 231, 238, 11, 3],⟨areaIndex (1,7,9),true,(141921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[196, 8, 33, 232, 235, 213, 18],⟨areaIndex (2,7,9),true,(11499/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[196, 35, 33, 233, 246, 18, 22],⟨areaIndex (1,2,7),true,(1743/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[196, 203, 15, 231, 154, 223, 13],⟨areaIndex (1,7,8),true,(25701/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[197, 204, 16, 232, 5, 4],⟨areaIndex (2,5,8),false,(75321/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[198, 205, 17, 233, 19, 209, 138],⟨areaIndex (3,8,9),true,(59497/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[198, 204, 15, 38, 29, 209, 0],⟨areaIndex (3,7,8),true,(124861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[197, 37, 227, 229, 248, 12, 11],⟨areaIndex (0,5,7),true,(2599/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[198, 38, 228, 230, 37, 31, 236],⟨areaIndex (0,7,8),true,(65223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[196, 207, 8, 19, 28, 214, 213],⟨areaIndex (3,4,7),true,(9041/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 210, 218, 186, 254, 252, 251],⟨areaIndex (0,1,8),true,(28569/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(28569/250000)⟩, ⟨areaIndex (3,4,7),true,(9041/62500)⟩, ⟨areaIndex (0,7,8),true,(65223/500000)⟩,
   ⟨areaIndex (0,5,7),true,(2599/15625)⟩, ⟨areaIndex (3,7,8),true,(124861/1000000)⟩, ⟨areaIndex (3,8,9),true,(59497/500000)⟩,
   ⟨areaIndex (2,5,8),false,(75321/125000)⟩, ⟨areaIndex (1,7,8),true,(25701/250000)⟩, ⟨areaIndex (1,2,7),true,(1743/12500)⟩,
   ⟨areaIndex (2,7,9),true,(11499/100000)⟩, ⟨areaIndex (1,7,9),true,(141921/1000000)⟩, ⟨areaIndex (2,4,5),false,(105801/125000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 211, 219, 187, 12, 15],⟨areaIndex (0,5,8),true,(72797/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 211, 218, 221, 223, 188],⟨areaIndex (2,4,7),true,(64991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 212, 219, 222, 225, 146, 7],⟨areaIndex (3,7,9),true,(28989/250000)⟩⟩, .regular ⟨.polynomial 18,[245, 22, 4],⟨areaIndex (0,3,4),true,(166783/500000)⟩⟩,
   .regular ⟨.polynomial 19,[246, 7, 22],⟨areaIndex (0,3,5),true,(209537/500000)⟩⟩, .regular ⟨.polynomial 20,[247, 7, 9],⟨areaIndex (0,3,8),true,(348307/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[245, 5, 217],⟨areaIndex (0,4,5),true,(165797/500000)⟩⟩, .regular ⟨.polynomial 22,[15, 238, 5],⟨areaIndex (1,2,4),true,(181211/500000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 15, 225],⟨areaIndex (1,2,8),true,(83811/250000)⟩⟩, .regular ⟨.polynomial 24,[242, 240, 10],⟨areaIndex (1,3,4),true,(10333/31250)⟩⟩,
   .regular ⟨.polynomial 36,[241, 20, 27],⟨areaIndex (1,4,9),true,(20541/50000)⟩⟩, .regular ⟨.polynomial 25,[231, 20, 220],⟨areaIndex (2,5,9),true,(30099/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(30099/100000)⟩, ⟨areaIndex (1,4,9),true,(20541/50000)⟩, ⟨areaIndex (1,3,4),true,(10333/31250)⟩,
   ⟨areaIndex (1,2,8),true,(83811/250000)⟩, ⟨areaIndex (1,2,4),true,(181211/500000)⟩, ⟨areaIndex (0,4,5),true,(165797/500000)⟩,
   ⟨areaIndex (0,3,8),true,(348307/1000000)⟩, ⟨areaIndex (0,3,5),true,(209537/500000)⟩, ⟨areaIndex (0,3,4),true,(166783/500000)⟩,
   ⟨areaIndex (3,7,9),true,(28989/250000)⟩, ⟨areaIndex (2,4,7),true,(64991/500000)⟩, ⟨areaIndex (0,5,8),true,(72797/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 26,[4, 235, 247, 36, 193],⟨areaIndex (1,2,3),true,(156827/1000000)⟩⟩, .regular ⟨.polynomial 27,[37, 1, 236, 235, 188],⟨areaIndex (2,4,9),true,(38409/250000)⟩⟩,
   .regular ⟨.polynomial 2,[262, 229, 10, 237, 188],⟨areaIndex (0,3,9),true,(11633/62500)⟩⟩, .regular ⟨.polynomial 29,[237, 230, 1, 231, 28],⟨areaIndex (2,3,4),true,(76827/500000)⟩⟩,
   .regular ⟨.polynomial 30,[28, 227, 9, 235, 27],⟨areaIndex (0,5,8),true,(145701/1000000)⟩⟩, .regular ⟨.polynomial 37,[252, 232, 6, 240, 198],⟨areaIndex (1,3,9),true,(153121/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[240, 180, 11, 26, 30, 249, 226],⟨areaIndex (1,5,7),true,(83653/500000)⟩⟩, .regular ⟨.polynomial 31,[261, 7, 16, 31, 4, 239, 194],⟨areaIndex (0,7,9),true,(116109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 232, 15, 251, 272, 21, 220],⟨areaIndex (0,4,7),true,(2399/25000)⟩⟩, .regular ⟨.polynomial 32,[5, 230, 236, 241, 244, 233, 202],⟨areaIndex (3,5,7),true,(159757/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 231, 238, 31, 244, 19, 197],⟨areaIndex (4,7,9),true,(175929/1000000)⟩⟩, .regular ⟨.polynomial 34,[265, 26, 1],⟨areaIndex (0,3,5),true,(419093/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(419093/1000000)⟩, ⟨areaIndex (4,7,9),true,(175929/1000000)⟩, ⟨areaIndex (3,5,7),true,(159757/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(2399/25000)⟩, ⟨areaIndex (0,7,9),true,(116109/1000000)⟩, ⟨areaIndex (1,5,7),true,(83653/500000)⟩,
   ⟨areaIndex (1,3,9),true,(153121/1000000)⟩, ⟨areaIndex (0,5,8),true,(145701/1000000)⟩, ⟨areaIndex (2,3,4),true,(76827/500000)⟩,
   ⟨areaIndex (0,3,9),true,(11633/62500)⟩, ⟨areaIndex (2,4,9),true,(38409/250000)⟩, ⟨areaIndex (1,2,3),true,(156827/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 8,[263, 7, 235],⟨areaIndex (0,4,5),true,(331701/1000000)⟩⟩, .regular ⟨.polynomial 35,[256, 35, 2],⟨areaIndex (1,4,9),true,(8217/20000)⟩⟩,
   .regular ⟨.polynomial 11,[14],⟨areaIndex (4,5,9),false,(69901/100000)⟩⟩, .regular ⟨.polynomial 15,[2],⟨areaIndex (0,2,5),true,(331701/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[12],⟨areaIndex (2,4,5),false,(423173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[236, 30, 8, 271, 278, 11, 3],⟨areaIndex (1,7,9),true,(14199/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[235, 34, 32, 272, 285, 17, 21],⟨areaIndex (1,2,7),true,(139631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[235, 242, 14, 270, 193, 262, 12],⟨areaIndex (1,7,8),true,(102863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[236, 243, 15, 271, 4, 3],⟨areaIndex (2,5,8),false,(602469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[237, 244, 16, 272, 18, 248, 177],⟨areaIndex (3,8,9),true,(23801/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[237, 243, 14, 37, 28, 248, 0],⟨areaIndex (3,7,8),true,(124911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[236, 36, 266, 268, 287, 11, 10],⟨areaIndex (0,5,7),true,(41609/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(41609/250000)⟩, ⟨areaIndex (3,7,8),true,(124911/1000000)⟩, ⟨areaIndex (3,8,9),true,(23801/200000)⟩,
   ⟨areaIndex (2,5,8),false,(602469/1000000)⟩, ⟨areaIndex (1,7,8),true,(102863/1000000)⟩, ⟨areaIndex (1,2,7),true,(139631/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(14199/100000)⟩, ⟨areaIndex (2,4,5),false,(423173/500000)⟩, ⟨areaIndex (0,2,5),true,(331701/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(69901/100000)⟩, ⟨areaIndex (1,4,9),true,(8217/20000)⟩, ⟨areaIndex (0,4,5),true,(331701/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[237, 37, 267, 269, 36, 30, 275],⟨areaIndex (0,7,8),true,(65249/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[235, 246, 7, 18, 27, 253, 252],⟨areaIndex (3,4,7),true,(144681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 249, 257, 225, 293, 291, 290],⟨areaIndex (0,1,8),true,(57139/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 250, 258, 226, 11, 14],⟨areaIndex (0,5,8),true,(72897/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 250, 257, 260, 262, 227],⟨areaIndex (2,4,7),true,(130003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 251, 258, 261, 264, 185, 7],⟨areaIndex (3,7,9),true,(115961/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[284, 21, 4],⟨areaIndex (0,3,4),true,(333641/1000000)⟩⟩, .regular ⟨.polynomial 19,[285, 7, 21],⟨areaIndex (0,3,5),true,(419193/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[286, 7, 9],⟨areaIndex (0,3,8),true,(348409/1000000)⟩⟩, .regular ⟨.polynomial 21,[284, 5, 256],⟨areaIndex (0,4,5),true,(165897/500000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 277, 5],⟨areaIndex (1,2,4),true,(181317/500000)⟩⟩, .regular ⟨.polynomial 23,[16, 15, 264],⟨areaIndex (1,2,8),true,(167747/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(167747/500000)⟩, ⟨areaIndex (1,2,4),true,(181317/500000)⟩, ⟨areaIndex (0,4,5),true,(165897/500000)⟩,
   ⟨areaIndex (0,3,8),true,(348409/1000000)⟩, ⟨areaIndex (0,3,5),true,(419193/1000000)⟩, ⟨areaIndex (0,3,4),true,(333641/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115961/1000000)⟩, ⟨areaIndex (2,4,7),true,(130003/1000000)⟩, ⟨areaIndex (0,5,8),true,(72897/500000)⟩,
   ⟨areaIndex (0,1,8),true,(57139/500000)⟩, ⟨areaIndex (3,4,7),true,(144681/1000000)⟩, ⟨areaIndex (0,7,8),true,(65249/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 24,[281, 279, 10],⟨areaIndex (1,3,4),true,(330681/1000000)⟩⟩, .regular ⟨.polynomial 36,[280, 19, 26],⟨areaIndex (1,4,9),true,(410919/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 273, 285, 34, 231],⟨areaIndex (1,2,3),true,(156911/1000000)⟩⟩, .regular ⟨.polynomial 27,[35, 39, 274, 273, 226],⟨areaIndex (2,4,9),true,(76831/500000)⟩⟩,
   .regular ⟨.polynomial 2,[300, 267, 9, 275, 226],⟨areaIndex (0,3,9),true,(186151/1000000)⟩⟩, .regular ⟨.polynomial 29,[275, 268, 1, 269, 26],⟨areaIndex (2,3,4),true,(30733/200000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 265, 8, 273, 25],⟨areaIndex (0,5,8),true,(5833/40000)⟩⟩, .regular ⟨.polynomial 37,[290, 270, 5, 278, 236],⟨areaIndex (1,3,9),true,(153151/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[278, 218, 10, 25, 28, 287, 264],⟨areaIndex (1,5,7),true,(5233/31250)⟩⟩, .regular ⟨.polynomial 31,[299, 45, 15, 29, 4, 277, 232],⟨areaIndex (0,7,9),true,(116183/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[312, 270, 14, 289, 310, 20, 258],⟨areaIndex (0,4,7),true,(47987/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 268, 274, 279, 282, 271, 240],⟨areaIndex (3,5,7),true,(1997/12500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(1997/12500)⟩, ⟨areaIndex (0,4,7),true,(47987/500000)⟩, ⟨areaIndex (0,7,9),true,(116183/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(5233/31250)⟩, ⟨areaIndex (1,3,9),true,(153151/1000000)⟩, ⟨areaIndex (0,5,8),true,(5833/40000)⟩,
   ⟨areaIndex (2,3,4),true,(30733/200000)⟩, ⟨areaIndex (0,3,9),true,(186151/1000000)⟩, ⟨areaIndex (2,4,9),true,(76831/500000)⟩,
   ⟨areaIndex (1,2,3),true,(156911/1000000)⟩, ⟨areaIndex (1,4,9),true,(410919/1000000)⟩, ⟨areaIndex (1,3,4),true,(330681/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 33,[6, 269, 276, 69, 282, 18, 235],⟨areaIndex (4,7,9),true,(2749/15625)⟩⟩, .regular ⟨.polynomial 34,[303, 25, 1],⟨areaIndex (0,3,5),true,(104799/250000)⟩⟩,
   .regular ⟨.polynomial 8,[301, 7, 273],⟨areaIndex (0,4,5),true,(13273/40000)⟩⟩, .regular ⟨.polynomial 35,[294, 33, 2],⟨areaIndex (1,4,9),true,(205463/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(13273/40000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,4,5),false,(169267/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[273, 28, 7, 308, 315, 10, 2],⟨areaIndex (1,7,9),true,(28401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[272, 32, 30, 309, 322, 16, 19],⟨areaIndex (1,2,7),true,(17461/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[272, 279, 13, 307, 230, 299, 11],⟨areaIndex (1,7,8),true,(102881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[273, 280, 14, 308, 4, 3],⟨areaIndex (2,5,8),false,(301223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[274, 281, 15, 309, 17, 285, 214],⟨areaIndex (3,8,9),true,(3719/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[274, 280, 13, 35, 26, 285, 0],⟨areaIndex (3,7,8),true,(4997/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(4997/40000)⟩, ⟨areaIndex (3,8,9),true,(3719/31250)⟩, ⟨areaIndex (2,5,8),false,(301223/500000)⟩,
   ⟨areaIndex (1,7,8),true,(102881/1000000)⟩, ⟨areaIndex (1,2,7),true,(17461/125000)⟩, ⟨areaIndex (1,7,9),true,(28401/200000)⟩,
   ⟨areaIndex (2,4,5),false,(169267/200000)⟩, ⟨areaIndex (0,2,5),true,(13273/40000)⟩, ⟨areaIndex (1,4,9),true,(205463/500000)⟩,
   ⟨areaIndex (0,4,5),true,(13273/40000)⟩, ⟨areaIndex (0,3,5),true,(104799/250000)⟩, ⟨areaIndex (4,7,9),true,(2749/15625)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[273, 34, 303, 305, 324, 10, 9],⟨areaIndex (0,5,7),true,(33293/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[274, 35, 304, 306, 34, 28, 312],⟨areaIndex (0,7,8),true,(130513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[272, 283, 7, 17, 25, 290, 289],⟨areaIndex (3,4,7),true,(72343/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 286, 294, 262, 10, 12],⟨areaIndex (0,5,8),true,(145851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 286, 293, 296, 298, 263],⟨areaIndex (2,4,7),true,(16251/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 287, 294, 297, 300, 221, 6],⟨areaIndex (3,7,9),true,(57981/500000)⟩⟩,
   .regular ⟨.polynomial 18,[320, 19, 3],⟨areaIndex (0,3,4),true,(16683/50000)⟩⟩, .regular ⟨.polynomial 19,[321, 6, 19],⟨areaIndex (0,3,5),true,(16769/40000)⟩⟩,
   .regular ⟨.polynomial 20,[322, 6, 8],⟨areaIndex (0,3,8),true,(174219/500000)⟩⟩, .regular ⟨.polynomial 21,[320, 5, 292],⟨areaIndex (0,4,5),true,(331851/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 313, 5],⟨areaIndex (1,2,4),true,(45337/125000)⟩⟩, .regular ⟨.polynomial 23,[15, 14, 300],⟨areaIndex (1,2,8),true,(335569/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(335569/1000000)⟩, ⟨areaIndex (1,2,4),true,(45337/125000)⟩, ⟨areaIndex (0,4,5),true,(331851/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(174219/500000)⟩, ⟨areaIndex (0,3,5),true,(16769/40000)⟩, ⟨areaIndex (0,3,4),true,(16683/50000)⟩,
   ⟨areaIndex (3,7,9),true,(57981/500000)⟩, ⟨areaIndex (2,4,7),true,(16251/125000)⟩, ⟨areaIndex (0,5,8),true,(145851/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(72343/500000)⟩, ⟨areaIndex (0,7,8),true,(130513/1000000)⟩, ⟨areaIndex (0,5,7),true,(33293/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 24,[317, 315, 9],⟨areaIndex (1,3,4),true,(165343/500000)⟩⟩, .regular ⟨.polynomial 36,[316, 18, 24],⟨areaIndex (1,4,9),true,(410941/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[3, 309, 321, 32, 267],⟨areaIndex (1,2,3),true,(156933/1000000)⟩⟩, .regular ⟨.polynomial 27,[33, 75, 310, 309, 262],⟨areaIndex (2,4,9),true,(76833/500000)⟩⟩,
   .regular ⟨.polynomial 2,[336, 303, 9, 311, 262],⟨areaIndex (0,3,9),true,(186157/1000000)⟩⟩, .regular ⟨.polynomial 29,[311, 304, 1, 305, 62],⟨areaIndex (2,3,4),true,(153667/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 301, 8, 309, 24],⟨areaIndex (0,5,8),true,(145859/1000000)⟩⟩, .regular ⟨.polynomial 37,[326, 306, 5, 314, 272],⟨areaIndex (1,3,9),true,(76579/500000)⟩⟩,
   .regular ⟨.polynomial 38,[314, 254, 10, 24, 27, 323, 300],⟨areaIndex (1,5,7),true,(67/400)⟩⟩, .regular ⟨.polynomial 31,[335, 81, 15, 28, 4, 313, 268],⟨areaIndex (0,7,9),true,(29051/250000)⟩⟩,
   .regular ⟨.polynomial 39,[348, 306, 14, 325, 346, 19, 294],⟨areaIndex (0,4,7),true,(95977/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 304, 310, 315, 318, 307, 276],⟨areaIndex (3,5,7),true,(159761/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(159761/1000000)⟩, ⟨areaIndex (0,4,7),true,(95977/1000000)⟩, ⟨areaIndex (0,7,9),true,(29051/250000)⟩,
   ⟨areaIndex (1,5,7),true,(67/400)⟩, ⟨areaIndex (1,3,9),true,(76579/500000)⟩, ⟨areaIndex (0,5,8),true,(145859/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(153667/1000000)⟩, ⟨areaIndex (0,3,9),true,(186157/1000000)⟩, ⟨areaIndex (2,4,9),true,(76833/500000)⟩,
   ⟨areaIndex (1,2,3),true,(156933/1000000)⟩, ⟨areaIndex (1,4,9),true,(410941/1000000)⟩, ⟨areaIndex (1,3,4),true,(165343/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 33,[6, 305, 312, 105, 318, 18, 271],⟨areaIndex (4,7,9),true,(175937/1000000)⟩⟩, .regular ⟨.polynomial 34,[339, 24, 1],⟨areaIndex (0,3,5),true,(209613/500000)⟩⟩,
   .regular ⟨.polynomial 8,[337, 7, 309],⟨areaIndex (0,4,5),true,(331859/1000000)⟩⟩, .regular ⟨.polynomial 35,[330, 32, 2],⟨areaIndex (1,4,9),true,(205471/500000)⟩⟩,
   .regular ⟨.polynomial 15,[1],⟨areaIndex (0,2,5),true,(331859/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (2,4,5),false,(846333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[309, 27, 7, 344, 351, 10, 2],⟨areaIndex (1,7,9),true,(17751/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[308, 31, 29, 345, 358, 16, 19],⟨areaIndex (1,2,7),true,(27941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[308, 315, 13, 343, 266, 335, 11],⟨areaIndex (1,7,8),true,(51443/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[309, 316, 14, 344, 4, 3],⟨areaIndex (2,5,8),false,(15061/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[310, 317, 15, 345, 17, 321, 250],⟨areaIndex (3,8,9),true,(119009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[310, 316, 13, 34, 26, 321, 0],⟨areaIndex (3,7,8),true,(124929/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(124929/1000000)⟩, ⟨areaIndex (3,8,9),true,(119009/1000000)⟩, ⟨areaIndex (2,5,8),false,(15061/25000)⟩,
   ⟨areaIndex (1,7,8),true,(51443/500000)⟩, ⟨areaIndex (1,2,7),true,(27941/200000)⟩, ⟨areaIndex (1,7,9),true,(17751/125000)⟩,
   ⟨areaIndex (2,4,5),false,(846333/1000000)⟩, ⟨areaIndex (0,2,5),true,(331859/1000000)⟩, ⟨areaIndex (1,4,9),true,(205471/500000)⟩,
   ⟨areaIndex (0,4,5),true,(331859/1000000)⟩, ⟨areaIndex (0,3,5),true,(209613/500000)⟩, ⟨areaIndex (4,7,9),true,(175937/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[309, 33, 339, 341, 360, 10, 9],⟨areaIndex (0,5,7),true,(83237/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[310, 34, 340, 342, 70, 28, 348],⟨areaIndex (0,7,8),true,(130517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[308, 319, 7, 17, 25, 326, 325],⟨areaIndex (3,4,7),true,(144687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 322, 330, 298, 10, 12],⟨areaIndex (0,5,8),true,(72933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 322, 329, 332, 334, 299],⟨areaIndex (2,4,7),true,(130009/1000000)⟩⟩, .regular ⟨.polynomial 19,[355, 4, 17],⟨areaIndex (0,3,5),true,(83847/200000)⟩⟩,
   .regular ⟨.polynomial 21,[353, 2, 325],⟨areaIndex (0,4,5),true,(165933/500000)⟩⟩, .regular ⟨.polynomial 22,[11, 346, 2],⟨areaIndex (1,2,4),true,(181357/500000)⟩⟩,
   .regular ⟨.polynomial 23,[12, 11, 333],⟨areaIndex (1,2,8),true,(335591/1000000)⟩⟩, .regular ⟨.polynomial 26,[1, 340, 352, 27, 298],⟨areaIndex (1,2,3),true,(156939/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 329, 3, 337, 16],⟨areaIndex (0,5,8),true,(36467/250000)⟩⟩, .regular ⟨.polynomial 38,[341, 281, 4, 15, 18, 350, 327],⟨areaIndex (1,5,7),true,(20939/125000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(20939/125000)⟩, ⟨areaIndex (0,5,8),true,(36467/250000)⟩, ⟨areaIndex (1,2,3),true,(156939/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(335591/1000000)⟩, ⟨areaIndex (1,2,4),true,(181357/500000)⟩, ⟨areaIndex (0,4,5),true,(165933/500000)⟩,
   ⟨areaIndex (0,3,5),true,(83847/200000)⟩, ⟨areaIndex (2,4,7),true,(130009/1000000)⟩, ⟨areaIndex (0,5,8),true,(72933/500000)⟩,
   ⟨areaIndex (3,4,7),true,(144687/1000000)⟩, ⟨areaIndex (0,7,8),true,(130517/1000000)⟩, ⟨areaIndex (0,5,7),true,(83237/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 8,[359, 1, 331],⟨areaIndex (0,4,5),true,(82967/250000)⟩⟩, .regular ⟨.polynomial 15,[0],⟨areaIndex (0,2,5),true,(82967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[327, 14, 12, 364, 377, 4, 5],⟨areaIndex (1,2,7),true,(139709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[327, 334, 4, 362, 285, 354, 3],⟨areaIndex (1,7,8),true,(102887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[325, 13, 355, 357, 376, 10, 3],⟨areaIndex (0,5,7),true,(41619/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[23, 336, 344, 312, 3, 4],⟨areaIndex (0,5,8),true,(14587/100000)⟩⟩,
   .regular ⟨.polynomial 19,[368, 1, 30],⟨areaIndex (0,3,5),true,(419237/1000000)⟩⟩, .regular ⟨.polynomial 21,[366, 1, 338],⟨areaIndex (0,4,5),true,(33187/100000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 4, 345],⟨areaIndex (1,2,8),true,(83899/250000)⟩⟩, .regular ⟨.polynomial 30,[7, 340, 1, 348, 27],⟨areaIndex (0,5,8),true,(145871/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[352, 292, 2, 7, 8, 361, 338],⟨areaIndex (1,5,7),true,(33503/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[335, 342, 1, 370, 293, 362, 0],⟨areaIndex (1,7,8),true,(12861/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12861/125000)⟩, ⟨areaIndex (1,5,7),true,(33503/200000)⟩, ⟨areaIndex (0,5,8),true,(145871/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(83899/250000)⟩, ⟨areaIndex (0,4,5),true,(33187/100000)⟩, ⟨areaIndex (0,3,5),true,(419237/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(14587/100000)⟩, ⟨areaIndex (0,5,7),true,(41619/250000)⟩, ⟨areaIndex (1,7,8),true,(102887/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(139709/1000000)⟩, ⟨areaIndex (0,2,5),true,(82967/250000)⟩, ⟨areaIndex (0,4,5),true,(82967/250000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(419237/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),false,(771929/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(83899/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(12861/125000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩]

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
  have hsub : exported.all (state26.contains) = true := by decide +kernel
  intro e he
  exact hb27 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplhStage0
