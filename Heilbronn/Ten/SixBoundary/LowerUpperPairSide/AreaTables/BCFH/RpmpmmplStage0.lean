module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rpmpmmpL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(634993/1000000)), ((21139/200000),(529089/1000000)), ((123679/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((123679/250000),(881577/1000000)), ((48487/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((318147/1000000),(711733/1000000)), ((15353/50000),(655971/1000000)), ((154273/1000000),(17069/25000)), ((558089/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(840139/2000000))]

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
  [⟨areaIndex (4,5,7),false,(30543998319/50000000000)⟩, ⟨areaIndex (3,4,5),false,(115175012637/200000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(238497853/250000000)⟩, ⟨areaIndex (2,3,4),false,(126321/250000)⟩, ⟨areaIndex (1,5,9),false,(375481698321/400000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(146497175947/200000000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(91706325371/125000000000)⟩, ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(84824987363/200000000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(29431961227/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,4),true,(123679/250000)⟩, ⟨areaIndex (0,2,3),true,(33293674629/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(152324224123/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,7) true false
      [((-1),[4, 9]), ((-1),[5, 8]), ((1),[4, 5]), ((1),[8])] (30543998319/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (115175012637/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (238497853/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (126321/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (375481698321/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (146497175947/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (91706325371/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (775759536929/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (84824987363/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (29431961227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (123679/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (33293674629/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (152324224123/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (15115950089/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,4,7⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨8,0,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 4 5 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 9 2 3 4 5

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .affine (0,4,5,8)

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (1,2,4,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,4,7,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def terms12 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause12 : Clause := [(terms12.index facts).getD []]

theorem clause12_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause12).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms12 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms12,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms13 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause13 : Clause := [(terms13.index facts).getD []]

theorem clause13_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause13).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms13 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms13,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms14 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms15 : SignedPoly := [((1),[(4,5,7),(3,4,5)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(3,5,7)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms16 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation19 : Relation := .fan (0,3,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (0,3,8) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (0,4,5) 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (1,2,4) 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .fan (1,3,4) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (2,5,9) 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 1 7 0 2 4 5

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .six 2 5 0 3 7 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 5 7 2 3 4 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 8 2 3 4 9

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (0,3,5,7)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,5) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 4 7 0 1 3 5

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 4 8 2 3 5 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   clause12_holds S hbox hs,
   clause13_holds S hbox hs,
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   clause18_holds S hs,
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 18],⟨areaIndex (2,4,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 0,[3, 31, 19],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[58, 50, 57, 52, 14],⟨areaIndex (0,2,7),true,(3859/40000)⟩⟩, .regular ⟨.polynomial 2,[34, 29, 33, 32, 1],⟨areaIndex (2,4,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[60, 26, 56, 36, 8],⟨areaIndex (0,3,9),true,(50187/500000)⟩⟩, .regular ⟨.polynomial 4,[39, 27, 37, 29, 9],⟨areaIndex (3,5,9),true,(129413/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[61, 24, 53, 37, 16],⟨areaIndex (2,4,8),true,(71239/500000)⟩⟩, .regular ⟨.polynomial 6,[61, 25, 54, 35, 6],⟨areaIndex (0,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[46, 58, 27, 69, 45, 59, 20],⟨areaIndex (1,5,7),true,(1627/12500)⟩⟩, .regular ⟨.polynomial 8,[44, 24, 33, 34, 40, 29, 12],⟨areaIndex (4,7,9),true,(106397/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 2, 28],⟨areaIndex (0,4,5),true,(287837/1000000)⟩⟩, .regular ⟨.polynomial 10,[54, 48, 7],⟨areaIndex (1,2,4),true,(291223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(291223/1000000)⟩, ⟨areaIndex (0,4,5),true,(287837/1000000)⟩, ⟨areaIndex (4,7,9),true,(106397/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(1627/12500)⟩, ⟨areaIndex (0,5,8),true,(101837/1000000)⟩, ⟨areaIndex (2,4,8),true,(71239/500000)⟩,
   ⟨areaIndex (3,5,9),true,(129413/1000000)⟩, ⟨areaIndex (0,3,9),true,(50187/500000)⟩, ⟨areaIndex (2,4,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(3859/40000)⟩, ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (2,4,8),false,(509577/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[49, 48, 2],⟨areaIndex (1,4,9),true,(292397/1000000)⟩⟩, .regular ⟨.polynomial 12,[44],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 13,[41],⟨areaIndex (4,5,9),false,(721/1000)⟩⟩, .support 14 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [4, 15] ⟨areaIndex (0,5,7),true,(28989/250000)⟩,
   .support 15 ⟨areaIndex (4,5,7), areaIndex (3,4,5), areaIndex (3,5,7), (1023/1000)⟩ [35, 17] ⟨areaIndex (3,5,7),true,(121943/1000000)⟩, .regular ⟨.polynomial 16,[6],⟨areaIndex (0,2,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[42],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 18,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[33, 46, 66, 17, 72, 55, 43],⟨areaIndex (3,4,7),true,(23669/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[33, 0, 69, 71, 83, 65, 9],⟨areaIndex (1,2,7),true,(118127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[34, 1, 70, 72, 79, 61, 9],⟨areaIndex (1,7,9),true,(29569/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[34, 6, 7, 73, 76, 55, 50],⟨areaIndex (2,7,9),true,(112653/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(112653/1000000)⟩, ⟨areaIndex (1,7,9),true,(29569/250000)⟩, ⟨areaIndex (1,2,7),true,(118127/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(23669/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(287837/1000000)⟩, ⟨areaIndex (3,5,7),true,(121943/1000000)⟩, ⟨areaIndex (0,5,7),true,(28989/250000)⟩,
   ⟨areaIndex (4,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩, ⟨areaIndex (1,4,9),true,(292397/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[34, 42, 16, 71, 6, 26],⟨areaIndex (2,5,8),false,(635747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[35, 43, 17, 72, 20, 47, 19],⟨areaIndex (3,8,9),true,(12281/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[35, 41, 71, 10, 78, 50, 48],⟨areaIndex (3,4,7),true,(132307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[36, 42, 72, 11, 76, 48, 1],⟨areaIndex (3,7,8),true,(22669/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[36, 24, 65, 6, 87, 10, 17],⟨areaIndex (0,5,7),true,(146017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[36, 2, 66, 69, 87, 78, 76],⟨areaIndex (0,7,8),true,(23323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[35, 45, 7, 21, 71, 54, 52],⟨areaIndex (3,4,7),true,(134863/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 14, 60, 64, 93, 92, 90],⟨areaIndex (0,1,7),true,(100501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[34, 50, 60, 25, 14, 21],⟨areaIndex (0,5,8),true,(60729/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[35, 51, 61, 26, 65, 55, 27],⟨areaIndex (3,8,9),true,(24721/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 50, 60, 63, 65, 27],⟨areaIndex (2,4,7),true,(122363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[10, 51, 61, 64, 67, 29, 1],⟨areaIndex (3,7,9),true,(99187/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(99187/1000000)⟩, ⟨areaIndex (2,4,7),true,(122363/1000000)⟩, ⟨areaIndex (3,8,9),true,(24721/250000)⟩,
   ⟨areaIndex (0,5,8),true,(60729/500000)⟩, ⟨areaIndex (0,1,7),true,(100501/1000000)⟩, ⟨areaIndex (3,4,7),true,(134863/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23323/200000)⟩, ⟨areaIndex (0,5,7),true,(146017/1000000)⟩, ⟨areaIndex (3,7,8),true,(22669/200000)⟩,
   ⟨areaIndex (3,4,7),true,(132307/1000000)⟩, ⟨areaIndex (3,8,9),true,(12281/125000)⟩, ⟨areaIndex (2,5,8),false,(635747/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,0,1, false⟩,[37, 54, 57, 59, 97, 96, 95],⟨areaIndex (0,1,8),true,(27993/250000)⟩⟩, .regular ⟨.polynomial 19,[87, 85, 6],⟨areaIndex (0,3,4),true,(320863/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[88, 8, 10],⟨areaIndex (0,3,8),true,(4037/12500)⟩⟩, .regular ⟨.polynomial 21,[86, 6, 57],⟨areaIndex (0,4,5),true,(153729/500000)⟩⟩,
   .regular ⟨.polynomial 22,[18, 77, 5],⟨areaIndex (1,2,4),true,(33349/100000)⟩⟩, .regular ⟨.polynomial 23,[81, 78, 10],⟨areaIndex (1,3,4),true,(320863/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[71, 18, 57],⟨areaIndex (2,5,9),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 25,[2, 75, 85, 78, 29],⟨areaIndex (1,2,3),true,(68673/500000)⟩⟩,
   .regular ⟨.polynomial 26,[79, 1, 76, 75, 25],⟨areaIndex (2,4,9),true,(13857/100000)⟩⟩, .regular ⟨.polynomial 3,[101, 67, 7, 77, 25],⟨areaIndex (0,3,9),true,(89233/500000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 68, 4, 78, 26],⟨areaIndex (1,3,9),true,(139259/1000000)⟩⟩, .regular ⟨.polynomial 4,[81, 69, 79, 71, 27],⟨areaIndex (3,5,9),true,(106847/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(106847/500000)⟩, ⟨areaIndex (1,3,9),true,(139259/1000000)⟩, ⟨areaIndex (0,3,9),true,(89233/500000)⟩,
   ⟨areaIndex (2,4,9),true,(13857/100000)⟩, ⟨areaIndex (1,2,3),true,(68673/500000)⟩, ⟨areaIndex (2,5,9),true,(298653/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(320863/1000000)⟩, ⟨areaIndex (1,2,4),true,(33349/100000)⟩, ⟨areaIndex (0,4,5),true,(153729/500000)⟩,
   ⟨areaIndex (0,3,8),true,(4037/12500)⟩, ⟨areaIndex (0,3,4),true,(320863/1000000)⟩, ⟨areaIndex (0,1,8),true,(27993/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 28,[79, 70, 3, 72, 33],⟨areaIndex (2,3,4),true,(71569/500000)⟩⟩, .regular ⟨.polynomial 29,[31, 67, 9, 77, 51],⟨areaIndex (0,5,8),true,(31917/250000)⟩⟩,
   .regular ⟨.polynomial 30,[81, 18, 10, 28, 32, 87, 64],⟨areaIndex (1,5,7),true,(150679/1000000)⟩⟩, .regular ⟨.polynomial 31,[101, 8, 15, 33, 5, 80, 32],⟨areaIndex (0,7,9),true,(101139/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[3, 67, 74, 81, 84, 71, 38],⟨areaIndex (3,5,7),true,(156561/1000000)⟩⟩, .regular ⟨.polynomial 33,[75, 81, 8, 74, 85, 71, 33],⟨areaIndex (5,8,9),true,(155173/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 69, 78, 30, 85, 18, 35],⟨areaIndex (4,7,9),true,(19691/125000)⟩⟩, .regular ⟨.polynomial 34,[105, 26, 2],⟨areaIndex (0,3,5),true,(197789/500000)⟩⟩,
   .regular ⟨.polynomial 9,[103, 6, 74],⟨areaIndex (0,4,5),true,(78417/250000)⟩⟩, .regular ⟨.polynomial 11,[94, 34, 2],⟨areaIndex (1,4,9),true,(92201/250000)⟩⟩,
   .regular ⟨.polynomial 13,[15],⟨areaIndex (4,5,9),false,(701347/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(78417/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(78417/250000)⟩, ⟨areaIndex (4,5,9),false,(701347/1000000)⟩, ⟨areaIndex (1,4,9),true,(92201/250000)⟩,
   ⟨areaIndex (0,4,5),true,(78417/250000)⟩, ⟨areaIndex (0,3,5),true,(197789/500000)⟩, ⟨areaIndex (4,7,9),true,(19691/125000)⟩,
   ⟨areaIndex (5,8,9),true,(155173/1000000)⟩, ⟨areaIndex (3,5,7),true,(156561/1000000)⟩, ⟨areaIndex (0,7,9),true,(101139/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(150679/1000000)⟩, ⟨areaIndex (0,5,8),true,(31917/250000)⟩, ⟨areaIndex (2,3,4),true,(71569/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 18,[11],⟨areaIndex (2,4,5),false,(428431/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[73, 30, 109, 111, 123, 17, 20],⟨areaIndex (1,2,7),true,(64553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[74, 31, 110, 112, 119, 15, 4],⟨areaIndex (1,7,9),true,(5353/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[74, 10, 34, 113, 116, 95, 20],⟨areaIndex (2,7,9),true,(11473/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[74, 82, 14, 111, 32, 101, 13],⟨areaIndex (1,7,8),true,(25203/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[75, 83, 15, 112, 5, 4],⟨areaIndex (2,5,8),false,(30693/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[76, 84, 16, 113, 20, 88, 18],⟨areaIndex (3,8,9),true,(11771/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[76, 82, 15, 38, 29, 91, 89],⟨areaIndex (3,4,7),true,(138451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[77, 83, 16, 39, 29, 89, 1],⟨areaIndex (3,7,8),true,(60699/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[76, 1, 106, 109, 128, 13, 12],⟨areaIndex (0,5,7),true,(159433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[77, 2, 107, 110, 33, 31, 117],⟨areaIndex (0,7,8),true,(62891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[76, 86, 8, 20, 29, 95, 93],⟨areaIndex (3,4,7),true,(142091/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(142091/1000000)⟩, ⟨areaIndex (0,7,8),true,(62891/500000)⟩, ⟨areaIndex (0,5,7),true,(159433/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(60699/500000)⟩, ⟨areaIndex (3,4,7),true,(138451/1000000)⟩, ⟨areaIndex (3,8,9),true,(11771/100000)⟩,
   ⟨areaIndex (2,5,8),false,(30693/50000)⟩, ⟨areaIndex (1,7,8),true,(25203/250000)⟩, ⟨areaIndex (2,7,9),true,(11473/100000)⟩,
   ⟨areaIndex (1,7,9),true,(5353/40000)⟩, ⟨areaIndex (1,2,7),true,(64553/500000)⟩, ⟨areaIndex (2,4,5),false,(428431/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[11, 90, 100, 65, 134, 132, 131],⟨areaIndex (0,1,8),true,(28079/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[12, 91, 101, 66, 13, 16],⟨areaIndex (0,5,8),true,(8511/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 90, 100, 103, 105, 67],⟨areaIndex (2,4,7),true,(63363/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 91, 101, 104, 107, 27, 8],⟨areaIndex (3,7,9),true,(28757/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[17, 22, 93, 94, 88, 87, 30],⟨areaIndex (0,3,8),false,(141471/200000)⟩⟩, .regular ⟨.polynomial 19,[127, 125, 5],⟨areaIndex (0,3,4),true,(328091/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[128, 8, 25],⟨areaIndex (0,3,5),true,(204497/500000)⟩⟩, .regular ⟨.polynomial 20,[129, 8, 10],⟨areaIndex (0,3,8),true,(17009/50000)⟩⟩,
   .regular ⟨.polynomial 21,[127, 6, 98],⟨areaIndex (0,4,5),true,(5034/15625)⟩⟩, .regular ⟨.polynomial 22,[19, 118, 6],⟨areaIndex (1,2,4),true,(10901/31250)⟩⟩,
   .regular ⟨.polynomial 36,[20, 17, 108],⟨areaIndex (1,2,8),true,(161459/500000)⟩⟩, .regular ⟨.polynomial 23,[123, 120, 11],⟨areaIndex (1,3,4),true,(328091/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(328091/1000000)⟩, ⟨areaIndex (1,2,8),true,(161459/500000)⟩, ⟨areaIndex (1,2,4),true,(10901/31250)⟩,
   ⟨areaIndex (0,4,5),true,(5034/15625)⟩, ⟨areaIndex (0,3,8),true,(17009/50000)⟩, ⟨areaIndex (0,3,5),true,(204497/500000)⟩,
   ⟨areaIndex (0,3,4),true,(328091/1000000)⟩, ⟨areaIndex (0,3,8),false,(141471/200000)⟩, ⟨areaIndex (3,7,9),true,(28757/250000)⟩,
   ⟨areaIndex (2,4,7),true,(63363/500000)⟩, ⟨areaIndex (0,5,8),true,(8511/62500)⟩, ⟨areaIndex (0,1,8),true,(28079/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 24,[113, 20, 99],⟨areaIndex (2,5,9),true,(30073/100000)⟩⟩, .regular ⟨.polynomial 25,[3, 117, 127, 36, 71],⟨areaIndex (1,2,3),true,(1869/12500)⟩⟩,
   .regular ⟨.polynomial 26,[37, 1, 118, 117, 67],⟨areaIndex (2,4,9),true,(7461/50000)⟩⟩, .regular ⟨.polynomial 3,[143, 109, 9, 119, 67],⟨areaIndex (0,3,9),true,(180663/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[2, 110, 4, 120, 68],⟨areaIndex (1,3,9),true,(36289/250000)⟩⟩, .regular ⟨.polynomial 28,[120, 111, 2, 113, 30],⟨areaIndex (2,3,4),true,(75693/500000)⟩⟩,
   .regular ⟨.polynomial 29,[30, 108, 9, 118, 29],⟨areaIndex (0,5,8),true,(69473/500000)⟩⟩, .regular ⟨.polynomial 30,[122, 59, 10, 29, 31, 128, 105],⟨areaIndex (1,5,7),true,(39847/250000)⟩⟩,
   .regular ⟨.polynomial 31,[142, 7, 16, 32, 4, 121, 73],⟨areaIndex (0,7,9),true,(14017/125000)⟩⟩, .regular ⟨.polynomial 37,[154, 112, 14, 130, 152, 21, 99],⟨areaIndex (0,4,7),true,(94351/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[46, 87, 9, 117, 126, 112, 75],⟨areaIndex (4,8,9),true,(46507/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 110, 117, 124, 127, 114, 81],⟨areaIndex (3,5,7),true,(39767/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(39767/250000)⟩, ⟨areaIndex (4,8,9),true,(46507/500000)⟩, ⟨areaIndex (0,4,7),true,(94351/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(14017/125000)⟩, ⟨areaIndex (1,5,7),true,(39847/250000)⟩, ⟨areaIndex (0,5,8),true,(69473/500000)⟩,
   ⟨areaIndex (2,3,4),true,(75693/500000)⟩, ⟨areaIndex (1,3,9),true,(36289/250000)⟩, ⟨areaIndex (0,3,9),true,(180663/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(7461/50000)⟩, ⟨areaIndex (1,2,3),true,(1869/12500)⟩, ⟨areaIndex (2,5,9),true,(30073/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 33,[118, 124, 9, 117, 128, 114, 76],⟨areaIndex (5,8,9),true,(15841/100000)⟩⟩, .regular ⟨.polynomial 8,[7, 112, 121, 33, 128, 21, 78],⟨areaIndex (4,7,9),true,(174643/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[148, 28, 2],⟨areaIndex (0,3,5),true,(411501/1000000)⟩⟩, .regular ⟨.polynomial 9,[146, 8, 117],⟨areaIndex (0,4,5),true,(162473/500000)⟩⟩,
   .regular ⟨.polynomial 11,[137, 37, 2],⟨areaIndex (1,4,9),true,(100367/250000)⟩⟩, .regular ⟨.polynomial 13,[16],⟨areaIndex (4,5,9),false,(69927/100000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(162473/500000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(424307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[116, 32, 10, 154, 161, 15, 3],⟨areaIndex (1,7,9),true,(138809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[116, 9, 35, 155, 158, 137, 20],⟨areaIndex (2,7,9),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[29, 37, 35, 156, 168, 20, 23],⟨areaIndex (1,2,7),true,(133279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[117, 125, 16, 154, 75, 144, 15],⟨areaIndex (1,7,8),true,(3183/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(3183/31250)⟩, ⟨areaIndex (1,2,7),true,(133279/1000000)⟩, ⟨areaIndex (2,7,9),true,(114949/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(138809/1000000)⟩, ⟨areaIndex (2,4,5),false,(424307/500000)⟩, ⟨areaIndex (0,2,5),true,(162473/500000)⟩,
   ⟨areaIndex (4,5,9),false,(69927/100000)⟩, ⟨areaIndex (1,4,9),true,(100367/250000)⟩, ⟨areaIndex (0,4,5),true,(162473/500000)⟩,
   ⟨areaIndex (0,3,5),true,(411501/1000000)⟩, ⟨areaIndex (4,7,9),true,(174643/1000000)⟩, ⟨areaIndex (5,8,9),true,(15841/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[118, 126, 17, 155, 5, 4],⟨areaIndex (2,5,8),false,(303119/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[119, 127, 18, 156, 21, 131, 61],⟨areaIndex (3,8,9),true,(117973/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[119, 125, 17, 40, 30, 131, 0],⟨areaIndex (3,7,8),true,(61821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[118, 39, 148, 151, 170, 12, 11],⟨areaIndex (0,5,7),true,(162887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[119, 40, 149, 152, 39, 32, 159],⟨areaIndex (0,7,8),true,(12813/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[118, 128, 8, 21, 29, 137, 135],⟨areaIndex (3,4,7),true,(28759/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 132, 142, 107, 176, 174, 173],⟨areaIndex (0,1,8),true,(14063/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 133, 143, 108, 12, 15],⟨areaIndex (0,5,8),true,(142443/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 132, 142, 145, 147, 109],⟨areaIndex (2,4,7),true,(128319/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 133, 143, 146, 149, 69, 7],⟨areaIndex (3,7,9),true,(57673/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[16, 21, 23, 136, 130, 129, 30],⟨areaIndex (0,3,8),false,(705871/1000000)⟩⟩, .regular ⟨.polynomial 19,[169, 25, 5],⟨areaIndex (0,3,4),true,(165573/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(165573/500000)⟩, ⟨areaIndex (0,3,8),false,(705871/1000000)⟩, ⟨areaIndex (3,7,9),true,(57673/500000)⟩,
   ⟨areaIndex (2,4,7),true,(128319/1000000)⟩, ⟨areaIndex (0,5,8),true,(142443/1000000)⟩, ⟨areaIndex (0,1,8),true,(14063/125000)⟩,
   ⟨areaIndex (3,4,7),true,(28759/200000)⟩, ⟨areaIndex (0,7,8),true,(12813/100000)⟩, ⟨areaIndex (0,5,7),true,(162887/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(61821/500000)⟩, ⟨areaIndex (3,8,9),true,(117973/1000000)⟩, ⟨areaIndex (2,5,8),false,(303119/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[170, 8, 24],⟨areaIndex (0,3,5),true,(82991/200000)⟩⟩, .regular ⟨.polynomial 20,[171, 8, 10],⟨areaIndex (0,3,8),true,(86193/250000)⟩⟩,
   .regular ⟨.polynomial 21,[169, 6, 140],⟨areaIndex (0,4,5),true,(328443/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 160, 6],⟨areaIndex (1,2,4),true,(177299/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 16, 150],⟨areaIndex (1,2,8),true,(65627/200000)⟩⟩, .regular ⟨.polynomial 23,[165, 162, 11],⟨areaIndex (1,3,4),true,(65959/200000)⟩⟩,
   .regular ⟨.polynomial 39,[163, 21, 28],⟨areaIndex (1,4,9),true,(101613/250000)⟩⟩, .regular ⟨.polynomial 24,[156, 21, 142],⟨areaIndex (2,5,9),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 160, 170, 38, 114],⟨areaIndex (1,2,3),true,(153779/1000000)⟩⟩, .regular ⟨.polynomial 26,[39, 1, 161, 160, 110],⟨areaIndex (2,4,9),true,(76353/500000)⟩⟩,
   .regular ⟨.polynomial 3,[186, 152, 10, 162, 110],⟨areaIndex (0,3,9),true,(181591/1000000)⟩⟩, .regular ⟨.polynomial 28,[162, 153, 1, 155, 29],⟨areaIndex (2,3,4),true,(76613/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(76613/500000)⟩, ⟨areaIndex (0,3,9),true,(181591/1000000)⟩, ⟨areaIndex (2,4,9),true,(76353/500000)⟩,
   ⟨areaIndex (1,2,3),true,(153779/1000000)⟩, ⟨areaIndex (2,5,9),true,(300949/1000000)⟩, ⟨areaIndex (1,4,9),true,(101613/250000)⟩,
   ⟨areaIndex (1,3,4),true,(65959/200000)⟩, ⟨areaIndex (1,2,8),true,(65627/200000)⟩, ⟨areaIndex (1,2,4),true,(177299/500000)⟩,
   ⟨areaIndex (0,4,5),true,(328443/1000000)⟩, ⟨areaIndex (0,3,8),true,(86193/250000)⟩, ⟨areaIndex (0,3,5),true,(82991/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 29,[29, 150, 9, 160, 28],⟨areaIndex (0,5,8),true,(143593/1000000)⟩⟩, .regular ⟨.polynomial 40,[175, 155, 6, 165, 119],⟨areaIndex (1,3,9),true,(75897/500000)⟩⟩,
   .regular ⟨.polynomial 30,[165, 102, 11, 27, 31, 171, 148],⟨areaIndex (1,5,7),true,(163051/1000000)⟩⟩, .regular ⟨.polynomial 31,[185, 7, 17, 32, 4, 164, 116],⟨areaIndex (0,7,9),true,(57113/500000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 155, 15, 173, 195, 22, 142],⟨areaIndex (0,4,7),true,(95071/1000000)⟩⟩, .regular ⟨.polynomial 38,[89, 130, 9, 160, 169, 155, 118],⟨areaIndex (4,8,9),true,(46521/500000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 153, 160, 167, 170, 157, 124],⟨areaIndex (3,5,7),true,(159627/1000000)⟩⟩, .regular ⟨.polynomial 33,[161, 167, 9, 160, 171, 157, 119],⟨areaIndex (5,8,9),true,(159469/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[8, 155, 164, 34, 171, 22, 121],⟨areaIndex (4,7,9),true,(175271/1000000)⟩⟩, .regular ⟨.polynomial 34,[191, 29, 2],⟨areaIndex (0,3,5),true,(207757/500000)⟩⟩,
   .regular ⟨.polynomial 9,[189, 9, 160],⟨areaIndex (0,4,5),true,(329593/1000000)⟩⟩, .regular ⟨.polynomial 11,[180, 38, 2],⟨areaIndex (1,4,9),true,(10177/25000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(10177/25000)⟩, ⟨areaIndex (0,4,5),true,(329593/1000000)⟩, ⟨areaIndex (0,3,5),true,(207757/500000)⟩,
   ⟨areaIndex (4,7,9),true,(175271/1000000)⟩, ⟨areaIndex (5,8,9),true,(159469/1000000)⟩, ⟨areaIndex (3,5,7),true,(159627/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(46521/500000)⟩, ⟨areaIndex (0,4,7),true,(95071/1000000)⟩, ⟨areaIndex (0,7,9),true,(57113/500000)⟩,
   ⟨areaIndex (1,5,7),true,(163051/1000000)⟩, ⟨areaIndex (1,3,9),true,(75897/500000)⟩, ⟨areaIndex (0,5,8),true,(143593/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 13,[16],⟨areaIndex (4,5,9),false,(699051/1000000)⟩⟩, .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(329593/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(423387/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[159, 33, 10, 197, 204, 13, 3],⟨areaIndex (1,7,9),true,(8777/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[159, 9, 36, 198, 201, 180, 20],⟨areaIndex (2,7,9),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 38, 36, 199, 211, 20, 24],⟨areaIndex (1,2,7),true,(33753/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[160, 168, 17, 197, 118, 187, 15],⟨areaIndex (1,7,8),true,(20459/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[161, 169, 18, 198, 5, 4],⟨areaIndex (2,5,8),false,(302141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[162, 170, 19, 199, 21, 174, 104],⟨areaIndex (3,8,9),true,(29521/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[162, 168, 17, 41, 31, 174, 0],⟨areaIndex (3,7,8),true,(24849/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[161, 40, 191, 194, 213, 12, 11],⟨areaIndex (0,5,7),true,(81993/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[162, 41, 192, 195, 40, 33, 202],⟨areaIndex (0,7,8),true,(25759/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(25759/200000)⟩, ⟨areaIndex (0,5,7),true,(81993/500000)⟩, ⟨areaIndex (3,7,8),true,(24849/200000)⟩,
   ⟨areaIndex (3,8,9),true,(29521/250000)⟩, ⟨areaIndex (2,5,8),false,(302141/500000)⟩, ⟨areaIndex (1,7,8),true,(20459/200000)⟩,
   ⟨areaIndex (1,2,7),true,(33753/250000)⟩, ⟨areaIndex (2,7,9),true,(114973/1000000)⟩, ⟨areaIndex (1,7,9),true,(8777/62500)⟩,
   ⟨areaIndex (2,4,5),false,(423387/500000)⟩, ⟨areaIndex (0,2,5),true,(329593/1000000)⟩, ⟨areaIndex (4,5,9),false,(699051/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[161, 171, 8, 21, 30, 180, 178],⟨areaIndex (3,4,7),true,(28857/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 175, 185, 150, 219, 217, 216],⟨areaIndex (0,1,8),true,(56273/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 176, 186, 151, 12, 15],⟨areaIndex (0,5,8),true,(72397/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 175, 185, 188, 190, 152],⟨areaIndex (2,4,7),true,(25747/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 176, 186, 189, 192, 112, 7],⟨areaIndex (3,7,9),true,(23087/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[16, 21, 23, 179, 173, 172, 30],⟨areaIndex (0,3,8),false,(705471/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 25, 5],⟨areaIndex (0,3,4),true,(83089/250000)⟩⟩, .regular ⟨.polynomial 35,[213, 8, 24],⟨areaIndex (0,3,5),true,(416613/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[214, 8, 10],⟨areaIndex (0,3,8),true,(8651/25000)⟩⟩, .regular ⟨.polynomial 21,[212, 6, 183],⟨areaIndex (0,4,5),true,(165397/500000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 203, 6],⟨areaIndex (1,2,4),true,(356747/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 16, 193],⟨areaIndex (1,2,8),true,(330307/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(330307/1000000)⟩, ⟨areaIndex (1,2,4),true,(356747/1000000)⟩, ⟨areaIndex (0,4,5),true,(165397/500000)⟩,
   ⟨areaIndex (0,3,8),true,(8651/25000)⟩, ⟨areaIndex (0,3,5),true,(416613/1000000)⟩, ⟨areaIndex (0,3,4),true,(83089/250000)⟩,
   ⟨areaIndex (0,3,8),false,(705471/1000000)⟩, ⟨areaIndex (3,7,9),true,(23087/200000)⟩, ⟨areaIndex (2,4,7),true,(25747/200000)⟩,
   ⟨areaIndex (0,5,8),true,(72397/500000)⟩, ⟨areaIndex (0,1,8),true,(56273/500000)⟩, ⟨areaIndex (3,4,7),true,(28857/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[208, 205, 11],⟨areaIndex (1,3,4),true,(66057/200000)⟩⟩, .regular ⟨.polynomial 39,[206, 21, 28],⟨areaIndex (1,4,9),true,(408703/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[199, 21, 185],⟨areaIndex (2,5,9),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 203, 213, 39, 157],⟨areaIndex (1,2,3),true,(154991/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[40, 1, 204, 203, 153],⟨areaIndex (2,4,9),true,(153479/1000000)⟩⟩, .regular ⟨.polynomial 3,[229, 195, 10, 205, 153],⟨areaIndex (0,3,9),true,(181959/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[205, 196, 1, 198, 29],⟨areaIndex (2,3,4),true,(153583/1000000)⟩⟩, .regular ⟨.polynomial 29,[29, 193, 9, 203, 28],⟨areaIndex (0,5,8),true,(14519/100000)⟩⟩,
   .regular ⟨.polynomial 40,[218, 198, 6, 208, 162],⟨areaIndex (1,3,9),true,(76239/500000)⟩⟩, .regular ⟨.polynomial 30,[208, 145, 11, 27, 31, 214, 191],⟨areaIndex (1,5,7),true,(164547/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[228, 7, 17, 32, 4, 207, 159],⟨areaIndex (0,7,9),true,(115061/1000000)⟩⟩, .regular ⟨.polynomial 37,[240, 198, 15, 216, 238, 22, 185],⟨areaIndex (0,4,7),true,(95273/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(95273/1000000)⟩, ⟨areaIndex (0,7,9),true,(115061/1000000)⟩, ⟨areaIndex (1,5,7),true,(164547/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(76239/500000)⟩, ⟨areaIndex (0,5,8),true,(14519/100000)⟩, ⟨areaIndex (2,3,4),true,(153583/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(181959/1000000)⟩, ⟨areaIndex (2,4,9),true,(153479/1000000)⟩, ⟨areaIndex (1,2,3),true,(154991/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(300973/1000000)⟩, ⟨areaIndex (1,4,9),true,(408703/1000000)⟩, ⟨areaIndex (1,3,4),true,(66057/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[132, 173, 9, 203, 212, 198, 161],⟨areaIndex (4,8,9),true,(46523/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 196, 203, 210, 213, 200, 167],⟨areaIndex (3,5,7),true,(19967/125000)⟩⟩,
   .regular ⟨.polynomial 33,[204, 210, 9, 203, 214, 200, 162],⟨areaIndex (5,8,9),true,(19963/125000)⟩⟩, .regular ⟨.polynomial 8,[8, 198, 207, 34, 214, 22, 164],⟨areaIndex (4,7,9),true,(43853/250000)⟩⟩,
   .regular ⟨.polynomial 34,[234, 29, 2],⟨areaIndex (0,3,5),true,(208361/500000)⟩⟩, .regular ⟨.polynomial 9,[232, 9, 203],⟨areaIndex (0,4,5),true,(33119/100000)⟩⟩,
   .regular ⟨.polynomial 11,[223, 38, 2],⟨areaIndex (1,4,9),true,(102211/250000)⟩⟩, .regular ⟨.polynomial 13,[16],⟨areaIndex (4,5,9),false,(699027/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(33119/100000)⟩⟩, .regular ⟨.polynomial 18,[14],⟨areaIndex (2,4,5),false,(846417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[202, 33, 10, 240, 247, 13, 3],⟨areaIndex (1,7,9),true,(140761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[202, 9, 36, 241, 244, 223, 20],⟨areaIndex (2,7,9),true,(4599/40000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(4599/40000)⟩, ⟨areaIndex (1,7,9),true,(140761/1000000)⟩, ⟨areaIndex (2,4,5),false,(846417/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(33119/100000)⟩, ⟨areaIndex (4,5,9),false,(699027/1000000)⟩, ⟨areaIndex (1,4,9),true,(102211/250000)⟩,
   ⟨areaIndex (0,4,5),true,(33119/100000)⟩, ⟨areaIndex (0,3,5),true,(208361/500000)⟩, ⟨areaIndex (4,7,9),true,(43853/250000)⟩,
   ⟨areaIndex (5,8,9),true,(19963/125000)⟩, ⟨areaIndex (3,5,7),true,(19967/125000)⟩, ⟨areaIndex (4,8,9),true,(46523/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[30, 38, 36, 242, 254, 20, 24],⟨areaIndex (1,2,7),true,(339/2500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[203, 211, 17, 240, 161, 230, 15],⟨areaIndex (1,7,8),true,(51237/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[204, 212, 18, 241, 5, 4],⟨areaIndex (2,5,8),false,(603819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[205, 213, 19, 242, 21, 217, 147],⟨areaIndex (3,8,9),true,(7383/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[205, 211, 17, 41, 31, 217, 0],⟨areaIndex (3,7,8),true,(124419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[204, 40, 234, 237, 256, 12, 11],⟨areaIndex (0,5,7),true,(164343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[205, 41, 235, 238, 40, 33, 245],⟨areaIndex (0,7,8),true,(128977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[204, 214, 8, 21, 30, 223, 221],⟨areaIndex (3,4,7),true,(144399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[10, 218, 228, 193, 262, 260, 259],⟨areaIndex (0,1,8),true,(56277/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[11, 219, 229, 194, 12, 15],⟨areaIndex (0,5,8),true,(145557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 218, 228, 231, 233, 195],⟨areaIndex (2,4,7),true,(64417/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 219, 229, 232, 235, 155, 7],⟨areaIndex (3,7,9),true,(115459/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(115459/1000000)⟩, ⟨areaIndex (2,4,7),true,(64417/500000)⟩, ⟨areaIndex (0,5,8),true,(145557/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(56277/500000)⟩, ⟨areaIndex (3,4,7),true,(144399/1000000)⟩, ⟨areaIndex (0,7,8),true,(128977/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(164343/1000000)⟩, ⟨areaIndex (3,7,8),true,(124419/1000000)⟩, ⟨areaIndex (3,8,9),true,(7383/62500)⟩,
   ⟨areaIndex (2,5,8),false,(603819/1000000)⟩, ⟨areaIndex (1,7,8),true,(51237/500000)⟩, ⟨areaIndex (1,2,7),true,(339/2500)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[16, 21, 23, 222, 216, 215, 30],⟨areaIndex (0,3,8),false,(705367/1000000)⟩⟩, .regular ⟨.polynomial 19,[255, 25, 5],⟨areaIndex (0,3,4),true,(5198/15625)⟩⟩,
   .regular ⟨.polynomial 35,[256, 8, 24],⟨areaIndex (0,3,5),true,(417079/1000000)⟩⟩, .regular ⟨.polynomial 20,[257, 8, 10],⟨areaIndex (0,3,8),true,(86599/250000)⟩⟩,
   .regular ⟨.polynomial 21,[255, 6, 226],⟨areaIndex (0,4,5),true,(331557/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 246, 6],⟨areaIndex (1,2,4),true,(178717/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 16, 236],⟨areaIndex (1,2,8),true,(165537/500000)⟩⟩, .regular ⟨.polynomial 23,[251, 248, 11],⟨areaIndex (1,3,4),true,(330399/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[249, 21, 28],⟨areaIndex (1,4,9),true,(409173/1000000)⟩⟩, .regular ⟨.polynomial 24,[242, 21, 228],⟨areaIndex (2,5,9),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 246, 256, 39, 200],⟨areaIndex (1,2,3),true,(155309/1000000)⟩⟩, .regular ⟨.polynomial 26,[40, 1, 247, 246, 196],⟨areaIndex (2,4,9),true,(153629/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(153629/1000000)⟩, ⟨areaIndex (1,2,3),true,(155309/1000000)⟩, ⟨areaIndex (2,5,9),true,(12039/40000)⟩,
   ⟨areaIndex (1,4,9),true,(409173/1000000)⟩, ⟨areaIndex (1,3,4),true,(330399/1000000)⟩, ⟨areaIndex (1,2,8),true,(165537/500000)⟩,
   ⟨areaIndex (1,2,4),true,(178717/500000)⟩, ⟨areaIndex (0,4,5),true,(331557/1000000)⟩, ⟨areaIndex (0,3,8),true,(86599/250000)⟩,
   ⟨areaIndex (0,3,5),true,(417079/1000000)⟩, ⟨areaIndex (0,3,4),true,(5198/15625)⟩, ⟨areaIndex (0,3,8),false,(705367/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 3,[272, 238, 10, 248, 196],⟨areaIndex (0,3,9),true,(36411/200000)⟩⟩, .regular ⟨.polynomial 28,[248, 239, 1, 241, 29],⟨areaIndex (2,3,4),true,(9603/62500)⟩⟩,
   .regular ⟨.polynomial 29,[29, 236, 9, 246, 28],⟨areaIndex (0,5,8),true,(72839/500000)⟩⟩, .regular ⟨.polynomial 40,[261, 241, 6, 251, 205],⟨areaIndex (1,3,9),true,(152621/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[251, 188, 11, 27, 31, 257, 234],⟨areaIndex (1,5,7),true,(165053/1000000)⟩⟩, .regular ⟨.polynomial 31,[271, 7, 17, 32, 4, 250, 202],⟨areaIndex (0,7,9),true,(5767/50000)⟩⟩,
   .regular ⟨.polynomial 37,[283, 241, 15, 259, 281, 22, 228],⟨areaIndex (0,4,7),true,(95327/1000000)⟩⟩, .regular ⟨.polynomial 32,[5, 238, 245, 252, 255, 242, 209],⟨areaIndex (3,5,7),true,(31951/200000)⟩⟩,
   .regular ⟨.polynomial 33,[246, 252, 8, 245, 256, 242, 204],⟨areaIndex (5,8,9),true,(159749/1000000)⟩⟩, .regular ⟨.polynomial 8,[7, 240, 249, 33, 256, 21, 206],⟨areaIndex (4,7,9),true,(43861/250000)⟩⟩,
   .regular ⟨.polynomial 34,[276, 28, 2],⟨areaIndex (0,3,5),true,(208549/500000)⟩⟩, .regular ⟨.polynomial 9,[274, 8, 245],⟨areaIndex (0,4,5),true,(165839/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(165839/500000)⟩, ⟨areaIndex (0,3,5),true,(208549/500000)⟩, ⟨areaIndex (4,7,9),true,(43861/250000)⟩,
   ⟨areaIndex (5,8,9),true,(159749/1000000)⟩, ⟨areaIndex (3,5,7),true,(31951/200000)⟩, ⟨areaIndex (0,4,7),true,(95327/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(5767/50000)⟩, ⟨areaIndex (1,5,7),true,(165053/1000000)⟩, ⟨areaIndex (1,3,9),true,(152621/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(72839/500000)⟩, ⟨areaIndex (2,3,4),true,(9603/62500)⟩, ⟨areaIndex (0,3,9),true,(36411/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[265, 37, 2],⟨areaIndex (1,4,9),true,(81841/200000)⟩⟩, .regular ⟨.polynomial 13,[15],⟨areaIndex (4,5,9),false,(27961/40000)⟩⟩,
   .regular ⟨.polynomial 16,[2],⟨areaIndex (0,2,5),true,(165839/500000)⟩⟩, .regular ⟨.polynomial 18,[13],⟨areaIndex (2,4,5),false,(52897/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[244, 32, 9, 282, 289, 12, 3],⟨areaIndex (1,7,9),true,(14083/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[28, 36, 34, 283, 295, 18, 22],⟨areaIndex (1,2,7),true,(67891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[244, 252, 15, 281, 202, 271, 13],⟨areaIndex (1,7,8),true,(20507/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[245, 253, 16, 282, 4, 3],⟨areaIndex (2,5,8),false,(603711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[246, 254, 17, 283, 19, 258, 188],⟨areaIndex (3,8,9),true,(5907/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[246, 252, 15, 39, 29, 258, 0],⟨areaIndex (3,7,8),true,(124469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[245, 38, 275, 278, 297, 11, 10],⟨areaIndex (0,5,7),true,(41113/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[246, 39, 276, 279, 38, 31, 286],⟨areaIndex (0,7,8),true,(129027/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(129027/1000000)⟩, ⟨areaIndex (0,5,7),true,(41113/250000)⟩, ⟨areaIndex (3,7,8),true,(124469/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(5907/50000)⟩, ⟨areaIndex (2,5,8),false,(603711/1000000)⟩, ⟨areaIndex (1,7,8),true,(20507/200000)⟩,
   ⟨areaIndex (1,2,7),true,(67891/500000)⟩, ⟨areaIndex (1,7,9),true,(14083/100000)⟩, ⟨areaIndex (2,4,5),false,(52897/62500)⟩,
   ⟨areaIndex (0,2,5),true,(165839/500000)⟩, ⟨areaIndex (4,5,9),false,(27961/40000)⟩, ⟨areaIndex (1,4,9),true,(81841/200000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[245, 255, 7, 19, 28, 264, 262],⟨areaIndex (3,4,7),true,(18053/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[9, 259, 269, 234, 303, 301, 300],⟨areaIndex (0,1,8),true,(28139/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[10, 260, 270, 235, 11, 14],⟨areaIndex (0,5,8),true,(145783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 259, 269, 272, 274, 236],⟨areaIndex (2,4,7),true,(128857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 260, 270, 273, 276, 196, 7],⟨areaIndex (3,7,9),true,(23093/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[15, 20, 64, 263, 257, 256, 28],⟨areaIndex (0,3,8),false,(11021/15625)⟩⟩,
   .regular ⟨.polynomial 19,[296, 23, 5],⟨areaIndex (0,3,4),true,(332751/1000000)⟩⟩, .regular ⟨.polynomial 35,[297, 8, 23],⟨areaIndex (0,3,5),true,(417207/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[298, 8, 10],⟨areaIndex (0,3,8),true,(5414/15625)⟩⟩, .regular ⟨.polynomial 21,[296, 6, 267],⟨areaIndex (0,4,5),true,(331783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 287, 6],⟨areaIndex (1,2,4),true,(357639/1000000)⟩⟩, .regular ⟨.polynomial 36,[17, 16, 277],⟨areaIndex (1,2,8),true,(331317/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(331317/1000000)⟩, ⟨areaIndex (1,2,4),true,(357639/1000000)⟩, ⟨areaIndex (0,4,5),true,(331783/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(5414/15625)⟩, ⟨areaIndex (0,3,5),true,(417207/1000000)⟩, ⟨areaIndex (0,3,4),true,(332751/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(11021/15625)⟩, ⟨areaIndex (3,7,9),true,(23093/200000)⟩, ⟨areaIndex (2,4,7),true,(128857/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(145783/1000000)⟩, ⟨areaIndex (0,1,8),true,(28139/250000)⟩, ⟨areaIndex (3,4,7),true,(18053/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 23,[292, 289, 11],⟨areaIndex (1,3,4),true,(41303/125000)⟩⟩, .regular ⟨.polynomial 39,[290, 20, 27],⟨areaIndex (1,4,9),true,(204637/500000)⟩⟩,
   .regular ⟨.polynomial 25,[3, 286, 296, 36, 240],⟨areaIndex (1,2,3),true,(155391/1000000)⟩⟩, .regular ⟨.polynomial 26,[37, 41, 287, 286, 236],⟨areaIndex (2,4,9),true,(19207/125000)⟩⟩,
   .regular ⟨.polynomial 3,[312, 278, 9, 288, 236],⟨areaIndex (0,3,9),true,(182079/1000000)⟩⟩, .regular ⟨.polynomial 28,[288, 279, 1, 281, 27],⟨areaIndex (2,3,4),true,(153659/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[27, 276, 8, 286, 26],⟨areaIndex (0,5,8),true,(72909/500000)⟩⟩, .regular ⟨.polynomial 40,[301, 281, 5, 291, 245],⟨areaIndex (1,3,9),true,(152651/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[291, 228, 10, 26, 29, 297, 274],⟨areaIndex (1,5,7),true,(20651/125000)⟩⟩, .regular ⟨.polynomial 31,[311, 47, 16, 30, 4, 290, 242],⟨areaIndex (0,7,9),true,(3607/31250)⟩⟩,
   .regular ⟨.polynomial 37,[323, 281, 14, 299, 321, 21, 268],⟨areaIndex (0,4,7),true,(47671/500000)⟩⟩, .regular ⟨.polynomial 32,[5, 278, 285, 292, 295, 282, 249],⟨areaIndex (3,5,7),true,(159759/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(159759/1000000)⟩, ⟨areaIndex (0,4,7),true,(47671/500000)⟩, ⟨areaIndex (0,7,9),true,(3607/31250)⟩,
   ⟨areaIndex (1,5,7),true,(20651/125000)⟩, ⟨areaIndex (1,3,9),true,(152651/1000000)⟩, ⟨areaIndex (0,5,8),true,(72909/500000)⟩,
   ⟨areaIndex (2,3,4),true,(153659/1000000)⟩, ⟨areaIndex (0,3,9),true,(182079/1000000)⟩, ⟨areaIndex (2,4,9),true,(19207/125000)⟩,
   ⟨areaIndex (1,2,3),true,(155391/1000000)⟩, ⟨areaIndex (1,4,9),true,(204637/500000)⟩, ⟨areaIndex (1,3,4),true,(41303/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 33,[286, 292, 8, 285, 296, 282, 244],⟨areaIndex (5,8,9),true,(79879/500000)⟩⟩, .regular ⟨.polynomial 8,[7, 280, 289, 73, 296, 20, 246],⟨areaIndex (4,7,9),true,(43863/250000)⟩⟩,
   .regular ⟨.polynomial 34,[316, 27, 2],⟨areaIndex (0,3,5),true,(417211/1000000)⟩⟩, .regular ⟨.polynomial 9,[314, 8, 285],⟨areaIndex (0,4,5),true,(165909/500000)⟩⟩,
   .regular ⟨.polynomial 11,[305, 35, 2],⟨areaIndex (1,4,9),true,(204641/500000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(165909/500000)⟩⟩,
   .regular ⟨.polynomial 18,[12],⟨areaIndex (2,4,5),false,(846341/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[283, 30, 8, 321, 328, 11, 2],⟨areaIndex (1,7,9),true,(35211/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[26, 34, 32, 322, 334, 17, 20],⟨areaIndex (1,2,7),true,(27167/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[283, 291, 14, 320, 241, 310, 12],⟨areaIndex (1,7,8),true,(102553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[284, 292, 15, 321, 4, 3],⟨areaIndex (2,5,8),false,(301843/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[285, 293, 16, 322, 18, 297, 227],⟨areaIndex (3,8,9),true,(118143/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(118143/1000000)⟩, ⟨areaIndex (2,5,8),false,(301843/500000)⟩, ⟨areaIndex (1,7,8),true,(102553/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(27167/200000)⟩, ⟨areaIndex (1,7,9),true,(35211/250000)⟩, ⟨areaIndex (2,4,5),false,(846341/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(165909/500000)⟩, ⟨areaIndex (1,4,9),true,(204641/500000)⟩, ⟨areaIndex (0,4,5),true,(165909/500000)⟩,
   ⟨areaIndex (0,3,5),true,(417211/1000000)⟩, ⟨areaIndex (4,7,9),true,(43863/250000)⟩, ⟨areaIndex (5,8,9),true,(79879/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[285, 291, 14, 37, 27, 297, 0],⟨areaIndex (3,7,8),true,(124483/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[284, 36, 314, 317, 336, 10, 9],⟨areaIndex (0,5,7),true,(41121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[285, 37, 315, 318, 36, 29, 325],⟨areaIndex (0,7,8),true,(1613/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[284, 294, 7, 18, 26, 303, 301],⟨areaIndex (3,4,7),true,(144429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 298, 308, 273, 10, 12],⟨areaIndex (0,5,8),true,(145847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 297, 307, 310, 312, 274],⟨areaIndex (2,4,7),true,(64431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 298, 308, 311, 314, 234, 6],⟨areaIndex (3,7,9),true,(57733/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[53, 18, 102, 301, 295, 294, 26],⟨areaIndex (0,3,8),false,(705339/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[334, 21, 4],⟨areaIndex (0,3,4),true,(332771/1000000)⟩⟩, .regular ⟨.polynomial 35,[335, 7, 21],⟨areaIndex (0,3,5),true,(417243/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[336, 7, 9],⟨areaIndex (0,3,8),true,(346523/1000000)⟩⟩, .regular ⟨.polynomial 21,[334, 6, 305],⟨areaIndex (0,4,5),true,(331847/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(331847/1000000)⟩, ⟨areaIndex (0,3,8),true,(346523/1000000)⟩, ⟨areaIndex (0,3,5),true,(417243/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(332771/1000000)⟩, ⟨areaIndex (0,3,8),false,(705339/1000000)⟩, ⟨areaIndex (3,7,9),true,(57733/500000)⟩,
   ⟨areaIndex (2,4,7),true,(64431/500000)⟩, ⟨areaIndex (0,5,8),true,(145847/1000000)⟩, ⟨areaIndex (3,4,7),true,(144429/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(1613/12500)⟩, ⟨areaIndex (0,5,7),true,(41121/250000)⟩, ⟨areaIndex (3,7,8),true,(124483/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[15, 325, 6],⟨areaIndex (1,2,4),true,(357697/1000000)⟩⟩, .regular ⟨.polynomial 36,[16, 15, 315],⟨areaIndex (1,2,8),true,(82847/250000)⟩⟩,
   .regular ⟨.polynomial 23,[330, 327, 10],⟨areaIndex (1,3,4),true,(330429/1000000)⟩⟩, .regular ⟨.polynomial 39,[328, 19, 25],⟨areaIndex (1,4,9),true,(25581/62500)⟩⟩,
   .regular ⟨.polynomial 25,[3, 324, 334, 34, 278],⟨areaIndex (1,2,3),true,(38853/250000)⟩⟩, .regular ⟨.polynomial 26,[35, 79, 325, 324, 274],⟨areaIndex (2,4,9),true,(7683/50000)⟩⟩,
   .regular ⟨.polynomial 3,[350, 316, 9, 326, 274],⟨areaIndex (0,3,9),true,(36417/200000)⟩⟩, .regular ⟨.polynomial 28,[326, 317, 1, 319, 65],⟨areaIndex (2,3,4),true,(153661/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[26, 314, 8, 324, 25],⟨areaIndex (0,5,8),true,(2279/15625)⟩⟩, .regular ⟨.polynomial 40,[339, 319, 5, 329, 283],⟨areaIndex (1,3,9),true,(76329/500000)⟩⟩,
   .regular ⟨.polynomial 30,[329, 266, 10, 25, 28, 335, 312],⟨areaIndex (1,5,7),true,(41313/250000)⟩⟩, .regular ⟨.polynomial 31,[349, 85, 16, 29, 4, 328, 280],⟨areaIndex (0,7,9),true,(14431/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(14431/125000)⟩, ⟨areaIndex (1,5,7),true,(41313/250000)⟩, ⟨areaIndex (1,3,9),true,(76329/500000)⟩,
   ⟨areaIndex (0,5,8),true,(2279/15625)⟩, ⟨areaIndex (2,3,4),true,(153661/1000000)⟩, ⟨areaIndex (0,3,9),true,(36417/200000)⟩,
   ⟨areaIndex (2,4,9),true,(7683/50000)⟩, ⟨areaIndex (1,2,3),true,(38853/250000)⟩, ⟨areaIndex (1,4,9),true,(25581/62500)⟩,
   ⟨areaIndex (1,3,4),true,(330429/1000000)⟩, ⟨areaIndex (1,2,8),true,(82847/250000)⟩, ⟨areaIndex (1,2,4),true,(357697/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[361, 319, 14, 337, 359, 20, 306],⟨areaIndex (0,4,7),true,(47673/500000)⟩⟩, .regular ⟨.polynomial 33,[323, 329, 7, 322, 333, 319, 281],⟨areaIndex (5,8,9),true,(159759/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 317, 326, 110, 333, 19, 283],⟨areaIndex (4,7,9),true,(175453/1000000)⟩⟩, .regular ⟨.polynomial 9,[350, 6, 321],⟨areaIndex (0,4,5),true,(20741/62500)⟩⟩,
   .regular ⟨.polynomial 11,[341, 32, 1],⟨areaIndex (1,4,9),true,(409297/1000000)⟩⟩, .regular ⟨.polynomial 16,[1],⟨areaIndex (0,2,5),true,(20741/62500)⟩⟩,
   .regular ⟨.polynomial 18,[10],⟨areaIndex (2,4,5),false,(846339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[319, 27, 6, 357, 364, 9, 2],⟨areaIndex (1,7,9),true,(8803/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[24, 31, 29, 358, 370, 15, 18],⟨areaIndex (1,2,7),true,(135849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[319, 327, 12, 356, 277, 346, 10],⟨areaIndex (1,7,8),true,(102559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[320, 328, 13, 357, 4, 3],⟨areaIndex (2,5,8),false,(3773/6250)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[321, 329, 14, 358, 16, 333, 263],⟨areaIndex (3,8,9),true,(1846/15625)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1846/15625)⟩, ⟨areaIndex (2,5,8),false,(3773/6250)⟩, ⟨areaIndex (1,7,8),true,(102559/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135849/1000000)⟩, ⟨areaIndex (1,7,9),true,(8803/62500)⟩, ⟨areaIndex (2,4,5),false,(846339/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(20741/62500)⟩, ⟨areaIndex (1,4,9),true,(409297/1000000)⟩, ⟨areaIndex (0,4,5),true,(20741/62500)⟩,
   ⟨areaIndex (4,7,9),true,(175453/1000000)⟩, ⟨areaIndex (5,8,9),true,(159759/1000000)⟩, ⟨areaIndex (0,4,7),true,(47673/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[321, 327, 12, 34, 25, 333, 0],⟨areaIndex (3,7,8),true,(124487/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[320, 33, 350, 353, 372, 27, 9],⟨areaIndex (0,5,7),true,(164493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[321, 34, 351, 354, 72, 27, 361],⟨areaIndex (0,7,8),true,(32261/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[320, 330, 7, 16, 24, 339, 337],⟨areaIndex (3,4,7),true,(144431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[9, 334, 344, 309, 10, 12],⟨areaIndex (0,5,8),true,(18233/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[6, 333, 343, 346, 348, 310],⟨areaIndex (2,4,7),true,(128863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,3, true⟩,[88, 16, 137, 336, 330, 329, 23],⟨areaIndex (0,3,8),false,(352669/500000)⟩⟩, .regular ⟨.polynomial 35,[369, 5, 55],⟨areaIndex (0,3,5),true,(104313/250000)⟩⟩,
   .regular ⟨.polynomial 21,[367, 3, 338],⟨areaIndex (0,4,5),true,(41483/125000)⟩⟩, .regular ⟨.polynomial 22,[12, 358, 3],⟨areaIndex (1,2,4),true,(22357/62500)⟩⟩,
   .regular ⟨.polynomial 36,[13, 12, 348],⟨areaIndex (1,2,8),true,(20713/62500)⟩⟩, .regular ⟨.polynomial 25,[1, 355, 365, 27, 309],⟨areaIndex (1,2,3),true,(155417/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(155417/1000000)⟩, ⟨areaIndex (1,2,8),true,(20713/62500)⟩, ⟨areaIndex (1,2,4),true,(22357/62500)⟩,
   ⟨areaIndex (0,4,5),true,(41483/125000)⟩, ⟨areaIndex (0,3,5),true,(104313/250000)⟩, ⟨areaIndex (0,3,8),false,(352669/500000)⟩,
   ⟨areaIndex (2,4,7),true,(128863/1000000)⟩, ⟨areaIndex (0,5,8),true,(18233/125000)⟩, ⟨areaIndex (3,4,7),true,(144431/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(32261/250000)⟩, ⟨areaIndex (0,5,7),true,(164493/1000000)⟩, ⟨areaIndex (3,7,8),true,(124487/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 29,[18, 342, 3, 352, 17],⟨areaIndex (0,5,8),true,(72933/500000)⟩⟩, .regular ⟨.polynomial 30,[356, 293, 4, 16, 19, 362, 339],⟨areaIndex (1,5,7),true,(10329/62500)⟩⟩,
   .regular ⟨.polynomial 9,[373, 1, 344],⟨areaIndex (0,4,5),true,(165933/500000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (0,2,5),true,(165933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,1,2, false⟩,[9, 15, 13, 378, 390, 4, 5],⟨areaIndex (1,2,7),true,(135853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[339, 347, 4, 376, 297, 366, 3],⟨areaIndex (1,7,8),true,(641/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[337, 14, 367, 370, 389, 10, 3],⟨areaIndex (0,5,7),true,(10281/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[24, 349, 359, 324, 3, 4],⟨areaIndex (0,5,8),true,(36467/250000)⟩⟩,
   .regular ⟨.polynomial 35,[382, 1, 68],⟨areaIndex (0,3,5),true,(83451/200000)⟩⟩, .regular ⟨.polynomial 21,[380, 1, 351],⟨areaIndex (0,4,5),true,(82967/250000)⟩⟩,
   .regular ⟨.polynomial 22,[5, 371, 16],⟨areaIndex (1,2,4),true,(89429/250000)⟩⟩, .regular ⟨.polynomial 36,[6, 5, 361],⟨areaIndex (1,2,8),true,(331413/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(331413/1000000)⟩, ⟨areaIndex (1,2,4),true,(89429/250000)⟩, ⟨areaIndex (0,4,5),true,(82967/250000)⟩,
   ⟨areaIndex (0,3,5),true,(83451/200000)⟩, ⟨areaIndex (0,5,8),true,(36467/250000)⟩, ⟨areaIndex (0,5,7),true,(10281/62500)⟩,
   ⟨areaIndex (1,7,8),true,(641/6250)⟩, ⟨areaIndex (1,2,7),true,(135853/1000000)⟩, ⟨areaIndex (0,2,5),true,(165933/500000)⟩,
   ⟨areaIndex (0,4,5),true,(165933/500000)⟩, ⟨areaIndex (1,5,7),true,(10329/62500)⟩, ⟨areaIndex (0,5,8),true,(72933/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[8, 354, 2, 364, 29],⟨areaIndex (0,5,8),true,(145869/1000000)⟩⟩, .regular ⟨.polynomial 30,[368, 305, 3, 8, 9, 374, 351],⟨areaIndex (1,5,7),true,(41317/250000)⟩⟩,
   .regular ⟨.polynomial 9,[385, 1, 356],⟨areaIndex (0,4,5),true,(331869/1000000)⟩⟩, .regular ⟨.polynomial 16,[0],⟨areaIndex (0,2,5),true,(331869/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[350, 358, 3, 387, 308, 377, 2],⟨areaIndex (1,7,8),true,(102561/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(102561/1000000)⟩, ⟨areaIndex (0,2,5),true,(331869/1000000)⟩, ⟨areaIndex (0,4,5),true,(331869/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(41317/250000)⟩, ⟨areaIndex (0,5,8),true,(145869/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(331869/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(83451/200000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(145869/1000000)⟩, ⟨areaIndex (1,2,4),true,(89429/250000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(331413/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(102561/1000000)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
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
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmplStage0
