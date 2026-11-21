module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpmmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(634993/1000000)), ((21139/200000),(529089/1000000)), ((123679/250000),(881577/1000000)), ((83193/200000),(907/1000)), ((123679/250000),(881577/1000000)), ((48487/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((318147/1000000),(711733/1000000)), ((15353/50000),(655971/1000000)), ((154273/1000000),(17069/25000)), ((558089/1000000),(907/1000)), ((71/100),(1)), ((119863/1000000),(180069/250000))]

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
   Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(836911776039/1000000000000)⟩, ⟨areaIndex (3,4,5),false,(115175012637/200000000000)⟩, ⟨areaIndex (2,4,9),false,(126321/250000)⟩,
   ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,5,9),false,(48521728591/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(146497175947/200000000000)⟩, ⟨areaIndex (1,2,8),false,(351862487/500000000)⟩, ⟨areaIndex (1,2,5),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (0,5,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,3,4),false,(91706325371/125000000000)⟩,
   ⟨areaIndex (0,2,8),false,(775759536929/1000000000000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(94114551573/125000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(29431961227/100000000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(89682624491/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(123679/250000)⟩, ⟨areaIndex (0,2,3),true,(33293674629/125000000000)⟩, ⟨areaIndex (0,1,9),true,(93/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(152324224123/1000000000000)⟩, ⟨areaIndex (0,1,3),true,(15115950089/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (836911776039/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (126321/250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48521728591/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (351862487/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (94114551573/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (29431961227/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (89682624491/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(4,5,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (4,5,9) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (4,5,9) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,5,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 2 4 5 7 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 3 1 4 5 7

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 8 4 5 7 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 1 2 3 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 4 5 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,2,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (4,5,7,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (5,7,8,9)

def clause28 : Clause := [(relation28.index facts false).getD []]

def terms29 : SignedPoly := [((1),[(0,4,5),(4,5,7)]), ((-1023/1000),[(0,4,5)]), ((-1023/1000),[(0,5,7)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,3,4) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,4) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,4,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (3,5,9) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,4,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨5,0,2,4,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨9,0,2,4,5⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 1 7 0 2 4 5

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 1 9 0 2 4 5

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 8 0 1 4 7

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 7 0 2 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 7 9 0 2 4 5

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,5,8) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨4,2,5,7,8⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 3 4 5 9

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (4,5,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,3,5) 7

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 9 0 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,3,4,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[0, 24],⟨areaIndex (7,8,9),false,(118531/500000)⟩⟩, .regular ⟨.polynomial 1,[13, 59, 27],⟨areaIndex (0,5,8),false,(589909/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 40, 28],⟨areaIndex (2,5,8),false,(695577/1000000)⟩⟩, .regular ⟨.polynomial 3,[3, 30, 24],⟨areaIndex (4,7,9),false,(29057/62500)⟩⟩,
   .regular ⟨.polynomial 4,[4, 30, 24],⟨areaIndex (4,8,9),false,(29057/62500)⟩⟩, .regular ⟨.polynomial 4,[5, 31, 28],⟨areaIndex (5,8,9),false,(20341/31250)⟩⟩,
   .regular ⟨.polynomial 5,[80, 66, 77, 72, 24],⟨areaIndex (0,2,5),true,(95569/1000000)⟩⟩, .regular ⟨.polynomial 6,[81, 46, 0, 62, 24],⟨areaIndex (1,2,5),true,(103457/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 45, 60, 47, 17],⟨areaIndex (2,5,9),true,(47793/500000)⟩⟩, .regular ⟨.polynomial 8,[75, 35, 67, 48, 21],⟨areaIndex (2,4,8),true,(71239/500000)⟩⟩,
   .regular ⟨.polynomial 9,[76, 35, 70, 47, 13],⟨areaIndex (0,4,9),true,(83777/200000)⟩⟩, .regular ⟨.polynomial 10,[69, 36, 0, 37, 23],⟨areaIndex (4,8,9),true,(133389/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(133389/1000000)⟩, ⟨areaIndex (0,4,9),true,(83777/200000)⟩, ⟨areaIndex (2,4,8),true,(71239/500000)⟩,
   ⟨areaIndex (2,5,9),true,(47793/500000)⟩, ⟨areaIndex (1,2,5),true,(103457/1000000)⟩, ⟨areaIndex (0,2,5),true,(95569/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(20341/31250)⟩, ⟨areaIndex (4,8,9),false,(29057/62500)⟩, ⟨areaIndex (4,7,9),false,(29057/62500)⟩,
   ⟨areaIndex (2,5,8),false,(695577/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩, ⟨areaIndex (7,8,9),false,(118531/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[83, 51, 72, 4, 17],⟨areaIndex (0,2,5),true,(105953/1000000)⟩⟩, .regular ⟨.polynomial 12,[63, 39, 60, 43, 14],⟨areaIndex (1,5,8),true,(59973/500000)⟩⟩,
   .regular ⟨.polynomial 13,[53, 35, 5, 41, 14],⟨areaIndex (2,5,7),true,(13623/125000)⟩⟩, .regular ⟨.polynomial 14,[73, 35, 71, 41, 10],⟨areaIndex (0,5,8),true,(111621/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 35, 4, 37, 10],⟨areaIndex (4,7,9),true,(59107/500000)⟩⟩, .regular ⟨.polynomial 16,[44, 82, 38, 83, 0, 4, 17],⟨areaIndex (0,2,7),true,(100943/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[65, 80, 45, 91, 64, 81, 32],⟨areaIndex (1,5,7),true,(1627/12500)⟩⟩, .regular ⟨.polynomial 18,[46, 54, 40, 9, 44, 55, 16],⟨areaIndex (4,7,9),true,(149141/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 11, 56, 45, 10, 41, 14],⟨areaIndex (2,4,7),true,(13317/100000)⟩⟩, .regular ⟨.polynomial 20,[61, 65, 69, 57, 73, 49, 20],⟨areaIndex (1,2,3),true,(27363/250000)⟩⟩,
   .regular ⟨.polynomial 21,[47, 58, 13, 46, 59, 44, 25],⟨areaIndex (7,8,9),true,(46553/500000)⟩⟩, .regular ⟨.polynomial 22,[81, 7, 49],⟨areaIndex (0,4,5),true,(297621/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(297621/1000000)⟩, ⟨areaIndex (7,8,9),true,(46553/500000)⟩, ⟨areaIndex (1,2,3),true,(27363/250000)⟩,
   ⟨areaIndex (2,4,7),true,(13317/100000)⟩, ⟨areaIndex (4,7,9),true,(149141/1000000)⟩, ⟨areaIndex (1,5,7),true,(1627/12500)⟩,
   ⟨areaIndex (0,2,7),true,(100943/1000000)⟩, ⟨areaIndex (4,7,9),true,(59107/500000)⟩, ⟨areaIndex (0,5,8),true,(111621/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(13623/125000)⟩, ⟨areaIndex (1,5,8),true,(59973/500000)⟩, ⟨areaIndex (0,2,5),true,(105953/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[78, 70, 3],⟨areaIndex (1,2,4),true,(31917/100000)⟩⟩, .regular ⟨.polynomial 24,[70, 11, 51],⟨areaIndex (1,4,5),true,(152973/500000)⟩⟩,
   .regular ⟨.polynomial 25,[72, 69, 6],⟨areaIndex (1,4,9),true,(335141/1000000)⟩⟩, .regular ⟨.polynomial 26,[12, 63, 49],⟨areaIndex (2,5,8),true,(36873/125000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 8, 49],⟨areaIndex (4,5,7),false,(594771/1000000)⟩⟩, .regular ⟨.polynomial 28,[51, 50, 6],⟨areaIndex (5,8,9),true,(139553/500000)⟩⟩,
   .support 29 ⟨areaIndex (0,4,5), areaIndex (4,5,7), areaIndex (0,5,7), (1023/1000)⟩ [6, 1] ⟨areaIndex (0,5,7),true,(15573/125000)⟩, .regular ⟨.polynomial 30,[9],⟨areaIndex (1,2,5),true,(27363/250000)⟩⟩,
   .regular ⟨.polynomial 31,[8],⟨areaIndex (0,2,5),true,(297621/1000000)⟩⟩, .regular ⟨.polynomial 32,[67],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 33,[73],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[50, 71, 92, 17, 99, 77, 68],⟨areaIndex (3,4,7),true,(23669/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(23669/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩,
   ⟨areaIndex (0,2,5),true,(297621/1000000)⟩, ⟨areaIndex (1,2,5),true,(27363/250000)⟩, ⟨areaIndex (0,5,7),true,(15573/125000)⟩,
   ⟨areaIndex (5,8,9),true,(139553/500000)⟩, ⟨areaIndex (4,5,7),false,(594771/1000000)⟩, ⟨areaIndex (2,5,8),true,(36873/125000)⟩,
   ⟨areaIndex (1,4,9),true,(335141/1000000)⟩, ⟨areaIndex (1,4,5),true,(152973/500000)⟩, ⟨areaIndex (1,2,4),true,(31917/100000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[50, 0, 95, 98, 110, 14, 11],⟨areaIndex (1,2,7),true,(24751/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[51, 1, 96, 99, 105, 85, 10],⟨areaIndex (1,7,9),true,(61847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[51, 69, 7, 100, 103, 78, 29],⟨areaIndex (2,7,9),true,(93273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,0,2, true⟩,[51, 65, 23, 97, 56, 55],⟨areaIndex (0,2,8),false,(763247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,0,9, true⟩,[52, 66, 24, 98, 51, 50],⟨areaIndex (0,8,9),false,(154929/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[53, 67, 25, 99, 111, 87, 22],⟨areaIndex (1,7,8),true,(97453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[54, 68, 26, 100, 9, 45],⟨areaIndex (2,5,8),false,(317287/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[50, 79, 1, 6, 94, 85, 76],⟨areaIndex (3,4,7),true,(121101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, true⟩,[50, 0, 90, 93, 113, 105, 102],⟨areaIndex (0,7,8),true,(23323/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,1,2, true⟩,[50, 71, 31, 90, 54, 53],⟨areaIndex (1,2,8),false,(694033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[12, 77, 31, 87, 120, 119, 117],⟨areaIndex (0,1,7),true,(101791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[50, 73, 19, 37, 121, 119, 118],⟨areaIndex (0,1,8),true,(2257/20000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(2257/20000)⟩, ⟨areaIndex (0,1,7),true,(101791/1000000)⟩, ⟨areaIndex (1,2,8),false,(694033/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(23323/200000)⟩, ⟨areaIndex (3,4,7),true,(121101/1000000)⟩, ⟨areaIndex (2,5,8),false,(317287/500000)⟩,
   ⟨areaIndex (1,7,8),true,(97453/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (0,2,8),false,(763247/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(93273/1000000)⟩, ⟨areaIndex (1,7,9),true,(61847/500000)⟩, ⟨areaIndex (1,2,7),true,(24751/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[51, 74, 20, 38, 15, 24],⟨areaIndex (0,5,8),true,(130983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[52, 75, 21, 39, 89, 81, 78],⟨areaIndex (3,8,9),true,(6153/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,5,9, true⟩,[53, 76, 22, 40, 41, 50],⟨areaIndex (5,8,9),false,(603281/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 73, 87, 36, 93, 85, 84],⟨areaIndex (3,4,7),true,(24797/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 74, 88, 37, 92, 81, 2],⟨areaIndex (3,7,9),true,(125421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 75, 89, 38, 90, 78, 41],⟨areaIndex (4,7,9),true,(11751/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,5, true⟩,[55, 80, 84, 87, 104, 28],⟨areaIndex (1,5,8),true,(121823/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[55, 76, 1, 82, 121, 22, 120],⟨areaIndex (0,2,7),true,(22951/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,3, true⟩,[56, 77, 2, 83, 21, 22, 96],⟨areaIndex (2,3,7),false,(403523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[57, 78, 3, 84, 57],⟨areaIndex (4,5,7),false,(69487/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[7, 35, 79, 80, 26, 111, 110],⟨areaIndex (1,2,7),true,(31053/250000)⟩⟩, .regular ⟨.polynomial 34,[3, 14, 95],⟨areaIndex (0,2,8),true,(393223/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(393223/1000000)⟩, ⟨areaIndex (1,2,7),true,(31053/250000)⟩, ⟨areaIndex (4,5,7),false,(69487/125000)⟩,
   ⟨areaIndex (2,3,7),false,(403523/1000000)⟩, ⟨areaIndex (0,2,7),true,(22951/125000)⟩, ⟨areaIndex (1,5,8),true,(121823/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(11751/62500)⟩, ⟨areaIndex (3,7,9),true,(125421/1000000)⟩, ⟨areaIndex (3,4,7),true,(24797/200000)⟩,
   ⟨areaIndex (5,8,9),false,(603281/1000000)⟩, ⟨areaIndex (3,8,9),true,(6153/50000)⟩, ⟨areaIndex (0,5,8),true,(130983/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[122, 119, 8],⟨areaIndex (0,3,4),true,(61997/200000)⟩⟩, .regular ⟨.polynomial 1,[119, 12, 87],⟨areaIndex (0,4,5),true,(316983/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[3, 108, 41],⟨areaIndex (1,2,4),true,(175191/500000)⟩⟩, .regular ⟨.polynomial 37,[112, 109, 11],⟨areaIndex (1,3,4),true,(61997/200000)⟩⟩,
   .regular ⟨.polynomial 38,[109, 9, 90],⟨areaIndex (1,4,5),true,(307823/1000000)⟩⟩, .regular ⟨.polynomial 39,[111, 27, 11],⟨areaIndex (1,4,9),true,(40471/100000)⟩⟩,
   .regular ⟨.polynomial 40,[97, 13, 87],⟨areaIndex (3,5,9),true,(311421/1000000)⟩⟩, .regular ⟨.polynomial 6,[141, 106, 34, 4, 84],⟨areaIndex (1,2,5),true,(191501/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 105, 120, 107, 77],⟨areaIndex (2,5,9),true,(106139/1000000)⟩⟩, .regular ⟨.polynomial 41,[111, 0, 109, 108, 35],⟨areaIndex (2,4,9),true,(2139/20000)⟩⟩,
   .regular ⟨.polynomial 42,[137, 102, 9, 110, 35],⟨areaIndex (0,3,9),true,(4379/25000)⟩⟩, .regular ⟨.polynomial 43,[49, 103, 7, 111, 36],⟨areaIndex (1,3,9),true,(5099/40000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(5099/40000)⟩, ⟨areaIndex (0,3,9),true,(4379/25000)⟩, ⟨areaIndex (2,4,9),true,(2139/20000)⟩,
   ⟨areaIndex (2,5,9),true,(106139/1000000)⟩, ⟨areaIndex (1,2,5),true,(191501/1000000)⟩, ⟨areaIndex (3,5,9),true,(311421/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(40471/100000)⟩, ⟨areaIndex (1,4,5),true,(307823/1000000)⟩, ⟨areaIndex (1,3,4),true,(61997/200000)⟩,
   ⟨areaIndex (1,2,4),true,(175191/500000)⟩, ⟨areaIndex (0,4,5),true,(316983/1000000)⟩, ⟨areaIndex (0,3,4),true,(61997/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 44,[98, 18, 97, 96, 14],⟨areaIndex (4,8,9),true,(147559/1000000)⟩⟩, .regular ⟨.polynomial 45,[40, 99, 11, 45, 76],⟨areaIndex (0,5,8),true,(68731/500000)⟩⟩,
   .regular ⟨.polynomial 46,[41, 99, 12, 5, 77],⟨areaIndex (0,5,9),true,(136229/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 100, 10, 6, 78],⟨areaIndex (1,5,9),true,(37563/200000)⟩⟩,
   .regular ⟨.polynomial 48,[11, 46, 0, 102, 76],⟨areaIndex (1,5,8),true,(15441/125000)⟩⟩, .regular ⟨.polynomial 13,[116, 98, 8, 104, 77],⟨areaIndex (2,5,7),true,(56251/500000)⟩⟩,
   .regular ⟨.polynomial 49,[143, 103, 3, 8, 89],⟨areaIndex (2,5,9),true,(106439/1000000)⟩⟩, .regular ⟨.polynomial 50,[118, 32, 17, 20, 46, 125, 96],⟨areaIndex (1,5,7),true,(156191/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[119, 148, 18, 132, 47, 14, 97],⟨areaIndex (1,5,9),true,(243281/1000000)⟩⟩, .regular ⟨.polynomial 52,[153, 117, 127, 21, 34, 71, 35],⟨areaIndex (0,4,7),true,(93999/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[148, 29, 12, 144, 147, 30, 93],⟨areaIndex (2,3,7),true,(94899/1000000)⟩⟩, .regular ⟨.polynomial 19,[107, 4, 119, 108, 73, 104, 32],⟨areaIndex (2,4,7),true,(145357/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(145357/1000000)⟩, ⟨areaIndex (2,3,7),true,(94899/1000000)⟩, ⟨areaIndex (0,4,7),true,(93999/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(243281/1000000)⟩, ⟨areaIndex (1,5,7),true,(156191/1000000)⟩, ⟨areaIndex (2,5,9),true,(106439/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(56251/500000)⟩, ⟨areaIndex (1,5,8),true,(15441/125000)⟩, ⟨areaIndex (1,5,9),true,(37563/200000)⟩,
   ⟨areaIndex (0,5,9),true,(136229/500000)⟩, ⟨areaIndex (0,5,8),true,(68731/500000)⟩, ⟨areaIndex (4,8,9),true,(147559/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 20,[124, 42, 12, 120, 136, 112, 83],⟨areaIndex (1,2,3),true,(124723/1000000)⟩⟩, .regular ⟨.polynomial 21,[110, 121, 6, 109, 15, 107, 88],⟨areaIndex (7,8,9),true,(47861/500000)⟩⟩,
   .regular ⟨.polynomial 54,[152, 107, 24, 47, 53, 32, 89],⟨areaIndex (0,7,9),true,(373/2500)⟩⟩, .regular ⟨.polynomial 22,[145, 13, 113],⟨areaIndex (0,4,5),true,(161731/500000)⟩⟩,
   .regular ⟨.polynomial 23,[29, 134, 4],⟨areaIndex (1,2,4),true,(362569/1000000)⟩⟩, .regular ⟨.polynomial 24,[134, 12, 115],⟨areaIndex (1,4,5),true,(38691/125000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 126, 112],⟨areaIndex (2,5,8),true,(149251/500000)⟩⟩, .regular ⟨.polynomial 28,[113, 112, 5],⟨areaIndex (5,8,9),true,(140861/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(161731/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[107, 41, 11, 155, 161, 21, 27],⟨areaIndex (1,7,9),true,(13693/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[106, 120, 20, 152, 47, 140, 14],⟨areaIndex (1,7,8),true,(101627/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[107, 121, 21, 153, 2, 98],⟨areaIndex (2,5,8),false,(631477/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(631477/1000000)⟩, ⟨areaIndex (1,7,8),true,(101627/1000000)⟩, ⟨areaIndex (1,7,9),true,(13693/100000)⟩,
   ⟨areaIndex (0,2,5),true,(161731/500000)⟩, ⟨areaIndex (5,8,9),true,(140861/500000)⟩, ⟨areaIndex (2,5,8),true,(149251/500000)⟩,
   ⟨areaIndex (1,4,5),true,(38691/125000)⟩, ⟨areaIndex (1,2,4),true,(362569/1000000)⟩, ⟨areaIndex (0,4,5),true,(161731/500000)⟩,
   ⟨areaIndex (0,7,9),true,(373/2500)⟩, ⟨areaIndex (7,8,9),true,(47861/500000)⟩, ⟨areaIndex (1,2,3),true,(124723/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[108, 122, 22, 154, 25, 128, 29],⟨areaIndex (3,8,9),true,(129027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[108, 43, 10, 15, 171, 8, 149],⟨areaIndex (1,2,7),true,(138697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[107, 14, 144, 0, 169, 5, 10],⟨areaIndex (0,5,7),true,(161821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[108, 15, 145, 1, 51, 39, 157],⟨areaIndex (0,7,8),true,(4147/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[54, 136, 5, 2, 36, 142, 133],⟨areaIndex (3,4,7),true,(62899/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[107, 0, 147, 150, 153, 141, 31],⟨areaIndex (2,7,9),true,(94771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[68, 133, 24, 19, 176, 175, 173],⟨areaIndex (0,1,7),true,(51037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[106, 129, 12, 93, 177, 175, 174],⟨areaIndex (0,1,8),true,(113087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[107, 130, 13, 94, 11, 16],⟨areaIndex (0,5,8),true,(143647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[9, 127, 141, 27, 145, 38, 8],⟨areaIndex (3,7,9),true,(65793/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[10, 128, 142, 28, 36, 131, 33],⟨areaIndex (4,7,9),true,(200641/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[49, 129, 131, 133, 139, 40, 1],⟨areaIndex (3,8,9),true,(33999/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(33999/250000)⟩, ⟨areaIndex (4,7,9),true,(200641/1000000)⟩, ⟨areaIndex (3,7,9),true,(65793/500000)⟩,
   ⟨areaIndex (0,5,8),true,(143647/1000000)⟩, ⟨areaIndex (0,1,8),true,(113087/1000000)⟩, ⟨areaIndex (0,1,7),true,(51037/500000)⟩,
   ⟨areaIndex (2,7,9),true,(94771/1000000)⟩, ⟨areaIndex (3,4,7),true,(62899/500000)⟩, ⟨areaIndex (0,7,8),true,(4147/31250)⟩,
   ⟨areaIndex (0,5,7),true,(161821/1000000)⟩, ⟨areaIndex (1,2,7),true,(138697/1000000)⟩, ⟨areaIndex (3,8,9),true,(129027/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[50, 130, 132, 134, 133, 1],⟨areaIndex (4,8,9),true,(149671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[109, 130, 2, 136, 175, 16, 174],⟨areaIndex (0,2,7),true,(19289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[110, 131, 3, 137, 21, 42, 162],⟨areaIndex (1,2,7),true,(146569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[111, 132, 4, 138, 150, 32],⟨areaIndex (2,5,7),true,(56301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[112, 133, 5, 139, 112],⟨areaIndex (4,5,7),false,(543271/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[113, 21, 4, 139, 23, 32],⟨areaIndex (1,5,8),true,(131227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[114, 22, 5, 140, 114],⟨areaIndex (5,8,9),false,(594241/1000000)⟩⟩, .regular ⟨.polynomial 0,[139, 29],⟨areaIndex (4,5,9),true,(173893/250000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 16, 152],⟨areaIndex (0,2,8),true,(209297/500000)⟩⟩, .regular ⟨.polynomial 1,[175, 12, 143],⟨areaIndex (0,4,5),true,(329647/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 164, 34],⟨areaIndex (1,2,4),true,(192463/500000)⟩⟩, .regular ⟨.polynomial 37,[168, 165, 18],⟨areaIndex (1,3,4),true,(155899/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(155899/500000)⟩, ⟨areaIndex (1,2,4),true,(192463/500000)⟩, ⟨areaIndex (0,4,5),true,(329647/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(209297/500000)⟩, ⟨areaIndex (4,5,9),true,(173893/250000)⟩, ⟨areaIndex (5,8,9),false,(594241/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(131227/1000000)⟩, ⟨areaIndex (4,5,7),false,(543271/1000000)⟩, ⟨areaIndex (2,5,7),true,(56301/500000)⟩,
   ⟨areaIndex (1,2,7),true,(146569/1000000)⟩, ⟨areaIndex (0,2,7),true,(19289/100000)⟩, ⟨areaIndex (4,8,9),true,(149671/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[165, 6, 146],⟨areaIndex (1,4,5),true,(317227/1000000)⟩⟩, .regular ⟨.polynomial 39,[167, 27, 14],⟨areaIndex (1,4,9),true,(430571/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 158, 144],⟨areaIndex (2,5,8),true,(149301/500000)⟩⟩, .regular ⟨.polynomial 40,[154, 17, 144],⟨areaIndex (3,5,9),true,(158793/500000)⟩⟩,
   .regular ⟨.polynomial 6,[198, 163, 31, 5, 141],⟨areaIndex (1,2,5),true,(107223/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 55, 177, 164, 134],⟨areaIndex (2,5,9),true,(22549/200000)⟩⟩,
   .regular ⟨.polynomial 41,[168, 0, 166, 165, 92],⟨areaIndex (2,4,9),true,(21607/200000)⟩⟩, .regular ⟨.polynomial 43,[42, 159, 7, 167, 92],⟨areaIndex (1,3,9),true,(33167/250000)⟩⟩,
   .regular ⟨.polynomial 56,[167, 152, 44, 154, 15],⟨areaIndex (2,4,8),true,(28737/200000)⟩⟩, .regular ⟨.polynomial 44,[155, 22, 13, 153, 16],⟨areaIndex (4,8,9),true,(76709/500000)⟩⟩,
   .regular ⟨.polynomial 45,[37, 156, 12, 7, 133],⟨areaIndex (0,5,8),true,(72889/500000)⟩⟩, .regular ⟨.polynomial 48,[10, 39, 50, 157, 131],⟨areaIndex (1,5,8),true,(133819/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(133819/1000000)⟩, ⟨areaIndex (0,5,8),true,(72889/500000)⟩, ⟨areaIndex (4,8,9),true,(76709/500000)⟩,
   ⟨areaIndex (2,4,8),true,(28737/200000)⟩, ⟨areaIndex (1,3,9),true,(33167/250000)⟩, ⟨areaIndex (2,4,9),true,(21607/200000)⟩,
   ⟨areaIndex (2,5,9),true,(22549/200000)⟩, ⟨areaIndex (1,2,5),true,(107223/500000)⟩, ⟨areaIndex (3,5,9),true,(158793/500000)⟩,
   ⟨areaIndex (2,5,8),true,(149301/500000)⟩, ⟨areaIndex (1,4,9),true,(430571/1000000)⟩, ⟨areaIndex (1,4,5),true,(317227/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 13,[171, 153, 6, 159, 132],⟨areaIndex (2,5,7),true,(7169/62500)⟩⟩, .regular ⟨.polynomial 50,[172, 30, 15, 22, 40, 179, 150],⟨areaIndex (1,5,7),true,(42321/250000)⟩⟩,
   .regular ⟨.polynomial 51,[173, 202, 16, 186, 41, 12, 151],⟨areaIndex (1,5,9),true,(265969/1000000)⟩⟩, .regular ⟨.polynomial 57,[169, 33, 11, 51, 167, 2, 135],⟨areaIndex (2,3,7),true,(99499/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[208, 172, 182, 19, 33, 7, 90],⟨areaIndex (0,4,7),true,(48817/500000)⟩⟩, .regular ⟨.polynomial 19,[161, 11, 173, 21, 8, 158, 22],⟨areaIndex (2,4,7),true,(14899/100000)⟩⟩,
   .regular ⟨.polynomial 20,[178, 43, 10, 174, 190, 166, 137],⟨areaIndex (1,2,3),true,(64199/500000)⟩⟩, .regular ⟨.polynomial 21,[23, 175, 13, 163, 12, 161, 142],⟨areaIndex (7,8,9),true,(24167/250000)⟩⟩,
   .regular ⟨.polynomial 54,[206, 161, 22, 38, 47, 33, 143],⟨areaIndex (0,7,9),true,(40311/250000)⟩⟩, .regular ⟨.polynomial 22,[199, 10, 167],⟨areaIndex (0,4,5),true,(165889/500000)⟩⟩,
   .regular ⟨.polynomial 23,[31, 188, 4],⟨areaIndex (1,2,4),true,(388559/1000000)⟩⟩, .regular ⟨.polynomial 24,[188, 11, 169],⟨areaIndex (1,4,5),true,(319819/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(319819/1000000)⟩, ⟨areaIndex (1,2,4),true,(388559/1000000)⟩, ⟨areaIndex (0,4,5),true,(165889/500000)⟩,
   ⟨areaIndex (0,7,9),true,(40311/250000)⟩, ⟨areaIndex (7,8,9),true,(24167/250000)⟩, ⟨areaIndex (1,2,3),true,(64199/500000)⟩,
   ⟨areaIndex (2,4,7),true,(14899/100000)⟩, ⟨areaIndex (0,4,7),true,(48817/500000)⟩, ⟨areaIndex (2,3,7),true,(99499/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(265969/1000000)⟩, ⟨areaIndex (1,5,7),true,(42321/250000)⟩, ⟨areaIndex (2,5,7),true,(7169/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[11, 180, 166],⟨areaIndex (2,5,8),true,(9397/31250)⟩⟩, .regular ⟨.polynomial 28,[167, 166, 5],⟨areaIndex (5,8,9),true,(70667/250000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(165889/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[161, 46, 10, 209, 215, 19, 25],⟨areaIndex (1,7,9),true,(14107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[161, 179, 49, 210, 213, 188, 22],⟨areaIndex (2,7,9),true,(47543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[161, 175, 18, 207, 46, 195, 15],⟨areaIndex (1,7,8),true,(10323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[162, 176, 19, 208, 3, 153],⟨areaIndex (2,5,8),false,(7881/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[162, 44, 10, 14, 225, 8, 203],⟨areaIndex (1,2,7),true,(147147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[161, 14, 198, 0, 223, 5, 10],⟨areaIndex (0,5,7),true,(33381/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[162, 15, 199, 1, 49, 36, 211],⟨areaIndex (0,7,8),true,(33971/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[108, 190, 4, 2, 34, 196, 187],⟨areaIndex (3,4,7),true,(1261/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[121, 186, 22, 19, 229, 228, 226],⟨areaIndex (0,1,7),true,(25563/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(25563/250000)⟩, ⟨areaIndex (3,4,7),true,(1261/10000)⟩, ⟨areaIndex (0,7,8),true,(33971/250000)⟩,
   ⟨areaIndex (0,5,7),true,(33381/200000)⟩, ⟨areaIndex (1,2,7),true,(147147/1000000)⟩, ⟨areaIndex (2,5,8),false,(7881/12500)⟩,
   ⟨areaIndex (1,7,8),true,(10323/100000)⟩, ⟨areaIndex (2,7,9),true,(47543/500000)⟩, ⟨areaIndex (1,7,9),true,(14107/100000)⟩,
   ⟨areaIndex (0,2,5),true,(165889/500000)⟩, ⟨areaIndex (5,8,9),true,(70667/250000)⟩, ⟨areaIndex (2,5,8),true,(9397/31250)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[159, 182, 11, 27, 230, 228, 227],⟨areaIndex (0,1,8),true,(22647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[160, 183, 12, 28, 10, 15],⟨areaIndex (0,5,8),true,(18521/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[7, 180, 194, 25, 198, 34, 50],⟨areaIndex (3,7,9),true,(2679/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[8, 181, 195, 26, 32, 43, 29],⟨areaIndex (4,7,9),true,(202957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[47, 182, 184, 186, 192, 36, 1],⟨areaIndex (3,8,9),true,(27691/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[48, 183, 185, 187, 45, 1],⟨areaIndex (4,8,9),true,(76907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[162, 183, 2, 189, 228, 15, 227],⟨areaIndex (0,2,7),true,(39109/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[163, 184, 3, 190, 20, 38, 215],⟨areaIndex (1,2,7),true,(77647/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[164, 185, 4, 191, 164],⟨areaIndex (4,5,7),false,(108191/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[165, 19, 3, 191, 21, 30],⟨areaIndex (1,5,8),true,(68787/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[166, 20, 4, 192, 166],⟨areaIndex (5,8,9),false,(295049/500000)⟩⟩, .regular ⟨.polynomial 0,[191, 27],⟨areaIndex (4,5,9),true,(348259/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(348259/500000)⟩, ⟨areaIndex (5,8,9),false,(295049/500000)⟩, ⟨areaIndex (1,5,8),true,(68787/500000)⟩,
   ⟨areaIndex (4,5,7),false,(108191/200000)⟩, ⟨areaIndex (1,2,7),true,(77647/500000)⟩, ⟨areaIndex (0,2,7),true,(39109/200000)⟩,
   ⟨areaIndex (4,8,9),true,(76907/500000)⟩, ⟨areaIndex (3,8,9),true,(27691/200000)⟩, ⟨areaIndex (4,7,9),true,(202957/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2679/20000)⟩, ⟨areaIndex (0,5,8),true,(18521/125000)⟩, ⟨areaIndex (0,1,8),true,(22647/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 34,[5, 14, 204],⟨areaIndex (0,2,8),true,(424429/1000000)⟩⟩, .regular ⟨.polynomial 1,[227, 11, 195],⟨areaIndex (0,4,5),true,(41771/125000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 216, 32],⟨areaIndex (1,2,4),true,(99321/250000)⟩⟩, .regular ⟨.polynomial 37,[220, 217, 16],⟨areaIndex (1,3,4),true,(3121/10000)⟩⟩,
   .regular ⟨.polynomial 38,[217, 6, 198],⟨areaIndex (1,4,5),true,(161787/500000)⟩⟩, .regular ⟨.polynomial 39,[219, 25, 13],⟨areaIndex (1,4,9),true,(437027/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[205, 15, 195],⟨areaIndex (3,5,9),true,(6399/20000)⟩⟩, .regular ⟨.polynomial 6,[249, 214, 28, 4, 192],⟨areaIndex (1,2,5),true,(27841/125000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 49, 228, 215, 185],⟨areaIndex (2,5,9),true,(57099/500000)⟩⟩, .regular ⟨.polynomial 41,[219, 0, 217, 216, 143],⟨areaIndex (2,4,9),true,(54137/500000)⟩⟩,
   .regular ⟨.polynomial 43,[39, 210, 6, 218, 143],⟨areaIndex (1,3,9),true,(33469/250000)⟩⟩, .regular ⟨.polynomial 56,[218, 203, 41, 205, 14],⟨areaIndex (2,4,8),true,(5797/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(5797/40000)⟩, ⟨areaIndex (1,3,9),true,(33469/250000)⟩, ⟨areaIndex (2,4,9),true,(54137/500000)⟩,
   ⟨areaIndex (2,5,9),true,(57099/500000)⟩, ⟨areaIndex (1,2,5),true,(27841/125000)⟩, ⟨areaIndex (3,5,9),true,(6399/20000)⟩,
   ⟨areaIndex (1,4,9),true,(437027/1000000)⟩, ⟨areaIndex (1,4,5),true,(161787/500000)⟩, ⟨areaIndex (1,3,4),true,(3121/10000)⟩,
   ⟨areaIndex (1,2,4),true,(99321/250000)⟩, ⟨areaIndex (0,4,5),true,(41771/125000)⟩, ⟨areaIndex (0,2,8),true,(424429/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 44,[206, 20, 12, 204, 15],⟨areaIndex (4,8,9),true,(38659/250000)⟩⟩, .regular ⟨.polynomial 45,[34, 207, 11, 36, 184],⟨areaIndex (0,5,8),true,(18623/125000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 36, 47, 208, 182],⟨areaIndex (1,5,8),true,(69421/500000)⟩⟩, .regular ⟨.polynomial 13,[222, 204, 6, 210, 183],⟨areaIndex (2,5,7),true,(115189/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[223, 28, 14, 20, 37, 230, 201],⟨areaIndex (1,5,7),true,(4359/25000)⟩⟩, .regular ⟨.polynomial 51,[224, 253, 15, 237, 38, 11, 202],⟨areaIndex (1,5,9),true,(272937/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[220, 37, 11, 48, 218, 2, 186],⟨areaIndex (2,3,7),true,(101457/1000000)⟩⟩, .regular ⟨.polynomial 52,[259, 223, 233, 18, 31, 7, 141],⟨areaIndex (0,4,7),true,(24659/250000)⟩⟩,
   .regular ⟨.polynomial 19,[212, 11, 224, 20, 8, 209, 21],⟨areaIndex (2,4,7),true,(150609/1000000)⟩⟩, .regular ⟨.polynomial 20,[229, 39, 10, 225, 241, 217, 188],⟨areaIndex (1,2,3),true,(129501/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[22, 226, 13, 214, 12, 212, 193],⟨areaIndex (7,8,9),true,(48473/500000)⟩⟩, .regular ⟨.polynomial 22,[249, 9, 217],⟨areaIndex (0,4,5),true,(41873/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(41873/125000)⟩, ⟨areaIndex (7,8,9),true,(48473/500000)⟩, ⟨areaIndex (1,2,3),true,(129501/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(150609/1000000)⟩, ⟨areaIndex (0,4,7),true,(24659/250000)⟩, ⟨areaIndex (2,3,7),true,(101457/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(272937/1000000)⟩, ⟨areaIndex (1,5,7),true,(4359/25000)⟩, ⟨areaIndex (2,5,7),true,(115189/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(69421/500000)⟩, ⟨areaIndex (0,5,8),true,(18623/125000)⟩, ⟨areaIndex (4,8,9),true,(38659/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 23,[28, 238, 3],⟨areaIndex (1,2,4),true,(398903/1000000)⟩⟩, .regular ⟨.polynomial 24,[238, 10, 219],⟨areaIndex (1,4,5),true,(162421/500000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 230, 216],⟨areaIndex (2,5,8),true,(301189/1000000)⟩⟩, .regular ⟨.polynomial 28,[217, 216, 4],⟨areaIndex (5,8,9),true,(141473/500000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(41873/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[211, 42, 9, 259, 265, 18, 23],⟨areaIndex (1,7,9),true,(28421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[211, 229, 45, 260, 263, 238, 21],⟨areaIndex (2,7,9),true,(95239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[211, 225, 17, 257, 43, 245, 14],⟨areaIndex (1,7,8),true,(5193/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[212, 226, 18, 258, 3, 203],⟨areaIndex (2,5,8),false,(39381/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[210, 12, 247, 37, 272, 4, 9],⟨areaIndex (0,5,7),true,(85219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[211, 13, 248, 38, 45, 33, 260],⟨areaIndex (0,7,8),true,(68327/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[157, 239, 3, 39, 31, 245, 236],⟨areaIndex (3,4,7),true,(126163/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(126163/1000000)⟩, ⟨areaIndex (0,7,8),true,(68327/500000)⟩, ⟨areaIndex (0,5,7),true,(85219/500000)⟩,
   ⟨areaIndex (2,5,8),false,(39381/62500)⟩, ⟨areaIndex (1,7,8),true,(5193/50000)⟩, ⟨areaIndex (2,7,9),true,(95239/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(28421/200000)⟩, ⟨areaIndex (0,2,5),true,(41873/125000)⟩, ⟨areaIndex (5,8,9),true,(141473/500000)⟩,
   ⟨areaIndex (2,5,8),true,(301189/1000000)⟩, ⟨areaIndex (1,4,5),true,(162421/500000)⟩, ⟨areaIndex (1,2,4),true,(398903/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[170, 235, 20, 17, 278, 277, 275],⟨areaIndex (0,1,7),true,(102291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[208, 231, 10, 25, 279, 277, 276],⟨areaIndex (0,1,8),true,(28317/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[209, 232, 11, 26, 9, 14],⟨areaIndex (0,5,8),true,(18723/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 229, 243, 23, 247, 32, 46],⟨areaIndex (3,7,9),true,(67403/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 230, 244, 24, 30, 40, 27],⟨areaIndex (4,7,9),true,(50893/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[44, 231, 233, 235, 241, 34, 1],⟨areaIndex (3,8,9),true,(34801/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[45, 232, 234, 236, 42, 1],⟨areaIndex (4,8,9),true,(154741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[211, 232, 2, 238, 277, 14, 276],⟨areaIndex (0,2,7),true,(393/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[212, 233, 3, 239, 19, 36, 264],⟨areaIndex (1,2,7),true,(39637/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[213, 234, 4, 240, 213],⟨areaIndex (4,5,7),false,(27017/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[214, 18, 3, 240, 20, 28],⟨areaIndex (1,5,8),true,(140153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[215, 19, 4, 241, 215],⟨areaIndex (5,8,9),false,(589171/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(589171/1000000)⟩, ⟨areaIndex (1,5,8),true,(140153/1000000)⟩, ⟨areaIndex (4,5,7),false,(27017/50000)⟩,
   ⟨areaIndex (1,2,7),true,(39637/250000)⟩, ⟨areaIndex (0,2,7),true,(393/2000)⟩, ⟨areaIndex (4,8,9),true,(154741/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(34801/250000)⟩, ⟨areaIndex (4,7,9),true,(50893/250000)⟩, ⟨areaIndex (3,7,9),true,(67403/500000)⟩,
   ⟨areaIndex (0,5,8),true,(18723/125000)⟩, ⟨areaIndex (0,1,8),true,(28317/250000)⟩, ⟨areaIndex (0,1,7),true,(102291/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[240, 25],⟨areaIndex (4,5,9),true,(174199/250000)⟩⟩, .regular ⟨.polynomial 34,[5, 14, 253],⟨areaIndex (0,2,8),true,(213077/500000)⟩⟩,
   .regular ⟨.polynomial 1,[276, 11, 244],⟨areaIndex (0,4,5),true,(41973/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 265, 30],⟨areaIndex (1,2,4),true,(402157/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[269, 266, 16],⟨areaIndex (1,3,4),true,(312163/1000000)⟩⟩, .regular ⟨.polynomial 38,[266, 6, 247],⟨areaIndex (1,4,5),true,(326153/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[268, 24, 13],⟨areaIndex (1,4,9),true,(438677/1000000)⟩⟩, .regular ⟨.polynomial 40,[254, 15, 244],⟨areaIndex (3,5,9),true,(160403/500000)⟩⟩,
   .regular ⟨.polynomial 6,[298, 263, 27, 4, 241],⟨areaIndex (1,2,5),true,(28253/125000)⟩⟩, .regular ⟨.polynomial 7,[0, 47, 277, 264, 234],⟨areaIndex (2,5,9),true,(57363/500000)⟩⟩,
   .regular ⟨.polynomial 41,[268, 0, 266, 265, 192],⟨areaIndex (2,4,9),true,(2709/25000)⟩⟩, .regular ⟨.polynomial 43,[37, 259, 6, 267, 192],⟨areaIndex (1,3,9),true,(134231/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(134231/1000000)⟩, ⟨areaIndex (2,4,9),true,(2709/25000)⟩, ⟨areaIndex (2,5,9),true,(57363/500000)⟩,
   ⟨areaIndex (1,2,5),true,(28253/125000)⟩, ⟨areaIndex (3,5,9),true,(160403/500000)⟩, ⟨areaIndex (1,4,9),true,(438677/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(326153/1000000)⟩, ⟨areaIndex (1,3,4),true,(312163/1000000)⟩, ⟨areaIndex (1,2,4),true,(402157/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(41973/125000)⟩, ⟨areaIndex (0,2,8),true,(213077/500000)⟩, ⟨areaIndex (4,5,9),true,(174199/250000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 56,[267, 252, 39, 254, 14],⟨areaIndex (2,4,8),true,(18171/125000)⟩⟩, .regular ⟨.polynomial 44,[255, 20, 12, 253, 15],⟨areaIndex (4,8,9),true,(30993/200000)⟩⟩,
   .regular ⟨.polynomial 45,[33, 256, 11, 35, 233],⟨areaIndex (0,5,8),true,(75029/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 35, 45, 257, 231],⟨areaIndex (1,5,8),true,(35149/250000)⟩⟩,
   .regular ⟨.polynomial 13,[271, 253, 6, 259, 232],⟨areaIndex (2,5,7),true,(23073/200000)⟩⟩, .regular ⟨.polynomial 50,[272, 28, 14, 20, 36, 279, 250],⟨areaIndex (1,5,7),true,(176253/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[273, 302, 15, 286, 37, 11, 251],⟨areaIndex (1,5,9),true,(68831/250000)⟩⟩, .regular ⟨.polynomial 57,[269, 36, 11, 46, 267, 2, 235],⟨areaIndex (2,3,7),true,(1023/10000)⟩⟩,
   .regular ⟨.polynomial 52,[308, 272, 282, 18, 31, 7, 190],⟨areaIndex (0,4,7),true,(4947/50000)⟩⟩, .regular ⟨.polynomial 19,[261, 11, 273, 20, 8, 258, 21],⟨areaIndex (2,4,7),true,(37761/250000)⟩⟩,
   .regular ⟨.polynomial 20,[278, 38, 10, 274, 290, 266, 237],⟨areaIndex (1,2,3),true,(129887/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 275, 13, 263, 12, 261, 242],⟨areaIndex (7,8,9),true,(1213/12500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(1213/12500)⟩, ⟨areaIndex (1,2,3),true,(129887/1000000)⟩, ⟨areaIndex (2,4,7),true,(37761/250000)⟩,
   ⟨areaIndex (0,4,7),true,(4947/50000)⟩, ⟨areaIndex (2,3,7),true,(1023/10000)⟩, ⟨areaIndex (1,5,9),true,(68831/250000)⟩,
   ⟨areaIndex (1,5,7),true,(176253/1000000)⟩, ⟨areaIndex (2,5,7),true,(23073/200000)⟩, ⟨areaIndex (1,5,8),true,(35149/250000)⟩,
   ⟨areaIndex (0,5,8),true,(75029/500000)⟩, ⟨areaIndex (4,8,9),true,(30993/200000)⟩, ⟨areaIndex (2,4,8),true,(18171/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[298, 9, 266],⟨areaIndex (0,4,5),true,(168029/500000)⟩⟩, .regular ⟨.polynomial 23,[28, 287, 3],⟨areaIndex (1,2,4),true,(12581/31250)⟩⟩,
   .regular ⟨.polynomial 24,[287, 10, 268],⟨areaIndex (1,4,5),true,(81649/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 279, 265],⟨areaIndex (2,5,8),true,(60273/200000)⟩⟩,
   .regular ⟨.polynomial 28,[266, 265, 4],⟨areaIndex (5,8,9),true,(1769/6250)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(168029/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[260, 42, 9, 308, 314, 18, 23],⟨areaIndex (1,7,9),true,(142379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[260, 278, 45, 309, 312, 287, 21],⟨areaIndex (2,7,9),true,(19059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[260, 274, 17, 306, 43, 294, 14],⟨areaIndex (1,7,8),true,(26023/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[261, 275, 18, 307, 3, 252],⟨areaIndex (2,5,8),false,(629967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[259, 12, 296, 37, 321, 4, 9],⟨areaIndex (0,5,7),true,(171801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[260, 13, 297, 38, 45, 33, 309],⟨areaIndex (0,7,8),true,(68439/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(68439/500000)⟩, ⟨areaIndex (0,5,7),true,(171801/1000000)⟩, ⟨areaIndex (2,5,8),false,(629967/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(26023/250000)⟩, ⟨areaIndex (2,7,9),true,(19059/200000)⟩, ⟨areaIndex (1,7,9),true,(142379/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(168029/500000)⟩, ⟨areaIndex (5,8,9),true,(1769/6250)⟩, ⟨areaIndex (2,5,8),true,(60273/200000)⟩,
   ⟨areaIndex (1,4,5),true,(81649/250000)⟩, ⟨areaIndex (1,2,4),true,(12581/31250)⟩, ⟨areaIndex (0,4,5),true,(168029/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[206, 288, 3, 39, 31, 294, 285],⟨areaIndex (3,4,7),true,(6309/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[219, 284, 20, 17, 327, 326, 324],⟨areaIndex (0,1,7),true,(20461/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[257, 280, 10, 25, 328, 326, 325],⟨areaIndex (0,1,8),true,(113279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[258, 281, 11, 26, 9, 14],⟨areaIndex (0,5,8),true,(37583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 278, 292, 23, 296, 32, 46],⟨areaIndex (3,7,9),true,(135091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 279, 293, 24, 30, 40, 27],⟨areaIndex (4,7,9),true,(203763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[44, 280, 282, 284, 290, 34, 1],⟨areaIndex (3,8,9),true,(139453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[45, 281, 283, 285, 42, 1],⟨areaIndex (4,8,9),true,(77499/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[260, 281, 2, 287, 326, 14, 325],⟨areaIndex (0,2,7),true,(196817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[261, 282, 3, 288, 19, 36, 313],⟨areaIndex (1,2,7),true,(15979/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[262, 283, 4, 289, 262],⟨areaIndex (4,5,7),false,(540149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[263, 18, 3, 289, 20, 28],⟨areaIndex (1,5,8),true,(17631/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(17631/125000)⟩, ⟨areaIndex (4,5,7),false,(540149/1000000)⟩, ⟨areaIndex (1,2,7),true,(15979/100000)⟩,
   ⟨areaIndex (0,2,7),true,(196817/1000000)⟩, ⟨areaIndex (4,8,9),true,(77499/500000)⟩, ⟨areaIndex (3,8,9),true,(139453/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(203763/1000000)⟩, ⟨areaIndex (3,7,9),true,(135091/1000000)⟩, ⟨areaIndex (0,5,8),true,(37583/250000)⟩,
   ⟨areaIndex (0,1,8),true,(113279/1000000)⟩, ⟨areaIndex (0,1,7),true,(20461/200000)⟩, ⟨areaIndex (3,4,7),true,(6309/50000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[264, 19, 4, 290, 264],⟨areaIndex (5,8,9),false,(294457/500000)⟩⟩, .regular ⟨.polynomial 0,[289, 25],⟨areaIndex (4,5,9),true,(69689/100000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 14, 302],⟨areaIndex (0,2,8),true,(85339/200000)⟩⟩, .regular ⟨.polynomial 1,[325, 11, 293],⟨areaIndex (0,4,5),true,(84083/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 314, 30],⟨areaIndex (1,2,4),true,(201917/500000)⟩⟩, .regular ⟨.polynomial 37,[318, 315, 16],⟨areaIndex (1,3,4),true,(15609/50000)⟩⟩,
   .regular ⟨.polynomial 38,[315, 6, 296],⟨areaIndex (1,4,5),true,(40881/125000)⟩⟩, .regular ⟨.polynomial 39,[317, 24, 13],⟨areaIndex (1,4,9),true,(219571/500000)⟩⟩,
   .regular ⟨.polynomial 40,[303, 15, 293],⟨areaIndex (3,5,9),true,(321091/1000000)⟩⟩, .regular ⟨.polynomial 6,[347, 312, 27, 4, 290],⟨areaIndex (1,2,5),true,(227153/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 47, 326, 313, 283],⟨areaIndex (2,5,9),true,(114909/1000000)⟩⟩, .regular ⟨.polynomial 41,[317, 0, 315, 314, 241],⟨areaIndex (2,4,9),true,(10839/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(10839/100000)⟩, ⟨areaIndex (2,5,9),true,(114909/1000000)⟩, ⟨areaIndex (1,2,5),true,(227153/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(321091/1000000)⟩, ⟨areaIndex (1,4,9),true,(219571/500000)⟩, ⟨areaIndex (1,4,5),true,(40881/125000)⟩,
   ⟨areaIndex (1,3,4),true,(15609/50000)⟩, ⟨areaIndex (1,2,4),true,(201917/500000)⟩, ⟨areaIndex (0,4,5),true,(84083/250000)⟩,
   ⟨areaIndex (0,2,8),true,(85339/200000)⟩, ⟨areaIndex (4,5,9),true,(69689/100000)⟩, ⟨areaIndex (5,8,9),false,(294457/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[37, 308, 6, 316, 241],⟨areaIndex (1,3,9),true,(134353/1000000)⟩⟩, .regular ⟨.polynomial 56,[316, 301, 39, 303, 14],⟨areaIndex (2,4,8),true,(29099/200000)⟩⟩,
   .regular ⟨.polynomial 44,[304, 20, 12, 302, 15],⟨areaIndex (4,8,9),true,(155069/1000000)⟩⟩, .regular ⟨.polynomial 45,[33, 305, 11, 35, 282],⟨areaIndex (0,5,8),true,(6017/40000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 35, 45, 306, 280],⟨areaIndex (1,5,8),true,(141201/1000000)⟩⟩, .regular ⟨.polynomial 13,[320, 302, 6, 308, 281],⟨areaIndex (2,5,7),true,(57713/500000)⟩⟩,
   .regular ⟨.polynomial 50,[321, 28, 14, 20, 36, 328, 299],⟨areaIndex (1,5,7),true,(3539/20000)⟩⟩, .regular ⟨.polynomial 51,[322, 351, 15, 335, 37, 11, 300],⟨areaIndex (1,5,9),true,(276093/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[318, 36, 11, 46, 316, 2, 284],⟨areaIndex (2,3,7),true,(6409/62500)⟩⟩, .regular ⟨.polynomial 52,[357, 321, 331, 18, 31, 7, 239],⟨areaIndex (0,4,7),true,(19807/200000)⟩⟩,
   .regular ⟨.polynomial 19,[310, 11, 322, 20, 8, 307, 21],⟨areaIndex (2,4,7),true,(151173/1000000)⟩⟩, .regular ⟨.polynomial 20,[327, 38, 10, 323, 339, 315, 286],⟨areaIndex (1,2,3),true,(65013/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(65013/500000)⟩, ⟨areaIndex (2,4,7),true,(151173/1000000)⟩, ⟨areaIndex (0,4,7),true,(19807/200000)⟩,
   ⟨areaIndex (2,3,7),true,(6409/62500)⟩, ⟨areaIndex (1,5,9),true,(276093/1000000)⟩, ⟨areaIndex (1,5,7),true,(3539/20000)⟩,
   ⟨areaIndex (2,5,7),true,(57713/500000)⟩, ⟨areaIndex (1,5,8),true,(141201/1000000)⟩, ⟨areaIndex (0,5,8),true,(6017/40000)⟩,
   ⟨areaIndex (4,8,9),true,(155069/1000000)⟩, ⟨areaIndex (2,4,8),true,(29099/200000)⟩, ⟨areaIndex (1,3,9),true,(134353/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 21,[22, 324, 13, 312, 12, 310, 291],⟨areaIndex (7,8,9),true,(97073/1000000)⟩⟩, .regular ⟨.polynomial 22,[347, 9, 315],⟨areaIndex (0,4,5),true,(13457/40000)⟩⟩,
   .regular ⟨.polynomial 23,[28, 336, 3],⟨areaIndex (1,2,4),true,(403963/1000000)⟩⟩, .regular ⟨.polynomial 24,[336, 10, 317],⟨areaIndex (1,4,5),true,(327201/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 328, 314],⟨areaIndex (2,5,8),true,(150713/500000)⟩⟩, .regular ⟨.polynomial 28,[315, 314, 4],⟨areaIndex (5,8,9),true,(283073/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(13457/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[309, 42, 9, 357, 363, 18, 23],⟨areaIndex (1,7,9),true,(7123/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[309, 327, 45, 358, 361, 336, 21],⟨areaIndex (2,7,9),true,(19063/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[309, 323, 17, 355, 43, 343, 14],⟨areaIndex (1,7,8),true,(104177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[310, 324, 18, 356, 3, 301],⟨areaIndex (2,5,8),false,(629923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[308, 12, 345, 37, 370, 4, 9],⟨areaIndex (0,5,7),true,(17231/100000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(17231/100000)⟩, ⟨areaIndex (2,5,8),false,(629923/1000000)⟩, ⟨areaIndex (1,7,8),true,(104177/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(19063/200000)⟩, ⟨areaIndex (1,7,9),true,(7123/50000)⟩, ⟨areaIndex (0,2,5),true,(13457/40000)⟩,
   ⟨areaIndex (5,8,9),true,(283073/1000000)⟩, ⟨areaIndex (2,5,8),true,(150713/500000)⟩, ⟨areaIndex (1,4,5),true,(327201/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(403963/1000000)⟩, ⟨areaIndex (0,4,5),true,(13457/40000)⟩, ⟨areaIndex (7,8,9),true,(97073/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[309, 13, 346, 38, 45, 33, 358],⟨areaIndex (0,7,8),true,(136949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[255, 337, 3, 39, 31, 343, 334],⟨areaIndex (3,4,7),true,(63093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[268, 333, 20, 17, 376, 375, 373],⟨areaIndex (0,1,7),true,(10231/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[306, 329, 10, 25, 377, 375, 374],⟨areaIndex (0,1,8),true,(113283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[307, 330, 11, 26, 9, 14],⟨areaIndex (0,5,8),true,(150519/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[6, 327, 341, 23, 345, 32, 46],⟨areaIndex (3,7,9),true,(67593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[7, 328, 342, 24, 30, 40, 27],⟨areaIndex (4,7,9),true,(203827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[44, 329, 331, 333, 339, 34, 1],⟨areaIndex (3,8,9),true,(69767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[45, 330, 332, 334, 42, 1],⟨areaIndex (4,8,9),true,(3877/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[309, 330, 2, 336, 375, 14, 374],⟨areaIndex (0,2,7),true,(7877/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[310, 331, 3, 337, 19, 36, 362],⟨areaIndex (1,2,7),true,(160227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[311, 332, 4, 338, 311],⟨areaIndex (4,5,7),false,(108017/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(108017/200000)⟩, ⟨areaIndex (1,2,7),true,(160227/1000000)⟩, ⟨areaIndex (0,2,7),true,(7877/40000)⟩,
   ⟨areaIndex (4,8,9),true,(3877/25000)⟩, ⟨areaIndex (3,8,9),true,(69767/500000)⟩, ⟨areaIndex (4,7,9),true,(203827/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(67593/500000)⟩, ⟨areaIndex (0,5,8),true,(150519/1000000)⟩, ⟨areaIndex (0,1,8),true,(113283/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(10231/100000)⟩, ⟨areaIndex (3,4,7),true,(63093/500000)⟩, ⟨areaIndex (0,7,8),true,(136949/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[312, 18, 3, 338, 20, 28],⟨areaIndex (1,5,8),true,(141351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[313, 19, 4, 339, 313],⟨areaIndex (5,8,9),false,(18401/31250)⟩⟩,
   .regular ⟨.polynomial 0,[338, 25],⟨areaIndex (4,5,9),true,(696923/1000000)⟩⟩, .regular ⟨.polynomial 34,[5, 14, 351],⟨areaIndex (0,2,8),true,(213437/500000)⟩⟩,
   .regular ⟨.polynomial 1,[374, 11, 342],⟨areaIndex (0,4,5),true,(336519/1000000)⟩⟩, .regular ⟨.polynomial 36,[6, 363, 30],⟨areaIndex (1,2,4),true,(1011/2500)⟩⟩,
   .regular ⟨.polynomial 37,[367, 364, 16],⟨areaIndex (1,3,4),true,(156093/500000)⟩⟩, .regular ⟨.polynomial 38,[364, 6, 345],⟨areaIndex (1,4,5),true,(327351/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[366, 24, 13],⟨areaIndex (1,4,9),true,(439287/1000000)⟩⟩, .regular ⟨.polynomial 40,[352, 15, 342],⟨areaIndex (3,5,9),true,(160593/500000)⟩⟩,
   .regular ⟨.polynomial 6,[396, 361, 27, 4, 339],⟨areaIndex (1,2,5),true,(113769/500000)⟩⟩, .regular ⟨.polynomial 7,[0, 47, 375, 362, 332],⟨areaIndex (2,5,9),true,(28743/250000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(28743/250000)⟩, ⟨areaIndex (1,2,5),true,(113769/500000)⟩, ⟨areaIndex (3,5,9),true,(160593/500000)⟩,
   ⟨areaIndex (1,4,9),true,(439287/1000000)⟩, ⟨areaIndex (1,4,5),true,(327351/1000000)⟩, ⟨areaIndex (1,3,4),true,(156093/500000)⟩,
   ⟨areaIndex (1,2,4),true,(1011/2500)⟩, ⟨areaIndex (0,4,5),true,(336519/1000000)⟩, ⟨areaIndex (0,2,8),true,(213437/500000)⟩,
   ⟨areaIndex (4,5,9),true,(696923/1000000)⟩, ⟨areaIndex (5,8,9),false,(18401/31250)⟩, ⟨areaIndex (1,5,8),true,(141351/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 41,[366, 0, 364, 363, 290],⟨areaIndex (2,4,9),true,(108401/1000000)⟩⟩, .regular ⟨.polynomial 43,[37, 357, 6, 365, 290],⟨areaIndex (1,3,9),true,(134397/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[365, 350, 39, 352, 14],⟨areaIndex (2,4,8),true,(72767/500000)⟩⟩, .regular ⟨.polynomial 44,[353, 20, 12, 351, 15],⟨areaIndex (4,8,9),true,(4847/31250)⟩⟩,
   .regular ⟨.polynomial 45,[33, 354, 11, 35, 331],⟨areaIndex (0,5,8),true,(150551/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 35, 45, 355, 329],⟨areaIndex (1,5,8),true,(141401/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[369, 351, 6, 357, 330],⟨areaIndex (2,5,7),true,(115447/1000000)⟩⟩, .regular ⟨.polynomial 50,[370, 28, 14, 20, 36, 377, 348],⟨areaIndex (1,5,7),true,(177193/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[371, 400, 15, 384, 37, 11, 349],⟨areaIndex (1,5,9),true,(276351/1000000)⟩⟩, .regular ⟨.polynomial 57,[367, 36, 11, 46, 365, 2, 333],⟨areaIndex (2,3,7),true,(5131/50000)⟩⟩,
   .regular ⟨.polynomial 52,[406, 370, 380, 18, 31, 7, 288],⟨areaIndex (0,4,7),true,(19813/200000)⟩⟩, .regular ⟨.polynomial 19,[359, 11, 371, 20, 8, 356, 21],⟨areaIndex (2,4,7),true,(9451/62500)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(9451/62500)⟩, ⟨areaIndex (0,4,7),true,(19813/200000)⟩, ⟨areaIndex (2,3,7),true,(5131/50000)⟩,
   ⟨areaIndex (1,5,9),true,(276351/1000000)⟩, ⟨areaIndex (1,5,7),true,(177193/1000000)⟩, ⟨areaIndex (2,5,7),true,(115447/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141401/1000000)⟩, ⟨areaIndex (0,5,8),true,(150551/1000000)⟩, ⟨areaIndex (4,8,9),true,(4847/31250)⟩,
   ⟨areaIndex (2,4,8),true,(72767/500000)⟩, ⟨areaIndex (1,3,9),true,(134397/1000000)⟩, ⟨areaIndex (2,4,9),true,(108401/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[376, 38, 10, 372, 388, 364, 335],⟨areaIndex (1,2,3),true,(130077/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 373, 13, 361, 12, 359, 340],⟨areaIndex (7,8,9),true,(24271/250000)⟩⟩,
   .regular ⟨.polynomial 22,[396, 9, 364],⟨areaIndex (0,4,5),true,(336551/1000000)⟩⟩, .regular ⟨.polynomial 23,[28, 385, 3],⟨areaIndex (1,2,4),true,(404443/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[385, 10, 366],⟨areaIndex (1,4,5),true,(327401/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 377, 363],⟨areaIndex (2,5,8),true,(301447/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[364, 363, 4],⟨areaIndex (5,8,9),true,(70771/250000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(336551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[358, 42, 9, 406, 412, 18, 23],⟨areaIndex (1,7,9),true,(71243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[358, 376, 45, 407, 410, 385, 21],⟨areaIndex (2,7,9),true,(95321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[358, 372, 17, 404, 43, 392, 14],⟨areaIndex (1,7,8),true,(104207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[359, 373, 18, 405, 3, 350],⟨areaIndex (2,5,8),false,(157477/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(157477/250000)⟩, ⟨areaIndex (1,7,8),true,(104207/1000000)⟩, ⟨areaIndex (2,7,9),true,(95321/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(71243/500000)⟩, ⟨areaIndex (0,2,5),true,(336551/1000000)⟩, ⟨areaIndex (5,8,9),true,(70771/250000)⟩,
   ⟨areaIndex (2,5,8),true,(301447/1000000)⟩, ⟨areaIndex (1,4,5),true,(327401/1000000)⟩, ⟨areaIndex (1,2,4),true,(404443/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(336551/1000000)⟩, ⟨areaIndex (7,8,9),true,(24271/250000)⟩, ⟨areaIndex (1,2,3),true,(130077/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[357, 12, 394, 37, 44, 32, 406],⟨areaIndex (0,7,8),true,(34243/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[303, 385, 2, 38, 30, 391, 382],⟨areaIndex (3,4,7),true,(126187/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[316, 381, 19, 16, 424, 423, 421],⟨areaIndex (0,1,7),true,(12789/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[354, 377, 9, 24, 425, 423, 422],⟨areaIndex (0,1,8),true,(22657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[355, 378, 10, 25, 8, 13],⟨areaIndex (0,5,8),true,(18823/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 375, 389, 22, 393, 31, 45],⟨areaIndex (3,7,9),true,(67609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 376, 390, 23, 29, 39, 26],⟨areaIndex (4,7,9),true,(4077/20000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[43, 377, 379, 381, 387, 33, 1],⟨areaIndex (3,8,9),true,(69781/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[44, 378, 380, 382, 41, 1],⟨areaIndex (4,8,9),true,(38777/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[357, 378, 2, 384, 423, 13, 422],⟨areaIndex (0,2,7),true,(98481/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[358, 379, 3, 385, 18, 35, 410],⟨areaIndex (1,2,7),true,(80189/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[359, 380, 4, 386, 359],⟨areaIndex (4,5,7),false,(270031/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(270031/500000)⟩, ⟨areaIndex (1,2,7),true,(80189/500000)⟩, ⟨areaIndex (0,2,7),true,(98481/500000)⟩,
   ⟨areaIndex (4,8,9),true,(38777/250000)⟩, ⟨areaIndex (3,8,9),true,(69781/500000)⟩, ⟨areaIndex (4,7,9),true,(4077/20000)⟩,
   ⟨areaIndex (3,7,9),true,(67609/500000)⟩, ⟨areaIndex (0,5,8),true,(18823/125000)⟩, ⟨areaIndex (0,1,8),true,(22657/200000)⟩,
   ⟨areaIndex (0,1,7),true,(12789/125000)⟩, ⟨areaIndex (3,4,7),true,(126187/1000000)⟩, ⟨areaIndex (0,7,8),true,(34243/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[360, 17, 3, 386, 19, 27],⟨areaIndex (1,5,8),true,(141451/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[361, 18, 4, 387, 361],⟨areaIndex (5,8,9),false,(147201/250000)⟩⟩,
   .regular ⟨.polynomial 0,[386, 24],⟨areaIndex (4,5,9),true,(348467/500000)⟩⟩, .regular ⟨.polynomial 34,[5, 14, 399],⟨areaIndex (0,2,8),true,(213467/500000)⟩⟩,
   .regular ⟨.polynomial 1,[422, 11, 390],⟨areaIndex (0,4,5),true,(42073/125000)⟩⟩, .regular ⟨.polynomial 36,[6, 411, 29],⟨areaIndex (1,2,4),true,(202297/500000)⟩⟩,
   .regular ⟨.polynomial 37,[415, 412, 16],⟨areaIndex (1,3,4),true,(312187/1000000)⟩⟩, .regular ⟨.polynomial 38,[412, 6, 393],⟨areaIndex (1,4,5),true,(327451/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[414, 23, 13],⟨areaIndex (1,4,9),true,(54917/125000)⟩⟩, .regular ⟨.polynomial 40,[400, 15, 390],⟨areaIndex (3,5,9),true,(160609/500000)⟩⟩,
   .regular ⟨.polynomial 6,[444, 409, 26, 4, 387],⟨areaIndex (1,2,5),true,(227669/1000000)⟩⟩, .regular ⟨.polynomial 7,[0, 46, 423, 410, 380],⟨areaIndex (2,5,9),true,(114993/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(114993/1000000)⟩, ⟨areaIndex (1,2,5),true,(227669/1000000)⟩, ⟨areaIndex (3,5,9),true,(160609/500000)⟩,
   ⟨areaIndex (1,4,9),true,(54917/125000)⟩, ⟨areaIndex (1,4,5),true,(327451/1000000)⟩, ⟨areaIndex (1,3,4),true,(312187/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(202297/500000)⟩, ⟨areaIndex (0,4,5),true,(42073/125000)⟩, ⟨areaIndex (0,2,8),true,(213467/500000)⟩,
   ⟨areaIndex (4,5,9),true,(348467/500000)⟩, ⟨areaIndex (5,8,9),false,(147201/250000)⟩, ⟨areaIndex (1,5,8),true,(141451/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 41,[414, 0, 412, 411, 338],⟨areaIndex (2,4,9),true,(27101/250000)⟩⟩, .regular ⟨.polynomial 43,[36, 405, 6, 413, 338],⟨areaIndex (1,3,9),true,(134413/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[413, 398, 38, 400, 14],⟨areaIndex (2,4,8),true,(36387/250000)⟩⟩, .regular ⟨.polynomial 44,[401, 20, 12, 399, 15],⟨areaIndex (4,8,9),true,(155117/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[32, 402, 11, 34, 379],⟨areaIndex (0,5,8),true,(30119/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 34, 44, 403, 377],⟨areaIndex (1,5,8),true,(35367/250000)⟩⟩,
   .regular ⟨.polynomial 13,[417, 399, 6, 405, 378],⟨areaIndex (2,5,7),true,(57727/500000)⟩⟩, .regular ⟨.polynomial 50,[418, 28, 14, 20, 35, 425, 396],⟨areaIndex (1,5,7),true,(88639/500000)⟩⟩,
   .regular ⟨.polynomial 51,[419, 448, 15, 432, 36, 11, 397],⟨areaIndex (1,5,9),true,(6911/25000)⟩⟩, .regular ⟨.polynomial 57,[415, 35, 11, 45, 413, 2, 381],⟨areaIndex (2,3,7),true,(20529/200000)⟩⟩,
   .regular ⟨.polynomial 52,[454, 418, 428, 18, 31, 7, 336],⟨areaIndex (0,4,7),true,(24769/250000)⟩⟩, .regular ⟨.polynomial 19,[407, 11, 419, 20, 8, 404, 21],⟨areaIndex (2,4,7),true,(15123/100000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(15123/100000)⟩, ⟨areaIndex (0,4,7),true,(24769/250000)⟩, ⟨areaIndex (2,3,7),true,(20529/200000)⟩,
   ⟨areaIndex (1,5,9),true,(6911/25000)⟩, ⟨areaIndex (1,5,7),true,(88639/500000)⟩, ⟨areaIndex (2,5,7),true,(57727/500000)⟩,
   ⟨areaIndex (1,5,8),true,(35367/250000)⟩, ⟨areaIndex (0,5,8),true,(30119/200000)⟩, ⟨areaIndex (4,8,9),true,(155117/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(36387/250000)⟩, ⟨areaIndex (1,3,9),true,(134413/1000000)⟩, ⟨areaIndex (2,4,9),true,(27101/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 20,[424, 37, 10, 420, 436, 412, 383],⟨areaIndex (1,2,3),true,(26019/200000)⟩⟩, .regular ⟨.polynomial 21,[22, 421, 13, 409, 12, 407, 388],⟨areaIndex (7,8,9),true,(1517/15625)⟩⟩,
   .regular ⟨.polynomial 22,[444, 9, 412],⟨areaIndex (0,4,5),true,(67319/200000)⟩⟩, .regular ⟨.polynomial 23,[28, 433, 3],⟨areaIndex (1,2,4),true,(6322/15625)⟩⟩,
   .regular ⟨.polynomial 24,[433, 10, 414],⟨areaIndex (1,4,5),true,(81867/250000)⟩⟩, .regular ⟨.polynomial 26,[10, 425, 411],⟨areaIndex (2,5,8),true,(150727/500000)⟩⟩,
   .regular ⟨.polynomial 28,[412, 411, 4],⟨areaIndex (5,8,9),true,(17693/62500)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (0,2,5),true,(67319/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[406, 42, 9, 454, 460, 18, 23],⟨areaIndex (1,7,9),true,(28499/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[405, 419, 16, 451, 42, 439, 13],⟨areaIndex (1,7,8),true,(104217/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[406, 420, 17, 452, 2, 397],⟨areaIndex (2,5,8),false,(629903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[404, 11, 441, 36, 466, 3, 8],⟨areaIndex (0,5,7),true,(3451/20000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(3451/20000)⟩, ⟨areaIndex (2,5,8),false,(629903/1000000)⟩, ⟨areaIndex (1,7,8),true,(104217/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(28499/200000)⟩, ⟨areaIndex (0,2,5),true,(67319/200000)⟩, ⟨areaIndex (5,8,9),true,(17693/62500)⟩,
   ⟨areaIndex (2,5,8),true,(150727/500000)⟩, ⟨areaIndex (1,4,5),true,(81867/250000)⟩, ⟨areaIndex (1,2,4),true,(6322/15625)⟩,
   ⟨areaIndex (0,4,5),true,(67319/200000)⟩, ⟨areaIndex (7,8,9),true,(1517/15625)⟩, ⟨areaIndex (1,2,3),true,(26019/200000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[405, 12, 442, 37, 44, 32, 454],⟨areaIndex (0,7,8),true,(6849/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[351, 433, 3, 38, 30, 439, 430],⟨areaIndex (3,4,7),true,(31547/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[364, 429, 19, 16, 472, 471, 469],⟨areaIndex (0,1,7),true,(102313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[402, 425, 9, 24, 7, 12],⟨areaIndex (0,5,8),true,(75303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 422, 436, 21, 440, 30, 44],⟨areaIndex (3,7,9),true,(33807/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 423, 437, 22, 28, 38, 25],⟨areaIndex (4,7,9),true,(203857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[42, 424, 426, 428, 434, 32, 1],⟨areaIndex (3,8,9),true,(139571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, true⟩,[43, 425, 427, 429, 40, 1],⟨areaIndex (4,8,9),true,(77559/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[404, 425, 2, 431, 470, 12, 469],⟨areaIndex (0,2,7),true,(7879/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[405, 426, 3, 432, 17, 34, 457],⟨areaIndex (1,2,7),true,(160429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[406, 427, 4, 433, 406],⟨areaIndex (4,5,7),false,(108011/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[407, 16, 3, 433, 18, 26],⟨areaIndex (1,5,8),true,(28297/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(28297/200000)⟩, ⟨areaIndex (4,5,7),false,(108011/200000)⟩, ⟨areaIndex (1,2,7),true,(160429/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(7879/40000)⟩, ⟨areaIndex (4,8,9),true,(77559/500000)⟩, ⟨areaIndex (3,8,9),true,(139571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(203857/1000000)⟩, ⟨areaIndex (3,7,9),true,(33807/250000)⟩, ⟨areaIndex (0,5,8),true,(75303/500000)⟩,
   ⟨areaIndex (0,1,7),true,(102313/1000000)⟩, ⟨areaIndex (3,4,7),true,(31547/250000)⟩, ⟨areaIndex (0,7,8),true,(6849/50000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,5,9, true⟩,[408, 17, 4, 434, 408],⟨areaIndex (5,8,9),false,(294397/500000)⟩⟩, .regular ⟨.polynomial 0,[433, 23],⟨areaIndex (4,5,9),true,(348469/500000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 13, 446],⟨areaIndex (0,2,8),true,(85391/200000)⟩⟩, .regular ⟨.polynomial 1,[469, 11, 437],⟨areaIndex (0,4,5),true,(168303/500000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 458, 28],⟨areaIndex (1,2,4),true,(404659/1000000)⟩⟩, .regular ⟨.polynomial 37,[462, 459, 15],⟨areaIndex (1,3,4),true,(78047/250000)⟩⟩,
   .regular ⟨.polynomial 38,[459, 6, 440],⟨areaIndex (1,4,5),true,(65497/200000)⟩⟩, .regular ⟨.polynomial 39,[461, 22, 13],⟨areaIndex (1,4,9),true,(54919/125000)⟩⟩,
   .regular ⟨.polynomial 40,[447, 15, 437],⟨areaIndex (3,5,9),true,(80307/250000)⟩⟩, .regular ⟨.polynomial 6,[491, 456, 25, 4, 434],⟨areaIndex (1,2,5),true,(113857/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 45, 470, 457, 427],⟨areaIndex (2,5,9),true,(23/200)⟩⟩, .regular ⟨.polynomial 41,[461, 0, 459, 458, 385],⟨areaIndex (2,4,9),true,(21681/200000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(21681/200000)⟩, ⟨areaIndex (2,5,9),true,(23/200)⟩, ⟨areaIndex (1,2,5),true,(113857/500000)⟩,
   ⟨areaIndex (3,5,9),true,(80307/250000)⟩, ⟨areaIndex (1,4,9),true,(54919/125000)⟩, ⟨areaIndex (1,4,5),true,(65497/200000)⟩,
   ⟨areaIndex (1,3,4),true,(78047/250000)⟩, ⟨areaIndex (1,2,4),true,(404659/1000000)⟩, ⟨areaIndex (0,4,5),true,(168303/500000)⟩,
   ⟨areaIndex (0,2,8),true,(85391/200000)⟩, ⟨areaIndex (4,5,9),true,(348469/500000)⟩, ⟨areaIndex (5,8,9),false,(294397/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 43,[35, 452, 6, 460, 385],⟨areaIndex (1,3,9),true,(134419/1000000)⟩⟩, .regular ⟨.polynomial 56,[460, 445, 37, 447, 14],⟨areaIndex (2,4,8),true,(9097/62500)⟩⟩,
   .regular ⟨.polynomial 44,[448, 20, 12, 446, 15],⟨areaIndex (4,8,9),true,(155121/1000000)⟩⟩, .regular ⟨.polynomial 45,[31, 449, 11, 33, 426],⟨areaIndex (0,5,8),true,(15061/100000)⟩⟩,
   .regular ⟨.polynomial 48,[9, 33, 43, 450, 424],⟨areaIndex (1,5,8),true,(141491/1000000)⟩⟩, .regular ⟨.polynomial 13,[464, 446, 6, 452, 425],⟨areaIndex (2,5,7),true,(1804/15625)⟩⟩,
   .regular ⟨.polynomial 51,[465, 494, 14, 478, 34, 10, 443],⟨areaIndex (1,5,9),true,(27647/100000)⟩⟩, .regular ⟨.polynomial 52,[499, 463, 473, 16, 28, 5, 381],⟨areaIndex (0,4,7),true,(2477/25000)⟩⟩,
   .regular ⟨.polynomial 19,[452, 9, 464, 18, 6, 449, 19],⟨areaIndex (2,4,7),true,(30247/200000)⟩⟩, .regular ⟨.polynomial 21,[19, 465, 10, 453, 9, 451, 432],⟨areaIndex (7,8,9),true,(97089/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[488, 6, 456],⟨areaIndex (0,4,5),true,(33661/100000)⟩⟩, .regular ⟨.polynomial 23,[25, 477, 2],⟨areaIndex (1,2,4),true,(50583/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(50583/125000)⟩, ⟨areaIndex (0,4,5),true,(33661/100000)⟩, ⟨areaIndex (7,8,9),true,(97089/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(30247/200000)⟩, ⟨areaIndex (0,4,7),true,(2477/25000)⟩, ⟨areaIndex (1,5,9),true,(27647/100000)⟩,
   ⟨areaIndex (2,5,7),true,(1804/15625)⟩, ⟨areaIndex (1,5,8),true,(141491/1000000)⟩, ⟨areaIndex (0,5,8),true,(15061/100000)⟩,
   ⟨areaIndex (4,8,9),true,(155121/1000000)⟩, ⟨areaIndex (2,4,8),true,(9097/62500)⟩, ⟨areaIndex (1,3,9),true,(134419/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 24,[477, 7, 458],⟨areaIndex (1,4,5),true,(327491/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 469, 455],⟨areaIndex (2,5,8),true,(18841/62500)⟩⟩,
   .regular ⟨.polynomial 58,[460, 434, 11],⟨areaIndex (5,8,9),false,(588791/1000000)⟩⟩, .regular ⟨.polynomial 28,[457, 456, 5],⟨areaIndex (5,8,9),true,(283089/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (0,2,5),true,(33661/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[451, 39, 9, 499, 505, 16, 21],⟨areaIndex (1,7,9),true,(71249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,2,9, false⟩,[451, 469, 42, 500, 503, 478, 19],⟨areaIndex (2,7,9),true,(23831/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[451, 465, 15, 497, 2, 442],⟨areaIndex (2,5,8),false,(629901/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,0,5, true⟩,[449, 11, 486, 34, 511, 3, 9],⟨areaIndex (0,5,7),true,(172571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[450, 12, 487, 35, 89, 30, 499],⟨areaIndex (0,7,8),true,(68491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[445, 469, 16, 13, 407, 443],⟨areaIndex (3,4,7),false,(207523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,5, true⟩,[446, 469, 9, 21, 6, 12],⟨areaIndex (0,5,8),true,(150613/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(150613/1000000)⟩, ⟨areaIndex (3,4,7),false,(207523/500000)⟩, ⟨areaIndex (0,7,8),true,(68491/500000)⟩,
   ⟨areaIndex (0,5,7),true,(172571/1000000)⟩, ⟨areaIndex (2,5,8),false,(629901/1000000)⟩, ⟨areaIndex (2,7,9),true,(23831/250000)⟩,
   ⟨areaIndex (1,7,9),true,(71249/500000)⟩, ⟨areaIndex (0,2,5),true,(33661/100000)⟩, ⟨areaIndex (5,8,9),true,(283089/1000000)⟩,
   ⟨areaIndex (5,8,9),false,(588791/1000000)⟩, ⟨areaIndex (2,5,8),true,(18841/62500)⟩, ⟨areaIndex (1,4,5),true,(327491/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[4, 466, 480, 18, 484, 27, 41],⟨areaIndex (3,7,9),true,(2113/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[5, 467, 481, 19, 25, 35, 22],⟨areaIndex (4,7,9),true,(10193/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[446, 467, 0, 473, 512, 9, 511],⟨areaIndex (0,2,7),true,(196979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[447, 468, 1, 474, 15, 29, 499],⟨areaIndex (1,2,7),true,(160447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[448, 469, 2, 475, 448],⟨areaIndex (4,5,7),false,(135013/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[449, 13, 26, 475, 16, 22],⟨areaIndex (1,5,8),true,(141497/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[474, 20],⟨areaIndex (4,5,9),true,(696939/1000000)⟩⟩, .regular ⟨.polynomial 0,[451, 21],⟨areaIndex (4,7,8),false,(232973/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5, 10, 488],⟨areaIndex (0,2,8),true,(426961/1000000)⟩⟩, .regular ⟨.polynomial 59,[515, 12, 484],⟨areaIndex (0,3,5),true,(358571/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[512, 10, 480],⟨areaIndex (0,4,5),true,(336613/1000000)⟩⟩, .regular ⟨.polynomial 36,[7, 501, 26],⟨areaIndex (1,2,4),true,(202341/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(202341/500000)⟩, ⟨areaIndex (0,4,5),true,(336613/1000000)⟩, ⟨areaIndex (0,3,5),true,(358571/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(426961/1000000)⟩, ⟨areaIndex (4,7,8),false,(232973/1000000)⟩, ⟨areaIndex (4,5,9),true,(696939/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(141497/1000000)⟩, ⟨areaIndex (4,5,7),false,(135013/250000)⟩, ⟨areaIndex (1,2,7),true,(160447/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(196979/1000000)⟩, ⟨areaIndex (4,7,9),true,(10193/50000)⟩, ⟨areaIndex (3,7,9),true,(2113/15625)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 38,[501, 6, 482],⟨areaIndex (1,4,5),true,(327497/1000000)⟩⟩, .regular ⟨.polynomial 39,[503, 19, 11],⟨areaIndex (1,4,9),true,(219679/500000)⟩⟩,
   .regular ⟨.polynomial 40,[489, 13, 479],⟨areaIndex (3,5,9),true,(20077/62500)⟩⟩, .regular ⟨.polynomial 6,[533, 498, 22, 3, 476],⟨areaIndex (1,2,5),true,(22773/100000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 40, 512, 499, 469],⟨areaIndex (2,5,9),true,(115003/1000000)⟩⟩, .regular ⟨.polynomial 41,[503, 0, 501, 500, 427],⟨areaIndex (2,4,9),true,(54203/500000)⟩⟩,
   .regular ⟨.polynomial 56,[501, 486, 33, 488, 13],⟨areaIndex (2,4,8),true,(72777/500000)⟩⟩, .regular ⟨.polynomial 44,[489, 17, 12, 487, 14],⟨areaIndex (4,8,9),true,(77561/500000)⟩⟩,
   .regular ⟨.polynomial 45,[27, 490, 9, 30, 467],⟨areaIndex (0,5,8),true,(30123/200000)⟩⟩, .regular ⟨.polynomial 48,[8, 29, 38, 491, 465],⟨areaIndex (1,5,8),true,(141499/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[505, 487, 5, 493, 466],⟨areaIndex (2,5,7),true,(115457/1000000)⟩⟩, .regular ⟨.polynomial 50,[506, 68, 12, 19, 30, 513, 484],⟨areaIndex (1,5,7),true,(44329/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(44329/250000)⟩, ⟨areaIndex (2,5,7),true,(115457/1000000)⟩, ⟨areaIndex (1,5,8),true,(141499/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(30123/200000)⟩, ⟨areaIndex (4,8,9),true,(77561/500000)⟩, ⟨areaIndex (2,4,8),true,(72777/500000)⟩,
   ⟨areaIndex (2,4,9),true,(54203/500000)⟩, ⟨areaIndex (2,5,9),true,(115003/1000000)⟩, ⟨areaIndex (1,2,5),true,(22773/100000)⟩,
   ⟨areaIndex (3,5,9),true,(20077/62500)⟩, ⟨areaIndex (1,4,9),true,(219679/500000)⟩, ⟨areaIndex (1,4,5),true,(327497/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 51,[507, 536, 13, 520, 31, 10, 485],⟨areaIndex (1,5,9),true,(276481/1000000)⟩⟩, .regular ⟨.polynomial 57,[503, 30, 10, 40, 501, 2, 469],⟨areaIndex (2,3,7),true,(1604/15625)⟩⟩,
   .regular ⟨.polynomial 52,[542, 506, 516, 17, 71, 7, 424],⟨areaIndex (0,4,7),true,(99081/1000000)⟩⟩, .regular ⟨.polynomial 60,[437, 482, 17, 9, 34, 503, 20],⟨areaIndex (0,2,3),false,(809831/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[496, 11, 508, 21, 9, 493, 37],⟨areaIndex (2,4,7),true,(151237/1000000)⟩⟩, .regular ⟨.polynomial 21,[22, 509, 12, 497, 11, 495, 476],⟨areaIndex (7,8,9),true,(9709/100000)⟩⟩,
   .regular ⟨.polynomial 54,[540, 495, 19, 35, 37, 28, 477],⟨areaIndex (0,7,9),true,(6657/40000)⟩⟩, .regular ⟨.polynomial 61,[537, 4, 77],⟨areaIndex (0,3,4),true,(318269/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[534, 11, 502],⟨areaIndex (0,4,5),true,(67323/200000)⟩⟩, .regular ⟨.polynomial 62,[35, 2, 3],⟨areaIndex (0,8,9),true,(400497/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[30, 524, 5],⟨areaIndex (1,2,4),true,(101171/250000)⟩⟩, .regular ⟨.polynomial 24,[524, 13, 505],⟨areaIndex (1,4,5),true,(327499/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(327499/1000000)⟩, ⟨areaIndex (1,2,4),true,(101171/250000)⟩, ⟨areaIndex (0,8,9),true,(400497/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(67323/200000)⟩, ⟨areaIndex (0,3,4),true,(318269/1000000)⟩, ⟨areaIndex (0,7,9),true,(6657/40000)⟩,
   ⟨areaIndex (7,8,9),true,(9709/100000)⟩, ⟨areaIndex (2,4,7),true,(151237/1000000)⟩, ⟨areaIndex (0,2,3),false,(809831/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(99081/1000000)⟩, ⟨areaIndex (2,3,7),true,(1604/15625)⟩, ⟨areaIndex (1,5,9),true,(276481/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 26,[13, 516, 502],⟨areaIndex (2,5,8),true,(301457/1000000)⟩⟩, .regular ⟨.polynomial 58,[507, 481, 17],⟨areaIndex (5,8,9),false,(58879/100000)⟩⟩,
   .regular ⟨.polynomial 28,[504, 503, 8],⟨areaIndex (5,8,9),true,(28309/100000)⟩⟩, .regular ⟨.polynomial 31,[6],⟨areaIndex (0,2,5),true,(67323/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,1,8, false⟩,[444, 520, 42, 37, 132, 438],⟨areaIndex (1,7,8),false,(416547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[497, 511, 20, 543, 86, 531, 17],⟨areaIndex (1,7,8),true,(52111/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,2,5, false⟩,[498, 512, 21, 544, 2, 489],⟨areaIndex (2,5,8),false,(6299/10000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,0,8, true⟩,[496, 14, 533, 39, 135, 34, 545],⟨areaIndex (0,7,8),true,(136983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[1, 510, 524, 21, 26, 37, 24],⟨areaIndex (4,7,9),true,(203861/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,9, false⟩,[40, 511, 513, 515, 27, 28, 50],⟨areaIndex (2,8,9),true,(20193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,1,2, false⟩,[490, 511, 1, 517, 11, 30, 542],⟨areaIndex (1,2,7),true,(160453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[491, 8, 27, 517, 11, 22],⟨areaIndex (1,5,8),true,(141501/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(141501/1000000)⟩, ⟨areaIndex (1,2,7),true,(160453/1000000)⟩, ⟨areaIndex (2,8,9),true,(20193/200000)⟩,
   ⟨areaIndex (4,7,9),true,(203861/1000000)⟩, ⟨areaIndex (0,7,8),true,(136983/1000000)⟩, ⟨areaIndex (2,5,8),false,(6299/10000)⟩,
   ⟨areaIndex (1,7,8),true,(52111/500000)⟩, ⟨areaIndex (1,7,8),false,(416547/1000000)⟩, ⟨areaIndex (0,2,5),true,(67323/200000)⟩,
   ⟨areaIndex (5,8,9),true,(28309/100000)⟩, ⟨areaIndex (5,8,9),false,(58879/100000)⟩, ⟨areaIndex (2,5,8),true,(301457/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[492, 9, 28, 518, 492],⟨areaIndex (4,8,9),false,(230411/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(230411/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(152324224123/1000000000000)⟩, ⟨areaIndex (0,1,4),false,(94114551573/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(102313/1000000)⟩, ⟨areaIndex (0,2,3),true,(33293674629/125000000000)⟩,
   ⟨areaIndex (0,2,3),false,(809831/1000000)⟩, ⟨areaIndex (0,2,8),true,(426961/1000000)⟩, ⟨areaIndex (0,2,8),false,(763247/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(318269/1000000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,5,8),false,(589909/1000000)⟩, ⟨areaIndex (0,7,8),true,(136983/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(400497/1000000)⟩, ⟨areaIndex (0,8,9),false,(154929/200000)⟩, ⟨areaIndex (1,2,4),true,(101171/250000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,7),true,(160453/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(327499/1000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(219679/500000)⟩, ⟨areaIndex (1,5,8),true,(141501/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(276481/1000000)⟩, ⟨areaIndex (1,5,9),false,(48521728591/50000000000)⟩, ⟨areaIndex (1,7,8),true,(52111/500000)⟩,
   ⟨areaIndex (1,7,8),false,(416547/1000000)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (2,3,7),true,(1604/15625)⟩, ⟨areaIndex (2,3,7),false,(403523/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(72777/500000)⟩,
   ⟨areaIndex (2,4,9),true,(54203/500000)⟩, ⟨areaIndex (2,4,9),false,(126321/250000)⟩, ⟨areaIndex (2,5,7),true,(115457/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(301457/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(23831/250000)⟩,
   ⟨areaIndex (2,8,9),true,(20193/200000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,5),false,(115175012637/200000000000)⟩,
   ⟨areaIndex (3,4,7),true,(31547/250000)⟩, ⟨areaIndex (3,4,7),false,(207523/500000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(696939/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(836911776039/1000000000000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),false,(232973/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(203861/1000000)⟩, ⟨areaIndex (4,7,9),false,(29057/62500)⟩, ⟨areaIndex (4,8,9),true,(77561/500000)⟩,
   ⟨areaIndex (4,8,9),false,(230411/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(28309/100000)⟩, ⟨areaIndex (5,8,9),false,(58879/100000)⟩, ⟨areaIndex (7,8,9),true,(9709/100000)⟩]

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
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hsub : exported.all (state41.contains) = true := by decide +kernel
  intro e he
  exact hb42 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpmmmStage0
