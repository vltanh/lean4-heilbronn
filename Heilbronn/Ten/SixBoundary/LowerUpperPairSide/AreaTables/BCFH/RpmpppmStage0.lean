module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_FH/rpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(153/500)), ((21139/200000),(90317/200000)), ((347/500),(881577/1000000)), ((140319/250000),(907/1000)), ((347/500),(881577/1000000)), ((813863/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((71093/250000),(6337/10000)), ((338381/1000000),(159953/250000)), ((147643/500000),(27539/50000)), ((144527/250000),(879539/1000000)), ((418487/500000),(1)), ((119863/1000000),(603079/1000000))]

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
   Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) true, Bracket.fact (3,5,8) true,
   Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,7) true, Bracket.fact (0,8,9) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(11197933/25000000)⟩, ⟨areaIndex (4,5,9),false,(398975719/500000000)⟩, ⟨areaIndex (3,5,9),false,(401149209/500000000)⟩,
   ⟨areaIndex (2,5,8),false,(31634869637/62500000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,9),false,(120431961/500000000)⟩,
   ⟨areaIndex (2,3,5),false,(467729/500000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,9),false,(140788110957/200000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩,
   ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,3,9),false,(787137/1000000)⟩, ⟨areaIndex (0,3,5),false,(880137/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(5747898689/7812500000)⟩, ⟨areaIndex (0,2,5),false,(775908536049/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(347/500)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(183891090281/500000000000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,5),true,(139959699921/200000000000)⟩,
   ⟨areaIndex (1,3,4),true,(4950383/31250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,4),true,(48483/200000)⟩, ⟨areaIndex (1,2,3),true,(6803086077/50000000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(212534063281/500000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(93/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(347/500)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,5),true,(176228461/500000000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(213101811/500000000)⟩,
   ⟨areaIndex (0,1,9),true,(50161107281/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(33303629407/200000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (11197933/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (398975719/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401149209/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (31634869637/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (120431961/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (467729/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (5747898689/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (183891090281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (139959699921/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (4950383/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (48483/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true true
      [((-1),[2, 3]), ((1),[1, 3])] (6803086077/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,9) false true
      [((-1),[5, 12]), ((1),[0, 12])] (212534063281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (176228461/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (347/500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (213101811/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (50161107281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (33303629407/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (0,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (1,4,5) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,5,8) 7

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .fan (3,5,9) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,0,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,3,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,0,3,8,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨8,3,4,5,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .plucker ⟨9,4,5,7,8⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 0 2 4 5 7 9

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 1 2 7 8

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 1 5 7 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 4 2 3 5 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 4 2 3 5 9

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 4 2 5 7 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 0 4 3 5 8 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 0 7 2 3 5 9

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .six 0 7 3 5 8 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 1 4 2 3 5 8

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .six 1 4 2 3 5 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 1 4 3 5 8 9

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .six 1 7 2 4 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 1 7 3 5 8 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 7 1 4 5 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 2 8 0 3 4 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 2 8 4 5 7 9

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 7 0 2 4 9

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 5 7 1 2 3 9

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .six 5 9 0 1 4 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 5 9 0 2 4 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 5 9 1 3 4 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .six 7 8 0 1 2 5

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 7 8 1 2 3 9

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 7 8 2 4 5 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 7 8 3 4 5 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 7 9 0 2 4 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (0,1,4,7)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .affine (0,3,4,7)

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (0,3,7,8)

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .affine (0,4,5,8)

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,7,8)

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (1,3,7,8)

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (1,4,5,8)

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .affine (2,3,5,9)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,5,7,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (3,5,7,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (4,5,7,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (5,7,8,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def terms59 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause59 : Clause := [(terms59.index facts).getD []]

theorem clause59_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause59).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms59 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms59,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms60 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause60 : Clause := [(terms60.index facts).getD []]

theorem clause60_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause60).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms60 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms60,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms61 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((1),[(3,7,8)]), ((1),[(7,8,9)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 9 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (0,1,4) 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (0,3,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (0,4,5) 8

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .fan (1,2,8) 7

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (1,4,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨2,0,1,5,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨5,3,4,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,1,2,4,5⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .plucker ⟨9,0,2,3,5⟩

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .six 0 4 2 5 7 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .six 1 7 2 3 5 8

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 1 7 2 3 5 9

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 1 7 3 4 8 9

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 1 8 0 3 5 7

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .six 1 8 2 3 5 9

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 2 7 0 3 5 8

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 3 5 1 4 8 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 5 9 0 4 7 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 5 9 1 3 4 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,2,4,7)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (1,3,5,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (1,4,7,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (2,3,5,8)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (4,5,7,9)

def clause89 : Clause := [(relation89.index facts false).getD []]

def terms90 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,5)]), ((-1),[(0,7,8)]), ((-1),[(5,7,8)])]

def clause90 : Clause := [(terms90.index facts).getD []]

theorem clause90_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause90).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms90 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms90,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation91 : Relation := .fan (0,4,9) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .fan (1,3,5) 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause93 : Clause := [(relation93.index facts true).getD []]

def relation94 : Relation := .plucker ⟨8,2,3,4,5⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨8,2,4,5,7⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 1 7 2 3 4 8

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 2 5 0 4 7 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 2 8 1 5 7 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (2,4,5,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (2,4,5) 8

def clause100 : Clause := [(relation100.index facts true).getD []]

def relation101 : Relation := .fan (4,5,9) 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause102 : Clause := [(relation102.index facts true).getD []]

def relation103 : Relation := .plucker ⟨7,1,2,4,8⟩

def clause103 : Clause := [(relation103.index facts true).getD []]

def relation104 : Relation := .plucker ⟨7,2,4,5,8⟩

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause105 : Clause := [(relation105.index facts false).getD []]

def relation106 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .plucker ⟨8,1,4,5,7⟩

def clause107 : Clause := [(relation107.index facts false).getD []]

def relation108 : Relation := .six 4 5 1 2 7 8

def clause108 : Clause := [(relation108.index facts false).getD []]

def relation109 : Relation := .six 7 9 1 2 5 8

def clause109 : Clause := [(relation109.index facts false).getD []]

def relation110 : Relation := .affine (1,4,7,8)

def clause110 : Clause := [(relation110.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   clause59_holds S hs,
   clause60_holds S hs,
   clause61_holds S hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   clause90_holds S hs,
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[1, 22],⟨areaIndex (7,8,9),false,(99051/500000)⟩⟩, .regular ⟨.polynomial 1,[15, 58, 30],⟨areaIndex (0,5,7),false,(508137/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 46, 26],⟨areaIndex (1,5,8),false,(509577/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 39, 31],⟨areaIndex (2,3,8),false,(281729/500000)⟩⟩,
   .regular ⟨.polynomial 4,[7, 39, 25],⟨areaIndex (2,5,7),false,(160079/500000)⟩⟩, .regular ⟨.polynomial 5,[7, 33, 24],⟨areaIndex (3,8,9),false,(430299/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[73, 43, 67, 55, 16],⟨areaIndex (0,2,9),true,(23583/250000)⟩⟩, .regular ⟨.polynomial 7,[73, 36, 64, 54, 21],⟨areaIndex (1,3,7),true,(12673/100000)⟩⟩,
   .regular ⟨.polynomial 8,[70, 35, 66, 47, 14],⟨areaIndex (0,3,9),true,(96297/250000)⟩⟩, .regular ⟨.polynomial 9,[23, 3, 0, 37, 36],⟨areaIndex (0,3,8),false,(123523/250000)⟩⟩,
   .regular ⟨.polynomial 10,[61, 34, 54, 48, 17],⟨areaIndex (2,4,8),true,(30651/125000)⟩⟩, .regular ⟨.polynomial 11,[62, 34, 57, 48, 15],⟨areaIndex (1,4,9),true,(264047/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(264047/1000000)⟩, ⟨areaIndex (2,4,8),true,(30651/125000)⟩, ⟨areaIndex (0,3,8),false,(123523/250000)⟩,
   ⟨areaIndex (0,3,9),true,(96297/250000)⟩, ⟨areaIndex (1,3,7),true,(12673/100000)⟩, ⟨areaIndex (0,2,9),true,(23583/250000)⟩,
   ⟨areaIndex (3,8,9),false,(430299/1000000)⟩, ⟨areaIndex (2,5,7),false,(160079/500000)⟩, ⟨areaIndex (2,3,8),false,(281729/500000)⟩,
   ⟨areaIndex (1,5,8),false,(509577/1000000)⟩, ⟨areaIndex (0,5,7),false,(508137/1000000)⟩, ⟨areaIndex (7,8,9),false,(99051/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[56, 35, 0, 36, 19],⟨areaIndex (4,8,9),true,(24749/100000)⟩⟩, .regular ⟨.polynomial 13,[71, 33, 67, 42, 15],⟨areaIndex (0,5,7),true,(28533/125000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 33, 68, 42, 16],⟨areaIndex (0,5,8),true,(290611/1000000)⟩⟩, .regular ⟨.polynomial 15,[62, 34, 58, 43, 17],⟨areaIndex (1,5,8),true,(285987/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[47, 35, 44, 3, 10],⟨areaIndex (4,5,8),true,(113789/1000000)⟩⟩, .regular ⟨.polynomial 17,[66, 44, 60, 56, 25],⟨areaIndex (2,5,9),true,(5611/40000)⟩⟩,
   .regular ⟨.polynomial 18,[57, 41, 0, 48, 20],⟨areaIndex (2,4,9),true,(48353/500000)⟩⟩, .regular ⟨.polynomial 19,[42, 37, 6, 39, 19],⟨areaIndex (4,7,9),true,(195479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[45, 13, 40, 81, 0, 80, 21],⟨areaIndex (0,2,7),true,(20021/100000)⟩⟩, .regular ⟨.polynomial 21,[56, 87, 63, 83, 71, 78, 11],⟨areaIndex (1,2,7),true,(164079/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[43, 88, 64, 80, 6, 79, 12],⟨areaIndex (1,5,7),true,(215799/1000000)⟩⟩, .regular ⟨.polynomial 23,[63, 78, 51, 84, 59, 82, 19],⟨areaIndex (0,4,5),true,(367241/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(367241/1000000)⟩, ⟨areaIndex (1,5,7),true,(215799/1000000)⟩, ⟨areaIndex (1,2,7),true,(164079/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(20021/100000)⟩, ⟨areaIndex (4,7,9),true,(195479/1000000)⟩, ⟨areaIndex (2,4,9),true,(48353/500000)⟩,
   ⟨areaIndex (2,5,9),true,(5611/40000)⟩, ⟨areaIndex (4,5,8),true,(113789/1000000)⟩, ⟨areaIndex (1,5,8),true,(285987/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(290611/1000000)⟩, ⟨areaIndex (0,5,7),true,(28533/125000)⟩, ⟨areaIndex (4,8,9),true,(24749/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 85, 6, 83, 63, 0, 30],⟨areaIndex (0,4,9),true,(593213/1000000)⟩⟩, .regular ⟨.polynomial 25,[45, 86, 59, 1, 7, 81, 37],⟨areaIndex (2,5,7),true,(63479/500000)⟩⟩,
   .regular ⟨.polynomial 26,[54, 1, 45, 85, 53, 81, 20],⟨areaIndex (0,4,5),true,(459103/1000000)⟩⟩, .regular ⟨.polynomial 27,[54, 6, 9, 84, 66, 13, 33],⟨areaIndex (0,7,9),true,(185171/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 0, 47, 85, 55, 81, 22],⟨areaIndex (0,5,7),true,(125157/500000)⟩⟩, .regular ⟨.polynomial 28,[23, 27, 57, 1, 48, 86, 56],⟨areaIndex (0,7,8),false,(126429/500000)⟩⟩,
   .regular ⟨.polynomial 29,[70, 74, 58, 81, 66, 78, 37],⟨areaIndex (2,3,8),true,(295343/1000000)⟩⟩, .regular ⟨.polynomial 30,[58, 82, 13, 79, 70, 77, 37],⟨areaIndex (1,4,9),true,(17037/62500)⟩⟩,
   .regular ⟨.polynomial 31,[60, 0, 51, 80, 59, 76, 39],⟨areaIndex (3,8,9),true,(149263/500000)⟩⟩, .regular ⟨.polynomial 32,[56, 11, 15, 78, 14, 10, 37],⟨areaIndex (1,7,9),true,(167637/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[62, 0, 53, 26, 61, 76, 28],⟨areaIndex (1,5,7),true,(134197/500000)⟩⟩, .regular ⟨.polynomial 34,[81, 70, 18, 13, 79, 9, 32],⟨areaIndex (2,4,7),true,(29101/125000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(29101/125000)⟩, ⟨areaIndex (1,5,7),true,(134197/500000)⟩, ⟨areaIndex (1,7,9),true,(167637/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(149263/500000)⟩, ⟨areaIndex (1,4,9),true,(17037/62500)⟩, ⟨areaIndex (2,3,8),true,(295343/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(126429/500000)⟩, ⟨areaIndex (0,5,7),true,(125157/500000)⟩, ⟨areaIndex (0,7,9),true,(185171/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(459103/1000000)⟩, ⟨areaIndex (2,5,7),true,(63479/500000)⟩, ⟨areaIndex (0,4,9),true,(593213/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[95, 71, 92, 5, 93, 25, 51],⟨areaIndex (3,4,7),true,(20719/200000)⟩⟩, .regular ⟨.polynomial 36,[62, 70, 57, 26, 60, 72, 40],⟨areaIndex (4,7,9),true,(22383/100000)⟩⟩,
   .regular ⟨.polynomial 37,[99, 58, 19, 9, 31, 63, 50],⟨areaIndex (2,5,7),true,(65369/500000)⟩⟩, .regular ⟨.polynomial 38,[91, 59, 78, 4, 88, 68, 34],⟨areaIndex (1,3,9),true,(198531/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[105, 60, 85, 94, 96, 83, 41],⟨areaIndex (0,1,7),true,(62461/500000)⟩⟩, .regular ⟨.polynomial 40,[102, 61, 5, 95, 97, 23, 42],⟨areaIndex (0,2,7),true,(177/800)⟩⟩,
   .regular ⟨.polynomial 41,[90, 62, 5, 85, 87, 69, 43],⟨areaIndex (1,3,7),true,(29419/200000)⟩⟩, .regular ⟨.polynomial 42,[110, 64, 103, 85, 107, 78, 13],⟨areaIndex (1,2,5),true,(198041/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[83, 86, 4, 79, 93, 70, 43],⟨areaIndex (1,2,3),true,(4513/25000)⟩⟩, .regular ⟨.polynomial 44,[68, 80, 27, 67, 26, 66, 49],⟨areaIndex (7,8,9),true,(98211/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[78, 0, 73, 68, 76, 67, 47],⟨areaIndex (3,7,8),true,(103169/1000000)⟩⟩, .regular ⟨.polynomial 46,[108, 67, 20, 81, 107, 9, 51],⟨areaIndex (0,7,9),true,(211131/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(211131/1000000)⟩, ⟨areaIndex (3,7,8),true,(103169/1000000)⟩, ⟨areaIndex (7,8,9),true,(98211/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(4513/25000)⟩, ⟨areaIndex (1,2,5),true,(198041/1000000)⟩, ⟨areaIndex (1,3,7),true,(29419/200000)⟩,
   ⟨areaIndex (0,2,7),true,(177/800)⟩, ⟨areaIndex (0,1,7),true,(62461/500000)⟩, ⟨areaIndex (1,3,9),true,(198531/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(65369/500000)⟩, ⟨areaIndex (4,7,9),true,(22383/100000)⟩, ⟨areaIndex (3,4,7),true,(20719/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 47,[7, 104, 93],⟨areaIndex (0,1,4),true,(155461/500000)⟩⟩, .regular ⟨.polynomial 48,[106, 105, 12],⟨areaIndex (0,3,4),true,(57919/200000)⟩⟩,
   .regular ⟨.polynomial 49,[107, 103, 3],⟨areaIndex (0,3,8),true,(289169/1000000)⟩⟩, .regular ⟨.polynomial 50,[106, 36, 34],⟨areaIndex (0,4,5),true,(2487/5000)⟩⟩,
   .regular ⟨.polynomial 51,[30, 94, 87],⟨areaIndex (1,2,8),true,(350079/1000000)⟩⟩, .regular ⟨.polynomial 52,[10, 95, 6],⟨areaIndex (1,3,8),true,(10727/31250)⟩⟩,
   .regular ⟨.polynomial 53,[61, 98, 37],⟨areaIndex (1,5,8),false,(122197/250000)⟩⟩, .regular ⟨.polynomial 54,[61, 60, 82],⟨areaIndex (2,5,9),false,(241161/500000)⟩⟩,
   .regular ⟨.polynomial 55,[17, 91, 77],⟨areaIndex (2,5,8),true,(158369/500000)⟩⟩, .regular ⟨.polynomial 56,[85, 10, 78],⟨areaIndex (3,5,7),true,(289169/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 80, 79],⟨areaIndex (4,5,7),true,(299789/1000000)⟩⟩, .regular ⟨.polynomial 58,[80, 79, 13],⟨areaIndex (5,8,9),true,(284211/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(284211/1000000)⟩, ⟨areaIndex (4,5,7),true,(299789/1000000)⟩, ⟨areaIndex (3,5,7),true,(289169/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(158369/500000)⟩, ⟨areaIndex (2,5,9),false,(241161/500000)⟩, ⟨areaIndex (1,5,8),false,(122197/250000)⟩,
   ⟨areaIndex (1,3,8),true,(10727/31250)⟩, ⟨areaIndex (1,2,8),true,(350079/1000000)⟩, ⟨areaIndex (0,4,5),true,(2487/5000)⟩,
   ⟨areaIndex (0,3,8),true,(289169/1000000)⟩, ⟨areaIndex (0,3,4),true,(57919/200000)⟩, ⟨areaIndex (0,1,4),true,(155461/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 59,[8],⟨areaIndex (0,2,5),true,(2487/5000)⟩⟩, .regular ⟨.polynomial 60,[93],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[77, 97, 115, 20, 12, 103, 93],⟨areaIndex (3,4,7),true,(15133/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[77, 5, 34, 120, 77],⟨areaIndex (0,5,7),false,(31123/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,5, false⟩,[78, 92, 49, 13, 3, 2],⟨areaIndex (2,5,8),false,(460609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[74, 7, 30, 22, 114, 104, 47],⟨areaIndex (2,7,9),true,(50011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[75, 94, 50, 12, 115, 105, 48],⟨areaIndex (2,8,9),true,(27347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[74, 50, 51, 111, 134, 84, 83],⟨areaIndex (0,2,8),false,(722343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[75, 51, 52, 112, 23, 109, 108],⟨areaIndex (2,3,8),true,(61719/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[76, 52, 53, 113, 37, 92],⟨areaIndex (4,8,9),true,(12741/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[77, 53, 54, 114, 113, 71],⟨areaIndex (5,8,9),false,(394951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[75, 12, 32, 35, 138, 22, 135],⟨areaIndex (0,1,7),true,(125317/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125317/1000000)⟩, ⟨areaIndex (5,8,9),false,(394951/1000000)⟩, ⟨areaIndex (4,8,9),true,(12741/50000)⟩,
   ⟨areaIndex (2,3,8),true,(61719/200000)⟩, ⟨areaIndex (0,2,8),false,(722343/1000000)⟩, ⟨areaIndex (2,8,9),true,(27347/250000)⟩,
   ⟨areaIndex (2,7,9),true,(50011/500000)⟩, ⟨areaIndex (2,5,8),false,(460609/1000000)⟩, ⟨areaIndex (0,5,7),false,(31123/62500)⟩,
   ⟨areaIndex (3,4,7),true,(15133/125000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(2487/5000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[7, 93, 107, 33, 7],⟨areaIndex (2,5,7),false,(274609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[8, 94, 108, 34, 112, 100, 40],⟨areaIndex (3,7,9),true,(272681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[9, 95, 109, 35, 55, 97, 4],⟨areaIndex (4,7,9),true,(131091/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[77, 95, 1, 17, 13, 114],⟨areaIndex (2,3,7),false,(220719/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[78, 16, 43, 104, 90, 67],⟨areaIndex (0,3,8),false,(5271/12500)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,5, true⟩,[79, 17, 44, 105, 135, 131],⟨areaIndex (0,5,8),true,(295119/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, true⟩,[80, 18, 45, 106, 135, 14, 30],⟨areaIndex (0,7,8),false,(25803/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[81, 19, 46, 107, 88, 39],⟨areaIndex (1,3,8),false,(31351/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[82, 20, 47, 108, 128, 87, 48],⟨areaIndex (1,4,8),false,(189689/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[83, 21, 48, 109, 19, 120],⟨areaIndex (2,3,8),false,(234891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[84, 22, 49, 110, 123, 86, 63],⟨areaIndex (2,4,8),false,(103483/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[85, 23, 50, 111, 85],⟨areaIndex (3,8,9),false,(6642/15625)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(6642/15625)⟩, ⟨areaIndex (2,4,8),false,(103483/250000)⟩, ⟨areaIndex (2,3,8),false,(234891/500000)⟩,
   ⟨areaIndex (1,4,8),false,(189689/500000)⟩, ⟨areaIndex (1,3,8),false,(31351/62500)⟩, ⟨areaIndex (0,7,8),false,(25803/125000)⟩,
   ⟨areaIndex (0,5,8),true,(295119/1000000)⟩, ⟨areaIndex (0,3,8),false,(5271/12500)⟩, ⟨areaIndex (2,3,7),false,(220719/500000)⟩,
   ⟨areaIndex (4,7,9),true,(131091/500000)⟩, ⟨areaIndex (3,7,9),true,(272681/1000000)⟩, ⟨areaIndex (2,5,7),false,(274609/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[86, 24, 51, 112, 114, 85],⟨areaIndex (4,8,9),false,(4873/12500)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[86, 105, 10, 26, 146, 24, 78],⟨areaIndex (0,2,7),true,(296657/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[87, 106, 11, 27, 90, 67],⟨areaIndex (2,4,7),false,(102823/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[88, 107, 12, 28, 125, 69],⟨areaIndex (2,5,7),true,(26717/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,8,9, false⟩,[89, 108, 13, 29, 18, 17],⟨areaIndex (7,8,9),false,(170839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[90, 29, 19, 72, 40, 153, 152],⟨areaIndex (0,1,8),true,(85831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[19, 44, 110, 111, 46, 37, 139],⟨areaIndex (1,2,7),true,(35931/200000)⟩⟩, .regular ⟨.polynomial 61,[44, 45],⟨areaIndex (3,5,9),true,(70823/100000)⟩⟩,
   .regular ⟨.polynomial 0,[114, 46],⟨areaIndex (4,5,9),true,(698061/1000000)⟩⟩, .regular ⟨.polynomial 62,[21, 149, 138],⟨areaIndex (0,1,4),true,(311317/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[151, 150, 31],⟨areaIndex (0,3,4),true,(38383/125000)⟩⟩, .regular ⟨.polynomial 64,[150, 17, 78],⟨areaIndex (0,4,5),true,(125477/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(125477/250000)⟩, ⟨areaIndex (0,3,4),true,(38383/125000)⟩, ⟨areaIndex (0,1,4),true,(311317/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(698061/1000000)⟩, ⟨areaIndex (3,5,9),true,(70823/100000)⟩, ⟨areaIndex (1,2,7),true,(35931/200000)⟩,
   ⟨areaIndex (0,1,8),true,(85831/500000)⟩, ⟨areaIndex (7,8,9),false,(170839/1000000)⟩, ⟨areaIndex (2,5,7),true,(26717/200000)⟩,
   ⟨areaIndex (2,4,7),false,(102823/250000)⟩, ⟨areaIndex (0,2,7),true,(296657/1000000)⟩, ⟨areaIndex (4,8,9),false,(4873/12500)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[5, 138, 131],⟨areaIndex (1,2,8),true,(73131/200000)⟩⟩, .regular ⟨.polynomial 66,[16, 139, 119],⟨areaIndex (1,4,7),false,(96689/500000)⟩⟩,
   .regular ⟨.polynomial 3,[29, 41, 126],⟨areaIndex (2,3,5),true,(718333/1000000)⟩⟩, .regular ⟨.polynomial 4,[11, 134, 120],⟨areaIndex (2,5,8),true,(63917/200000)⟩⟩,
   .regular ⟨.polynomial 67,[167, 5, 6, 162, 117],⟨areaIndex (0,1,3),true,(182901/1000000)⟩⟩, .regular ⟨.polynomial 6,[168, 82, 162, 150, 111],⟨areaIndex (0,2,9),true,(11847/125000)⟩⟩,
   .regular ⟨.polynomial 68,[169, 2, 41, 5, 34],⟨areaIndex (1,2,5),true,(292933/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 142, 152, 4, 47],⟨areaIndex (1,2,3),true,(194989/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[166, 12, 162, 143, 42],⟨areaIndex (0,3,9),true,(10099/25000)⟩⟩, .regular ⟨.polynomial 12,[149, 12, 73, 88, 112],⟨areaIndex (4,8,9),true,(51221/200000)⟩⟩,
   .regular ⟨.polynomial 70,[45, 14, 164, 88, 44],⟨areaIndex (0,5,9),true,(495727/1000000)⟩⟩, .regular ⟨.polynomial 71,[8, 127, 89, 49, 109],⟨areaIndex (2,5,7),true,(5353/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(5353/40000)⟩, ⟨areaIndex (0,5,9),true,(495727/1000000)⟩, ⟨areaIndex (4,8,9),true,(51221/200000)⟩,
   ⟨areaIndex (0,3,9),true,(10099/25000)⟩, ⟨areaIndex (1,2,3),true,(194989/1000000)⟩, ⟨areaIndex (1,2,5),true,(292933/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(11847/125000)⟩, ⟨areaIndex (0,1,3),true,(182901/1000000)⟩, ⟨areaIndex (2,5,8),true,(63917/200000)⟩,
   ⟨areaIndex (2,3,5),true,(718333/1000000)⟩, ⟨areaIndex (1,4,7),false,(96689/500000)⟩, ⟨areaIndex (1,2,8),true,(73131/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[140, 48, 136, 15, 110],⟨areaIndex (4,5,8),true,(113861/1000000)⟩⟩, .regular ⟨.polynomial 73,[12, 0, 153, 9, 26],⟨areaIndex (1,5,8),true,(315989/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[13, 1, 154, 10, 55],⟨areaIndex (2,4,8),true,(66899/250000)⟩⟩, .regular ⟨.polynomial 16,[142, 51, 139, 5, 27],⟨areaIndex (4,5,8),true,(118209/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[10, 20, 5, 151, 125],⟨areaIndex (2,5,9),true,(28769/200000)⟩⟩, .regular ⟨.polynomial 18,[152, 20, 0, 143, 115],⟨areaIndex (2,4,9),true,(97591/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[149, 13, 156, 176, 17, 171, 37],⟨areaIndex (1,2,7),true,(214979/1000000)⟩⟩, .regular ⟨.polynomial 75,[7, 170, 150, 19, 15, 171, 132],⟨areaIndex (5,7,8),true,(100779/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[136, 177, 50, 20, 3, 172, 128],⟨areaIndex (2,5,7),true,(145569/1000000)⟩⟩, .regular ⟨.polynomial 29,[18, 161, 145, 168, 17, 165, 124],⟨areaIndex (2,3,8),true,(4849/15625)⟩⟩,
   .regular ⟨.polynomial 30,[26, 169, 5, 166, 157, 164, 56],⟨areaIndex (1,4,9),true,(71393/250000)⟩⟩, .regular ⟨.polynomial 31,[147, 0, 59, 167, 27, 163, 126],⟨areaIndex (3,8,9),true,(61067/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(61067/200000)⟩, ⟨areaIndex (1,4,9),true,(71393/250000)⟩, ⟨areaIndex (2,3,8),true,(4849/15625)⟩,
   ⟨areaIndex (2,5,7),true,(145569/1000000)⟩, ⟨areaIndex (5,7,8),true,(100779/1000000)⟩, ⟨areaIndex (1,2,7),true,(214979/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(97591/1000000)⟩, ⟨areaIndex (2,5,9),true,(28769/200000)⟩, ⟨areaIndex (4,5,8),true,(118209/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(66899/250000)⟩, ⟨areaIndex (1,5,8),true,(315989/1000000)⟩, ⟨areaIndex (4,5,8),true,(113861/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 76,[21, 162, 148, 5, 20, 77, 38],⟨areaIndex (1,5,7),true,(71207/250000)⟩⟩, .regular ⟨.polynomial 77,[29, 6, 8, 78, 160, 0, 59],⟨areaIndex (1,7,9),true,(220399/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[153, 0, 2, 167, 152, 164, 37],⟨areaIndex (1,3,7),true,(36901/250000)⟩⟩, .regular ⟨.polynomial 33,[151, 1, 63, 0, 31, 165, 39],⟨areaIndex (1,5,7),true,(6037/20000)⟩⟩,
   .regular ⟨.polynomial 79,[182, 166, 66, 34, 181, 14, 44],⟨areaIndex (0,5,7),true,(286211/1000000)⟩⟩, .regular ⟨.polynomial 80,[33, 28, 12, 71, 164, 15, 63],⟨areaIndex (1,8,9),true,(372361/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[184, 161, 154, 40, 75, 9, 50],⟨areaIndex (0,5,8),true,(304063/1000000)⟩⟩, .regular ⟨.polynomial 34,[173, 162, 15, 12, 171, 10, 40],⟨areaIndex (1,5,8),true,(158729/500000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 163, 16, 13, 172, 11, 73],⟨areaIndex (2,4,7),true,(133563/500000)⟩⟩, .regular ⟨.polynomial 36,[70, 62, 149, 18, 36, 164, 64],⟨areaIndex (4,7,9),true,(33271/125000)⟩⟩,
   .regular ⟨.polynomial 82,[174, 38, 4, 162, 11, 158, 139],⟨areaIndex (4,8,9),true,(32669/125000)⟩⟩, .regular ⟨.polynomial 38,[27, 151, 170, 7, 180, 73, 58],⟨areaIndex (1,3,9),true,(16637/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(16637/62500)⟩, ⟨areaIndex (4,8,9),true,(32669/125000)⟩, ⟨areaIndex (4,7,9),true,(33271/125000)⟩,
   ⟨areaIndex (2,4,7),true,(133563/500000)⟩, ⟨areaIndex (1,5,8),true,(158729/500000)⟩, ⟨areaIndex (0,5,8),true,(304063/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(372361/1000000)⟩, ⟨areaIndex (0,5,7),true,(286211/1000000)⟩, ⟨areaIndex (1,5,7),true,(6037/20000)⟩,
   ⟨areaIndex (1,3,7),true,(36901/250000)⟩, ⟨areaIndex (1,7,9),true,(220399/1000000)⟩, ⟨areaIndex (1,5,7),true,(71207/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 39,[38, 152, 177, 25, 188, 175, 133],⟨areaIndex (0,1,7),true,(34231/250000)⟩⟩, .regular ⟨.polynomial 83,[189, 73, 155, 26, 188, 153, 134],⟨areaIndex (0,7,8),true,(101739/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[182, 154, 71, 177, 179, 42, 135],⟨areaIndex (1,3,7),true,(31361/200000)⟩⟩, .regular ⟨.polynomial 84,[183, 75, 166, 178, 179, 43, 136],⟨areaIndex (1,3,8),true,(86729/250000)⟩⟩,
   .regular ⟨.polynomial 42,[203, 20, 75, 178, 200, 171, 57],⟨areaIndex (1,2,5),true,(77849/250000)⟩⟩, .regular ⟨.polynomial 43,[176, 179, 5, 172, 186, 90, 48],⟨areaIndex (1,2,3),true,(15731/62500)⟩⟩,
   .regular ⟨.polynomial 44,[45, 173, 25, 160, 24, 22, 142],⟨areaIndex (7,8,9),true,(99971/1000000)⟩⟩, .regular ⟨.polynomial 45,[171, 0, 47, 161, 169, 23, 140],⟨areaIndex (3,7,8),true,(5297/50000)⟩⟩,
   .regular ⟨.polynomial 46,[201, 160, 44, 74, 79, 10, 144],⟨areaIndex (0,7,9),true,(280333/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 197, 186],⟨areaIndex (0,1,4),true,(80731/250000)⟩⟩,
   .regular ⟨.polynomial 49,[199, 8, 2],⟨areaIndex (0,3,8),true,(300679/1000000)⟩⟩, .regular ⟨.polynomial 50,[198, 16, 31],⟨areaIndex (0,4,5),true,(64409/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(64409/125000)⟩, ⟨areaIndex (0,3,8),true,(300679/1000000)⟩, ⟨areaIndex (0,1,4),true,(80731/250000)⟩,
   ⟨areaIndex (0,7,9),true,(280333/1000000)⟩, ⟨areaIndex (3,7,8),true,(5297/50000)⟩, ⟨areaIndex (7,8,9),true,(99971/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(15731/62500)⟩, ⟨areaIndex (1,2,5),true,(77849/250000)⟩, ⟨areaIndex (1,3,8),true,(86729/250000)⟩,
   ⟨areaIndex (1,3,7),true,(31361/200000)⟩, ⟨areaIndex (0,7,8),true,(101739/1000000)⟩, ⟨areaIndex (0,1,7),true,(34231/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 85,[29, 46, 15],⟨areaIndex (1,2,4),true,(288727/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 187, 180],⟨areaIndex (1,2,8),true,(400979/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[10, 18, 174],⟨areaIndex (1,3,5),true,(378687/500000)⟩⟩, .regular ⟨.polynomial 52,[12, 189, 7],⟨areaIndex (1,3,8),true,(71149/200000)⟩⟩,
   .regular ⟨.polynomial 53,[155, 192, 36],⟨areaIndex (1,5,8),false,(30273/62500)⟩⟩, .regular ⟨.polynomial 87,[51, 27, 19],⟨areaIndex (1,4,9),true,(293189/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[32, 50, 178],⟨areaIndex (2,3,5),true,(722921/1000000)⟩⟩, .regular ⟨.polynomial 55,[34, 186, 35],⟨areaIndex (2,5,8),true,(84837/250000)⟩⟩,
   .regular ⟨.polynomial 56,[180, 12, 36],⟨areaIndex (3,5,7),true,(299719/1000000)⟩⟩, .regular ⟨.polynomial 57,[41, 175, 37],⟨areaIndex (4,5,7),true,(77997/250000)⟩⟩,
   .regular ⟨.polynomial 89,[0, 155, 174],⟨areaIndex (4,7,9),false,(98241/250000)⟩⟩, .regular ⟨.polynomial 58,[39, 175, 16],⟨areaIndex (5,8,9),true,(47/160)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(47/160)⟩, ⟨areaIndex (4,7,9),false,(98241/250000)⟩, ⟨areaIndex (4,5,7),true,(77997/250000)⟩,
   ⟨areaIndex (3,5,7),true,(299719/1000000)⟩, ⟨areaIndex (2,5,8),true,(84837/250000)⟩, ⟨areaIndex (2,3,5),true,(722921/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(293189/1000000)⟩, ⟨areaIndex (1,5,8),false,(30273/62500)⟩, ⟨areaIndex (1,3,8),true,(71149/200000)⟩,
   ⟨areaIndex (1,3,5),true,(378687/500000)⟩, ⟨areaIndex (1,2,8),true,(400979/1000000)⟩, ⟨areaIndex (1,2,4),true,(288727/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[12],⟨areaIndex (0,2,5),true,(64409/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[89, 192, 23, 71, 62, 198, 188],⟨areaIndex (3,4,7),true,(6207/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[172, 5, 33, 215, 172],⟨areaIndex (0,5,7),false,(243709/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[168, 6, 35, 24, 208, 198, 46],⟨areaIndex (2,7,9),true,(101051/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[169, 188, 32, 12, 209, 199, 47],⟨areaIndex (2,8,9),true,(111267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[168, 49, 33, 205, 228, 178, 177],⟨areaIndex (0,2,8),false,(717457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[169, 50, 34, 206, 24, 203, 11],⟨areaIndex (2,3,8),true,(327603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[170, 51, 35, 207, 26, 167],⟨areaIndex (2,5,8),false,(221307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[171, 52, 36, 208, 32, 194, 72],⟨areaIndex (3,8,9),true,(310929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[172, 53, 37, 209, 208, 166],⟨areaIndex (5,8,9),false,(389107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[173, 54, 38, 210, 44, 11, 186],⟨areaIndex (7,8,9),false,(156923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[171, 55, 15, 56, 234, 25, 231],⟨areaIndex (0,1,8),true,(36301/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(36301/200000)⟩, ⟨areaIndex (7,8,9),false,(156923/1000000)⟩, ⟨areaIndex (5,8,9),false,(389107/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(310929/1000000)⟩, ⟨areaIndex (2,5,8),false,(221307/500000)⟩, ⟨areaIndex (2,3,8),true,(327603/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(717457/1000000)⟩, ⟨areaIndex (2,8,9),true,(111267/1000000)⟩, ⟨areaIndex (2,7,9),true,(101051/1000000)⟩,
   ⟨areaIndex (0,5,7),false,(243709/500000)⟩, ⟨areaIndex (3,4,7),true,(6207/50000)⟩, ⟨areaIndex (0,2,5),true,(64409/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,5, false⟩,[4, 52, 203, 51, 4],⟨areaIndex (2,5,7),false,(49767/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[5, 53, 204, 52, 208, 77, 4],⟨areaIndex (3,7,9),true,(146971/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[6, 54, 205, 53, 56, 77, 39],⟨areaIndex (4,7,9),true,(277617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[173, 191, 1, 18, 109, 210],⟨areaIndex (2,3,7),false,(6692/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,0,3, true⟩,[174, 16, 7, 200, 186, 67],⟨areaIndex (0,3,8),false,(409039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, true⟩,[175, 17, 8, 201, 230, 14, 32],⟨areaIndex (0,7,8),false,(185911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[176, 18, 9, 202, 183, 42],⟨areaIndex (1,3,8),false,(482001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,4, true⟩,[177, 19, 10, 203, 223, 182, 25],⟨areaIndex (1,4,8),false,(2917/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,5, true⟩,[178, 20, 11, 204, 29, 219],⟨areaIndex (1,5,8),true,(319933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[179, 21, 12, 205, 115, 216],⟨areaIndex (2,3,8),false,(458999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[180, 22, 13, 206, 219, 182, 64],⟨areaIndex (2,4,8),false,(20097/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,3,9, false⟩,[181, 23, 14, 207, 181],⟨areaIndex (3,8,9),false,(415549/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,8,9),false,(415549/1000000)⟩, ⟨areaIndex (2,4,8),false,(20097/50000)⟩, ⟨areaIndex (2,3,8),false,(458999/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(319933/1000000)⟩, ⟨areaIndex (1,4,8),false,(2917/8000)⟩, ⟨areaIndex (1,3,8),false,(482001/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(185911/1000000)⟩, ⟨areaIndex (0,3,8),false,(409039/1000000)⟩, ⟨areaIndex (2,3,7),false,(6692/15625)⟩,
   ⟨areaIndex (4,7,9),true,(277617/1000000)⟩, ⟨areaIndex (3,7,9),true,(146971/500000)⟩, ⟨areaIndex (2,5,7),false,(49767/200000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,4,9, false⟩,[182, 24, 15, 208, 210, 181],⟨areaIndex (4,8,9),false,(379247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,0,2, false⟩,[182, 201, 10, 27, 242, 24, 79],⟨areaIndex (0,2,7),true,(31091/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[16, 43, 202, 66, 45, 36, 231],⟨areaIndex (1,2,7),true,(696/3125)⟩⟩, .regular ⟨.polynomial 90,[49, 67],⟨areaIndex (0,3,5),true,(88671/125000)⟩⟩,
   .regular ⟨.polynomial 61,[44, 45],⟨areaIndex (3,5,9),true,(712761/1000000)⟩⟩, .regular ⟨.polynomial 0,[207, 46],⟨areaIndex (4,5,9),true,(699821/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[243, 242, 28],⟨areaIndex (0,3,4),true,(15507/50000)⟩⟩, .regular ⟨.polynomial 91,[243, 46, 16],⟨areaIndex (0,4,9),true,(13019/20000)⟩⟩,
   .regular ⟨.polynomial 65,[5, 230, 223],⟨areaIndex (1,2,8),true,(5109/12500)⟩⟩, .regular ⟨.polynomial 92,[41, 12, 217],⟨areaIndex (1,3,5),true,(384339/500000)⟩⟩,
   .regular ⟨.polynomial 2,[234, 13, 78],⟨areaIndex (1,4,5),true,(358571/500000)⟩⟩, .regular ⟨.polynomial 66,[15, 233, 213],⟨areaIndex (1,4,7),false,(1429/8000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(1429/8000)⟩, ⟨areaIndex (1,4,5),true,(358571/500000)⟩, ⟨areaIndex (1,3,5),true,(384339/500000)⟩,
   ⟨areaIndex (1,2,8),true,(5109/12500)⟩, ⟨areaIndex (0,4,9),true,(13019/20000)⟩, ⟨areaIndex (0,3,4),true,(15507/50000)⟩,
   ⟨areaIndex (4,5,9),true,(699821/1000000)⟩, ⟨areaIndex (3,5,9),true,(712761/1000000)⟩, ⟨areaIndex (0,3,5),true,(88671/125000)⟩,
   ⟨areaIndex (1,2,7),true,(696/3125)⟩, ⟨areaIndex (0,2,7),true,(31091/100000)⟩, ⟨areaIndex (4,8,9),false,(379247/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 3,[29, 40, 220],⟨areaIndex (2,3,5),true,(759951/1000000)⟩⟩, .regular ⟨.polynomial 67,[260, 6, 51, 255, 210],⟨areaIndex (0,1,3),true,(188837/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[261, 80, 255, 243, 204],⟨areaIndex (0,2,9),true,(47441/500000)⟩⟩, .regular ⟨.polynomial 68,[262, 43, 38, 6, 33],⟨areaIndex (1,2,5),true,(337527/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 235, 245, 3, 207],⟨areaIndex (2,5,9),true,(36767/250000)⟩⟩, .regular ⟨.polynomial 70,[40, 12, 13, 0, 135],⟨areaIndex (0,5,9),true,(259973/500000)⟩⟩,
   .regular ⟨.polynomial 93,[2, 13, 8, 1, 136],⟨areaIndex (1,5,9),true,(389883/1000000)⟩⟩, .regular ⟨.polynomial 73,[10, 87, 243, 47, 20],⟨areaIndex (1,5,8),true,(71151/200000)⟩⟩,
   .regular ⟨.polynomial 73,[11, 88, 244, 48, 51],⟨areaIndex (2,4,8),true,(147607/500000)⟩⟩, .regular ⟨.polynomial 94,[0, 229, 49, 232, 23],⟨areaIndex (4,5,8),true,(128571/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[50, 224, 237, 0, 23],⟨areaIndex (5,7,8),true,(54133/500000)⟩⟩, .regular ⟨.polynomial 74,[8, 18, 5, 242, 216],⟨areaIndex (2,5,9),true,(36837/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(36837/250000)⟩, ⟨areaIndex (5,7,8),true,(54133/500000)⟩, ⟨areaIndex (4,5,8),true,(128571/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(147607/500000)⟩, ⟨areaIndex (1,5,8),true,(71151/200000)⟩, ⟨areaIndex (1,5,9),true,(389883/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(259973/500000)⟩, ⟨areaIndex (2,5,9),true,(36767/250000)⟩, ⟨areaIndex (1,2,5),true,(337527/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(47441/500000)⟩, ⟨areaIndex (0,1,3),true,(188837/1000000)⟩, ⟨areaIndex (2,3,5),true,(759951/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 18,[243, 18, 0, 234, 206],⟨areaIndex (2,4,9),true,(98201/1000000)⟩⟩, .regular ⟨.polynomial 21,[240, 11, 247, 267, 16, 262, 32],⟨areaIndex (1,2,7),true,(58191/250000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 261, 234, 267, 54, 19, 28],⟨areaIndex (0,4,5),true,(104777/200000)⟩⟩, .regular ⟨.polynomial 25,[227, 268, 47, 0, 3, 263, 219],⟨areaIndex (2,5,7),true,(2981/20000)⟩⟩,
   .regular ⟨.polynomial 26,[236, 20, 52, 21, 23, 263, 28],⟨areaIndex (0,4,5),true,(104887/200000)⟩⟩, .regular ⟨.polynomial 29,[16, 253, 237, 64, 57, 257, 216],⟨areaIndex (2,3,8),true,(41493/125000)⟩⟩,
   .regular ⟨.polynomial 30,[25, 65, 6, 258, 249, 19, 148],⟨areaIndex (1,4,9),true,(163081/500000)⟩⟩, .regular ⟨.polynomial 31,[239, 0, 55, 259, 26, 255, 218],⟨areaIndex (3,8,9),true,(62553/200000)⟩⟩,
   .regular ⟨.polynomial 96,[253, 254, 243, 6, 2, 257, 33],⟨areaIndex (1,3,7),true,(158061/1000000)⟩⟩, .regular ⟨.polynomial 76,[20, 255, 241, 7, 61, 0, 35],⟨areaIndex (1,5,7),true,(79499/250000)⟩⟩,
   .regular ⟨.polynomial 77,[29, 8, 10, 1, 253, 0, 152],⟨areaIndex (1,7,9),true,(603/2500)⟩⟩, .regular ⟨.polynomial 78,[246, 0, 3, 260, 245, 257, 34],⟨areaIndex (1,3,7),true,(3173/20000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(3173/20000)⟩, ⟨areaIndex (1,7,9),true,(603/2500)⟩, ⟨areaIndex (1,5,7),true,(79499/250000)⟩,
   ⟨areaIndex (1,3,7),true,(158061/1000000)⟩, ⟨areaIndex (3,8,9),true,(62553/200000)⟩, ⟨areaIndex (1,4,9),true,(163081/500000)⟩,
   ⟨areaIndex (2,3,8),true,(41493/125000)⟩, ⟨areaIndex (0,4,5),true,(104887/200000)⟩, ⟨areaIndex (2,5,7),true,(2981/20000)⟩,
   ⟨areaIndex (0,4,5),true,(104777/200000)⟩, ⟨areaIndex (1,2,7),true,(58191/250000)⟩, ⟨areaIndex (2,4,9),true,(98201/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 33,[244, 1, 60, 0, 31, 258, 36],⟨areaIndex (1,5,7),true,(65129/200000)⟩⟩, .regular ⟨.polynomial 79,[33, 259, 64, 49, 274, 17, 42],⟨areaIndex (0,5,7),true,(159187/500000)⟩⟩,
   .regular ⟨.polynomial 97,[274, 66, 240, 61, 273, 10, 222],⟨areaIndex (0,7,8),true,(105879/1000000)⟩⟩, .regular ⟨.polynomial 81,[35, 254, 247, 37, 76, 11, 47],⟨areaIndex (0,5,8),true,(326187/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[29, 255, 18, 14, 264, 12, 71],⟨areaIndex (2,4,7),true,(71333/250000)⟩⟩, .regular ⟨.polynomial 98,[4, 60, 241, 32, 22, 256, 57],⟨areaIndex (1,7,9),true,(249661/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[68, 61, 242, 21, 36, 257, 58],⟨areaIndex (4,7,9),true,(287501/1000000)⟩⟩, .regular ⟨.polynomial 38,[85, 243, 262, 6, 272, 70, 54],⟨areaIndex (1,3,9),true,(327793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[272, 244, 66, 25, 269, 39, 225],⟨areaIndex (1,3,7),true,(162189/1000000)⟩⟩, .regular ⟨.polynomial 42,[292, 22, 68, 267, 289, 260, 51],⟨areaIndex (1,2,5),true,(8961/25000)⟩⟩,
   .regular ⟨.polynomial 43,[265, 268, 2, 261, 275, 86, 59],⟨areaIndex (1,2,3),true,(156083/500000)⟩⟩, .regular ⟨.polynomial 44,[41, 262, 23, 249, 22, 24, 231],⟨areaIndex (7,8,9),true,(10143/100000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(10143/100000)⟩, ⟨areaIndex (1,2,3),true,(156083/500000)⟩, ⟨areaIndex (1,2,5),true,(8961/25000)⟩,
   ⟨areaIndex (1,3,7),true,(162189/1000000)⟩, ⟨areaIndex (1,3,9),true,(327793/1000000)⟩, ⟨areaIndex (4,7,9),true,(287501/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(249661/1000000)⟩, ⟨areaIndex (2,4,7),true,(71333/250000)⟩, ⟨areaIndex (0,5,8),true,(326187/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(105879/1000000)⟩, ⟨areaIndex (0,5,7),true,(159187/500000)⟩, ⟨areaIndex (1,5,7),true,(65129/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[260, 0, 43, 250, 258, 25, 229],⟨areaIndex (3,7,8),true,(10751/100000)⟩⟩, .regular ⟨.polynomial 46,[290, 249, 20, 69, 72, 6, 233],⟨areaIndex (0,7,9),true,(150683/500000)⟩⟩,
   .regular ⟨.polynomial 50,[285, 10, 28],⟨areaIndex (0,4,5),true,(273879/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 273, 266],⟨areaIndex (1,2,8),true,(104691/250000)⟩⟩,
   .regular ⟨.polynomial 53,[276, 32, 30],⟨areaIndex (1,4,5),true,(381663/500000)⟩⟩, .regular ⟨.polynomial 53,[240, 277, 31],⟨areaIndex (1,5,8),false,(237003/500000)⟩⟩,
   .regular ⟨.polynomial 87,[42, 12, 11],⟨areaIndex (1,4,9),true,(358537/1000000)⟩⟩, .regular ⟨.polynomial 88,[25, 83, 263],⟨areaIndex (2,3,5),true,(191073/250000)⟩⟩,
   .regular ⟨.polynomial 99,[35, 84, 34],⟨areaIndex (2,4,5),true,(763133/1000000)⟩⟩, .regular ⟨.polynomial 55,[29, 272, 34],⟨areaIndex (2,5,8),true,(87579/250000)⟩⟩,
   .regular ⟨.polynomial 56,[266, 9, 35],⟨areaIndex (3,5,7),true,(38597/125000)⟩⟩, .regular ⟨.polynomial 57,[37, 261, 36],⟨areaIndex (4,5,7),true,(329837/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(329837/1000000)⟩, ⟨areaIndex (3,5,7),true,(38597/125000)⟩, ⟨areaIndex (2,5,8),true,(87579/250000)⟩,
   ⟨areaIndex (2,4,5),true,(763133/1000000)⟩, ⟨areaIndex (2,3,5),true,(191073/250000)⟩, ⟨areaIndex (1,4,9),true,(358537/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(237003/500000)⟩, ⟨areaIndex (1,4,5),true,(381663/500000)⟩, ⟨areaIndex (1,2,8),true,(104691/250000)⟩,
   ⟨areaIndex (0,4,5),true,(273879/500000)⟩, ⟨areaIndex (0,7,9),true,(150683/500000)⟩, ⟨areaIndex (3,7,8),true,(10751/100000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 89,[241, 17, 260],⟨areaIndex (4,5,7),false,(417451/1000000)⟩⟩, .regular ⟨.polynomial 89,[1, 242, 261],⟨areaIndex (4,7,9),false,(75023/200000)⟩⟩,
   .regular ⟨.polynomial 89,[2, 19, 262],⟨areaIndex (4,5,9),true,(355169/500000)⟩⟩, .regular ⟨.polynomial 58,[40, 263, 15],⟨areaIndex (5,8,9),true,(37837/125000)⟩⟩,
   .regular ⟨.polynomial 59,[13],⟨areaIndex (0,2,5),true,(273879/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[83, 280, 26, 63, 58, 286, 276],⟨areaIndex (3,4,7),true,(62449/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 7,0,5, false⟩,[260, 7, 28, 303, 260],⟨areaIndex (0,5,7),false,(478361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[256, 8, 30, 22, 296, 286, 43],⟨areaIndex (2,7,9),true,(50951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,0,2, true⟩,[255, 46, 48, 292, 315, 265, 264],⟨areaIndex (0,2,8),false,(706001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[256, 47, 49, 293, 22, 290, 13],⟨areaIndex (2,3,8),true,(175541/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,5, false⟩,[257, 48, 50, 294, 24, 254],⟨areaIndex (2,5,8),false,(421731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[258, 49, 51, 295, 27, 281, 66],⟨areaIndex (3,8,9),true,(323383/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(323383/1000000)⟩, ⟨areaIndex (2,5,8),false,(421731/1000000)⟩, ⟨areaIndex (2,3,8),true,(175541/500000)⟩,
   ⟨areaIndex (0,2,8),false,(706001/1000000)⟩, ⟨areaIndex (2,7,9),true,(50951/500000)⟩, ⟨areaIndex (0,5,7),false,(478361/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(62449/500000)⟩, ⟨areaIndex (0,2,5),true,(273879/500000)⟩, ⟨areaIndex (5,8,9),true,(37837/125000)⟩,
   ⟨areaIndex (4,5,9),true,(355169/500000)⟩, ⟨areaIndex (4,7,9),false,(75023/200000)⟩, ⟨areaIndex (4,5,7),false,(417451/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,4,9, true⟩,[259, 50, 52, 296, 17, 9],⟨areaIndex (4,8,9),true,(34637/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,5,9, true⟩,[260, 51, 53, 297, 54, 254],⟨areaIndex (5,8,9),false,(372181/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,9, true⟩,[3, 51, 289, 46, 49, 11, 1],⟨areaIndex (4,7,9),true,(59283/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,0,7, true⟩,[257, 11, 3, 283, 312, 8, 25],⟨areaIndex (0,7,8),false,(172411/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,3, true⟩,[258, 12, 4, 284, 265, 32],⟨areaIndex (1,3,8),false,(463819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[259, 13, 5, 285, 195, 296],⟨areaIndex (2,3,8),false,(89777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,4,7, false⟩,[260, 14, 6, 286, 12, 17, 3],⟨areaIndex (4,7,8),false,(65041/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,2,4, true⟩,[260, 279, 4, 19, 263, 54],⟨areaIndex (2,4,7),false,(74767/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 7,2,5, true⟩,[261, 280, 5, 20, 23, 56],⟨areaIndex (2,5,7),true,(18731/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 7,4,5, true⟩,[262, 281, 6, 21, 262],⟨areaIndex (4,5,7),false,(408537/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[263, 18, 9, 60, 266, 57],⟨areaIndex (2,4,8),false,(389291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,9,8), 7,1,2, false⟩,[9, 35, 283, 60, 37, 31, 312],⟨areaIndex (1,2,7),true,(246741/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(246741/1000000)⟩, ⟨areaIndex (2,4,8),false,(389291/1000000)⟩, ⟨areaIndex (4,5,7),false,(408537/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(18731/125000)⟩, ⟨areaIndex (2,4,7),false,(74767/200000)⟩, ⟨areaIndex (4,7,8),false,(65041/500000)⟩,
   ⟨areaIndex (2,3,8),false,(89777/200000)⟩, ⟨areaIndex (1,3,8),false,(463819/1000000)⟩, ⟨areaIndex (0,7,8),false,(172411/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(59283/200000)⟩, ⟨areaIndex (5,8,9),false,(372181/1000000)⟩, ⟨areaIndex (4,8,9),true,(34637/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 65,[0, 306, 299],⟨areaIndex (1,2,8),true,(432741/1000000)⟩⟩, .regular ⟨.polynomial 3,[15, 27, 293],⟨areaIndex (2,3,5),true,(397199/500000)⟩⟩,
   .regular ⟨.polynomial 100,[65, 28, 64],⟨areaIndex (2,4,5),true,(774101/1000000)⟩⟩, .regular ⟨.polynomial 4,[6, 302, 64],⟨areaIndex (2,5,8),true,(175557/500000)⟩⟩,
   .regular ⟨.polynomial 101,[28, 13, 288],⟨areaIndex (4,5,9),true,(179813/250000)⟩⟩, .regular ⟨.polynomial 68,[336, 1, 24, 4, 20],⟨areaIndex (1,2,5),true,(381997/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[0, 309, 319, 4, 281],⟨areaIndex (2,5,9),true,(157643/1000000)⟩⟩, .regular ⟨.polynomial 102,[4, 291, 0, 31, 272],⟨areaIndex (2,5,7),true,(77691/500000)⟩⟩,
   .regular ⟨.polynomial 103,[317, 307, 314, 51, 13],⟨areaIndex (1,2,7),true,(135241/500000)⟩⟩, .regular ⟨.polynomial 104,[1, 295, 308, 33, 13],⟨areaIndex (5,7,8),true,(120709/1000000)⟩⟩,
   .regular ⟨.polynomial 105,[53, 294, 26, 34, 32],⟨areaIndex (2,5,7),true,(80171/500000)⟩⟩, .regular ⟨.polynomial 73,[10, 73, 319, 7, 12],⟨areaIndex (1,5,8),true,(1233/3125)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(1233/3125)⟩, ⟨areaIndex (2,5,7),true,(80171/500000)⟩, ⟨areaIndex (5,7,8),true,(120709/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135241/500000)⟩, ⟨areaIndex (2,5,7),true,(77691/500000)⟩, ⟨areaIndex (2,5,9),true,(157643/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(381997/1000000)⟩, ⟨areaIndex (4,5,9),true,(179813/250000)⟩, ⟨areaIndex (2,5,8),true,(175557/500000)⟩,
   ⟨areaIndex (2,4,5),true,(774101/1000000)⟩, ⟨areaIndex (2,3,5),true,(397199/500000)⟩, ⟨areaIndex (1,2,8),true,(432741/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 73,[11, 74, 320, 8, 42],⟨areaIndex (2,4,8),true,(324043/1000000)⟩⟩, .regular ⟨.polynomial 106,[321, 305, 1, 308, 20],⟨areaIndex (4,5,8),true,(27011/200000)⟩⟩,
   .regular ⟨.polynomial 107,[322, 4, 320, 0, 44],⟨areaIndex (4,7,8),true,(97547/1000000)⟩⟩, .regular ⟨.polynomial 94,[2, 307, 11, 310, 21],⟨areaIndex (4,5,8),true,(139879/1000000)⟩⟩,
   .regular ⟨.polynomial 95,[12, 1, 315, 0, 17],⟨areaIndex (5,7,8),true,(121397/1000000)⟩⟩, .regular ⟨.polynomial 18,[320, 12, 10, 311, 283],⟨areaIndex (2,4,9),true,(101647/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[49, 317, 2, 9, 326, 7, 22],⟨areaIndex (1,5,8),true,(25673/62500)⟩⟩, .regular ⟨.polynomial 108,[10, 3, 318, 50, 325, 16, 21],⟨areaIndex (1,2,8),true,(13831/31250)⟩⟩,
   .regular ⟨.polynomial 42,[351, 3, 39, 326, 348, 319, 28],⟨areaIndex (1,2,5),true,(411113/1000000)⟩⟩, .regular ⟨.polynomial 44,[16, 320, 14, 6, 3, 4, 289],⟨areaIndex (7,8,9),true,(26829/250000)⟩⟩,
   .regular ⟨.polynomial 109,[1, 0, 3, 38, 2, 306, 35],⟨areaIndex (1,7,9),true,(301467/1000000)⟩⟩, .regular ⟨.polynomial 110,[332, 329, 8],⟨areaIndex (1,4,8),true,(283547/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(283547/1000000)⟩, ⟨areaIndex (1,7,9),true,(301467/1000000)⟩, ⟨areaIndex (7,8,9),true,(26829/250000)⟩,
   ⟨areaIndex (1,2,5),true,(411113/1000000)⟩, ⟨areaIndex (1,2,8),true,(13831/31250)⟩, ⟨areaIndex (1,5,8),true,(25673/62500)⟩,
   ⟨areaIndex (2,4,9),true,(101647/1000000)⟩, ⟨areaIndex (5,7,8),true,(121397/1000000)⟩, ⟨areaIndex (4,5,8),true,(139879/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(97547/1000000)⟩, ⟨areaIndex (4,5,8),true,(27011/200000)⟩, ⟨areaIndex (2,4,8),true,(324043/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 57,[8, 9, 7],⟨areaIndex (4,5,7),true,(358823/1000000)⟩⟩, .regular ⟨.polynomial 89,[0, 290, 309],⟨areaIndex (4,7,9),false,(346129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,7,9, true⟩,[297, 10, 7, 2, 3, 0, 310],⟨areaIndex (7,8,9),false,(12767/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (7,8,9),false,(12767/125000)⟩, ⟨areaIndex (4,7,9),false,(346129/1000000)⟩, ⟨areaIndex (4,5,7),true,(358823/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 5) (u := 0)
    (index := areaIndex (7,8,9)) (low := (26829/250000))
    (high := (12767/125000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RpmpppmStage0
