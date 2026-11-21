module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpmmpLH-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(697543/2000000)), ((21139/200000),(143679/500000)), ((60981/125000),(881577/1000000)), ((606061/1000000),(907/1000)), ((21139/200000),(143679/500000)), ((38007/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((209057/500000),(404647/500000)), ((212863/1000000),(293437/500000)), ((125393/250000),(907/1000)), ((237971/500000),(427423/500000)), ((71/100),(1)), ((680741/2000000),(280439/500000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (1,7,9) false, Bracket.fact (0,8,9) false,
   Bracket.fact (2,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(213483837999/400000000000)⟩, ⟨areaIndex (2,3,4),false,(858764771/1000000000)⟩, ⟨areaIndex (1,3,9),false,(202695837999/400000000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩, ⟨areaIndex (1,2,8),false,(165814906043/250000000000)⟩,
   ⟨areaIndex (1,2,4),false,(387941/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,3,9),false,(1133259/2000000)⟩,
   ⟨areaIndex (0,3,4),false,(82874830239/100000000000)⟩, ⟨areaIndex (0,2,8),false,(1524958779973/2000000000000)⟩, ⟨areaIndex (0,2,4),false,(810352128003/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(1681785812689/2000000000000)⟩, ⟨areaIndex (0,1,4),false,(143679/500000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(356321/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(20049/100000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(65038966633/500000000000)⟩, ⟨areaIndex (0,4,9),true,(401421735373/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(490817074697/1000000000000)⟩,
   ⟨areaIndex (0,2,9),true,(9633843643/50000000000)⟩, ⟨areaIndex (0,2,4),true,(709127849921/2000000000000)⟩, ⟨areaIndex (0,2,3),true,(22315857619/62500000000)⟩,
   ⟨areaIndex (0,1,9),true,(8672741617/80000000000)⟩, ⟨areaIndex (0,1,8),true,(97755694541/1000000000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(21139/200000)⟩, ⟨areaIndex (0,1,3),true,(17125169761/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (213483837999/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (858764771/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (202695837999/400000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (165814906043/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (1133259/2000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (82874830239/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (1524958779973/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (810352128003/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1681785812689/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (143679/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (356321/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (20049/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,8) false true
      [((-1),[5, 10]), ((1),[0, 10])] (65038966633/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (401421735373/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (490817074697/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true true
      [((-1),[2, 13]), ((1),[0, 2]), ((-1),[0, 12])] (9633843643/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (709127849921/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (22315857619/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (8672741617/80000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (97755694541/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (21139/200000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (2,3,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 9 1 2 3 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 9 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 0 2 7 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 4 7 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 3 0 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 3 2 4 7 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 5 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 7 1 3 4 8

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,3,5,8)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,3,7,9)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,4,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,7,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (3,4,7,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def terms26 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,8,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (1,3,9) 7

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 9 2 3 4 5

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,2,3,7)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,2,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,3,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,8) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[46, 43, 20],⟨areaIndex (0,3,5),true,(316077/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 36, 23],⟨areaIndex (1,4,8),false,(141661/200000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 32, 24],⟨areaIndex (2,4,8),false,(134553/200000)⟩⟩, .regular ⟨.polynomial 3,[60, 48, 57, 52, 16],⟨areaIndex (0,2,5),true,(9053/62500)⟩⟩,
   .regular ⟨.polynomial 4,[36, 30, 34, 32, 1],⟨areaIndex (2,3,7),true,(108791/1000000)⟩⟩, .regular ⟨.polynomial 5,[61, 28, 52, 41, 9],⟨areaIndex (0,3,7),true,(52233/500000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 28, 52, 43, 15],⟨areaIndex (1,3,8),true,(24797/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 29, 53, 39, 16],⟨areaIndex (2,3,8),true,(58973/500000)⟩⟩,
   .regular ⟨.polynomial 8,[57, 32, 53, 40, 17],⟨areaIndex (2,4,5),true,(117667/1000000)⟩⟩, .regular ⟨.polynomial 9,[58, 31, 56, 36, 10],⟨areaIndex (0,4,8),true,(6183/31250)⟩⟩,
   .regular ⟨.polynomial 10,[49, 32, 47, 37, 11],⟨areaIndex (1,4,8),true,(126619/500000)⟩⟩, .regular ⟨.polynomial 11,[51, 53, 6, 62, 47, 59, 19],⟨areaIndex (1,2,7),true,(98229/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98229/1000000)⟩, ⟨areaIndex (1,4,8),true,(126619/500000)⟩, ⟨areaIndex (0,4,8),true,(6183/31250)⟩,
   ⟨areaIndex (2,4,5),true,(117667/1000000)⟩, ⟨areaIndex (2,3,8),true,(58973/500000)⟩, ⟨areaIndex (1,3,8),true,(24797/250000)⟩,
   ⟨areaIndex (0,3,7),true,(52233/500000)⟩, ⟨areaIndex (2,3,7),true,(108791/1000000)⟩, ⟨areaIndex (0,2,5),true,(9053/62500)⟩,
   ⟨areaIndex (2,4,8),false,(134553/200000)⟩, ⟨areaIndex (1,4,8),false,(141661/200000)⟩, ⟨areaIndex (0,3,5),true,(316077/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 54, 35, 63, 48, 56, 20],⟨areaIndex (1,4,7),true,(59057/250000)⟩⟩, .regular ⟨.polynomial 13,[38, 69, 55, 53, 61, 49, 15],⟨areaIndex (0,2,7),true,(58997/500000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 70, 56, 51, 58, 50, 16],⟨areaIndex (0,4,7),true,(235889/1000000)⟩⟩, .regular ⟨.polynomial 15,[29, 71, 56, 51, 57, 8, 17],⟨areaIndex (0,7,8),true,(25209/250000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 9, 42, 53, 43, 52, 23],⟨areaIndex (4,7,8),true,(146177/1000000)⟩⟩, .regular ⟨.polynomial 17,[16, 44, 37, 66, 63, 8, 18],⟨areaIndex (0,5,8),true,(153829/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 44, 40, 6, 11, 46, 16],⟨areaIndex (2,3,7),true,(11949/100000)⟩⟩, .regular ⟨.polynomial 19,[65, 1, 39],⟨areaIndex (0,3,5),true,(339829/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 62, 38],⟨areaIndex (0,3,9),true,(145233/500000)⟩⟩, .regular ⟨.polynomial 21,[6, 63, 37],⟨areaIndex (0,4,9),true,(421889/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[6, 64, 36],⟨areaIndex (0,8,9),true,(71709/250000)⟩⟩, .regular ⟨.polynomial 23,[11, 59, 4],⟨areaIndex (1,2,3),true,(310719/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(310719/1000000)⟩, ⟨areaIndex (0,8,9),true,(71709/250000)⟩, ⟨areaIndex (0,4,9),true,(421889/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(145233/500000)⟩, ⟨areaIndex (0,3,5),true,(339829/1000000)⟩, ⟨areaIndex (2,3,7),true,(11949/100000)⟩,
   ⟨areaIndex (0,5,8),true,(153829/1000000)⟩, ⟨areaIndex (4,7,8),true,(146177/1000000)⟩, ⟨areaIndex (0,7,8),true,(25209/250000)⟩,
   ⟨areaIndex (0,4,7),true,(235889/1000000)⟩, ⟨areaIndex (0,2,7),true,(58997/500000)⟩, ⟨areaIndex (1,4,7),true,(59057/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[52, 50, 7],⟨areaIndex (2,4,8),true,(332177/1000000)⟩⟩, .regular ⟨.polynomial 25,[47, 44, 8],⟨areaIndex (3,4,7),true,(332177/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(310719/1000000)⟩⟩, .regular ⟨.polynomial 27,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 27,[59],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[39, 55, 13, 15, 8, 58, 46],⟨areaIndex (3,7,9),true,(23417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[39, 52, 20, 76, 85, 34],⟨areaIndex (1,4,8),false,(681731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[40, 53, 21, 77, 84, 67, 18],⟨areaIndex (1,7,8),true,(6817/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[41, 54, 22, 78, 81, 33],⟨areaIndex (2,4,8),false,(1957/3125)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[41, 3, 75, 27, 90, 9, 71],⟨areaIndex (1,2,7),true,(128733/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[39, 60, 2, 0, 68, 63, 51],⟨areaIndex (3,7,9),true,(2977/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,2, true⟩,[39, 57, 24, 28, 92, 47, 46],⟨areaIndex (0,2,8),false,(740389/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(740389/1000000)⟩, ⟨areaIndex (3,7,9),true,(2977/25000)⟩, ⟨areaIndex (1,2,7),true,(128733/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(1957/3125)⟩, ⟨areaIndex (1,7,8),true,(6817/62500)⟩, ⟨areaIndex (1,4,8),false,(681731/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(23417/200000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(310719/1000000)⟩, ⟨areaIndex (3,4,7),true,(332177/1000000)⟩, ⟨areaIndex (2,4,8),true,(332177/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[38, 1, 69, 72, 88, 82, 13],⟨areaIndex (0,7,8),true,(129691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[38, 11, 65, 18, 94, 93, 92],⟨areaIndex (0,1,7),true,(2581/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[39, 60, 13, 30, 95, 94, 93],⟨areaIndex (0,1,8),true,(125011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[40, 61, 14, 31, 88, 86],⟨areaIndex (0,4,8),true,(228249/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[41, 62, 15, 32, 36, 20, 85],⟨areaIndex (0,5,8),true,(19409/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[42, 63, 16, 33, 48, 47],⟨areaIndex (1,2,8),false,(330093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[9, 25, 68, 70, 74, 34],⟨areaIndex (2,3,7),true,(60289/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[10, 26, 69, 71, 72, 64, 60],⟨areaIndex (3,7,9),true,(120621/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[90, 3, 64],⟨areaIndex (0,3,5),true,(38009/100000)⟩⟩, .regular ⟨.polynomial 28,[8, 87, 59],⟨areaIndex (0,8,9),true,(315691/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[12, 82, 3],⟨areaIndex (1,2,3),true,(342311/1000000)⟩⟩, .regular ⟨.polynomial 30,[83, 80, 3],⟨areaIndex (1,3,9),true,(306621/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(306621/1000000)⟩, ⟨areaIndex (1,2,3),true,(342311/1000000)⟩, ⟨areaIndex (0,8,9),true,(315691/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(38009/100000)⟩, ⟨areaIndex (3,7,9),true,(120621/1000000)⟩, ⟨areaIndex (2,3,7),true,(60289/500000)⟩,
   ⟨areaIndex (1,2,8),false,(330093/500000)⟩, ⟨areaIndex (0,5,8),true,(19409/100000)⟩, ⟨areaIndex (0,4,8),true,(228249/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(125011/1000000)⟩, ⟨areaIndex (0,1,7),true,(2581/25000)⟩, ⟨areaIndex (0,7,8),true,(129691/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 5,[104, 22, 95, 84, 52],⟨areaIndex (0,3,7),true,(114649/1000000)⟩⟩, .regular ⟨.polynomial 31,[103, 80, 4, 22, 52],⟨areaIndex (0,2,5),true,(23057/125000)⟩⟩,
   .regular ⟨.polynomial 12,[87, 92, 24, 101, 86, 28, 58],⟨areaIndex (1,4,7),true,(249761/1000000)⟩⟩, .regular ⟨.polynomial 13,[76, 107, 93, 4, 99, 87, 53],⟨areaIndex (0,2,7),true,(129613/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[68, 108, 94, 89, 30, 88, 54],⟨areaIndex (0,4,7),true,(47929/200000)⟩⟩, .regular ⟨.polynomial 16,[81, 46, 79, 90, 28, 89, 60],⟨areaIndex (4,7,8),true,(153303/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 29, 74, 103, 100, 45, 55],⟨areaIndex (0,5,8),true,(99081/500000)⟩⟩, .regular ⟨.polynomial 18,[92, 81, 77, 21, 48, 83, 24],⟨areaIndex (2,3,7),true,(128309/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[88, 71, 80, 81, 47, 12, 28],⟨areaIndex (4,7,9),true,(12043/125000)⟩⟩, .regular ⟨.polynomial 33,[5, 8, 1],⟨areaIndex (0,2,3),true,(372571/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[104, 3, 78],⟨areaIndex (0,3,5),true,(192081/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 101, 15],⟨areaIndex (0,3,9),true,(32827/100000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(32827/100000)⟩, ⟨areaIndex (0,3,5),true,(192081/500000)⟩, ⟨areaIndex (0,2,3),true,(372571/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(12043/125000)⟩, ⟨areaIndex (2,3,7),true,(128309/1000000)⟩, ⟨areaIndex (0,5,8),true,(99081/500000)⟩,
   ⟨areaIndex (4,7,8),true,(153303/1000000)⟩, ⟨areaIndex (0,4,7),true,(47929/200000)⟩, ⟨areaIndex (0,2,7),true,(129613/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(249761/1000000)⟩, ⟨areaIndex (0,2,5),true,(23057/125000)⟩, ⟨areaIndex (0,3,7),true,(114649/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 21,[7, 102, 3],⟨areaIndex (0,4,9),true,(428989/1000000)⟩⟩, .regular ⟨.polynomial 23,[27, 97, 5],⟨areaIndex (1,2,3),true,(175021/500000)⟩⟩,
   .regular ⟨.polynomial 24,[90, 88, 8],⟨areaIndex (2,4,8),true,(339303/1000000)⟩⟩, .regular ⟨.polynomial 25,[85, 82, 9],⟨areaIndex (3,4,7),true,(339303/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(175021/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[29, 91, 28, 13, 5, 94, 82],⟨areaIndex (3,7,9),true,(15319/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[75, 88, 26, 112, 28, 102, 15],⟨areaIndex (1,7,8),true,(5587/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[76, 89, 27, 113, 9, 99],⟨areaIndex (2,3,8),true,(119687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[76, 2, 110, 19, 125, 6, 106],⟨areaIndex (1,2,7),true,(135187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, true⟩,[77, 3, 111, 20, 78, 69],⟨areaIndex (3,4,7),false,(633031/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[28, 96, 3, 1, 22, 99, 87],⟨areaIndex (3,7,9),true,(30773/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[73, 0, 104, 107, 32, 117, 25],⟨areaIndex (0,7,8),true,(28329/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(28329/200000)⟩, ⟨areaIndex (3,7,9),true,(30773/250000)⟩, ⟨areaIndex (3,4,7),false,(633031/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(135187/1000000)⟩, ⟨areaIndex (2,3,8),true,(119687/1000000)⟩, ⟨areaIndex (1,7,8),true,(5587/50000)⟩,
   ⟨areaIndex (3,7,9),true,(15319/125000)⟩, ⟨areaIndex (1,2,5),true,(175021/500000)⟩, ⟨areaIndex (3,4,7),true,(339303/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(339303/1000000)⟩, ⟨areaIndex (1,2,3),true,(175021/500000)⟩, ⟨areaIndex (0,4,9),true,(428989/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[73, 8, 100, 16, 129, 128, 127],⟨areaIndex (0,1,7),true,(103371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[74, 95, 10, 5, 130, 129, 128],⟨areaIndex (0,1,8),true,(125687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[75, 96, 11, 6, 123, 121],⟨areaIndex (0,4,8),true,(116161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[76, 97, 12, 7, 25, 16, 120],⟨areaIndex (0,5,8),true,(27243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[77, 98, 13, 8, 83, 82],⟨areaIndex (1,2,8),false,(329753/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 23, 96, 99, 109, 21],⟨areaIndex (2,3,8),true,(120807/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[124, 2, 98],⟨areaIndex (0,3,5),true,(50493/125000)⟩⟩, .regular ⟨.polynomial 28,[7, 121, 93],⟨areaIndex (0,8,9),true,(65529/200000)⟩⟩,
   .regular ⟨.polynomial 30,[116, 113, 9],⟨areaIndex (1,3,9),true,(77273/250000)⟩⟩, .regular ⟨.polynomial 5,[137, 17, 128, 117, 85],⟨areaIndex (0,3,7),true,(58007/500000)⟩⟩,
   .regular ⟨.polynomial 31,[136, 113, 3, 17, 85],⟨areaIndex (0,2,5),true,(207983/1000000)⟩⟩, .regular ⟨.polynomial 12,[120, 125, 19, 134, 119, 22, 91],⟨areaIndex (1,4,7),true,(25229/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(25229/100000)⟩, ⟨areaIndex (0,2,5),true,(207983/1000000)⟩, ⟨areaIndex (0,3,7),true,(58007/500000)⟩,
   ⟨areaIndex (1,3,9),true,(77273/250000)⟩, ⟨areaIndex (0,8,9),true,(65529/200000)⟩, ⟨areaIndex (0,3,5),true,(50493/125000)⟩,
   ⟨areaIndex (2,3,8),true,(120807/1000000)⟩, ⟨areaIndex (1,2,8),false,(329753/500000)⟩, ⟨areaIndex (0,5,8),true,(27243/125000)⟩,
   ⟨areaIndex (0,4,8),true,(116161/500000)⟩, ⟨areaIndex (0,1,8),true,(125687/1000000)⟩, ⟨areaIndex (0,1,7),true,(103371/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 14,[27, 140, 126, 121, 23, 120, 86],⟨areaIndex (0,4,7),true,(121039/500000)⟩⟩, .regular ⟨.polynomial 16,[113, 78, 111, 122, 22, 121, 92],⟨areaIndex (4,7,8),true,(77129/500000)⟩⟩,
   .regular ⟨.polynomial 18,[123, 112, 108, 17, 79, 114, 55],⟨areaIndex (2,3,7),true,(129189/1000000)⟩⟩, .regular ⟨.polynomial 32,[119, 102, 111, 112, 78, 16, 59],⟨areaIndex (4,7,9),true,(12083/125000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 130, 0],⟨areaIndex (0,4,9),true,(215871/500000)⟩⟩, .regular ⟨.polynomial 23,[20, 125, 2],⟨areaIndex (1,2,3),true,(5584/15625)⟩⟩,
   .regular ⟨.polynomial 24,[118, 116, 4],⟨areaIndex (2,4,8),true,(170129/500000)⟩⟩, .regular ⟨.polynomial 25,[113, 110, 5],⟨areaIndex (3,4,7),true,(170129/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(5584/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[102, 115, 18, 139, 20, 129, 9],⟨areaIndex (1,7,8),true,(56019/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[102, 23, 136, 12, 151, 4, 132],⟨areaIndex (1,2,7),true,(136391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, true⟩,[103, 24, 137, 13, 104, 95],⟨areaIndex (3,4,7),false,(1976/3125)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(1976/3125)⟩, ⟨areaIndex (1,2,7),true,(136391/1000000)⟩, ⟨areaIndex (1,7,8),true,(56019/500000)⟩,
   ⟨areaIndex (1,2,5),true,(5584/15625)⟩, ⟨areaIndex (3,4,7),true,(170129/500000)⟩, ⟨areaIndex (2,4,8),true,(170129/500000)⟩,
   ⟨areaIndex (1,2,3),true,(5584/15625)⟩, ⟨areaIndex (0,4,9),true,(215871/500000)⟩, ⟨areaIndex (4,7,9),true,(12083/125000)⟩,
   ⟨areaIndex (2,3,7),true,(129189/1000000)⟩, ⟨areaIndex (4,7,8),true,(77129/500000)⟩, ⟨areaIndex (0,4,7),true,(121039/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 122, 2, 1, 15, 125, 113],⟨areaIndex (3,7,9),true,(7717/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[99, 0, 130, 133, 23, 143, 17],⟨areaIndex (0,7,8),true,(36007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[99, 6, 126, 11, 155, 154, 153],⟨areaIndex (0,1,7),true,(12923/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[100, 121, 8, 21, 156, 155, 154],⟨areaIndex (0,1,8),true,(12579/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[101, 122, 9, 22, 149, 147],⟨areaIndex (0,4,8),true,(58217/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[102, 123, 10, 23, 18, 22, 146],⟨areaIndex (0,5,8),true,(228653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[103, 124, 11, 24, 109, 108],⟨areaIndex (1,2,8),false,(131883/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 17, 122, 125, 135, 16],⟨areaIndex (2,3,8),true,(7567/62500)⟩⟩,
   .regular ⟨.polynomial 0,[150, 2, 124],⟨areaIndex (0,3,5),true,(414653/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 147, 119],⟨areaIndex (0,8,9),true,(82507/250000)⟩⟩,
   .regular ⟨.polynomial 30,[142, 139, 9],⟨areaIndex (1,3,9),true,(9671/31250)⟩⟩, .regular ⟨.polynomial 5,[163, 15, 154, 143, 111],⟨areaIndex (0,3,7),true,(116197/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(116197/1000000)⟩, ⟨areaIndex (1,3,9),true,(9671/31250)⟩, ⟨areaIndex (0,8,9),true,(82507/250000)⟩,
   ⟨areaIndex (0,3,5),true,(414653/1000000)⟩, ⟨areaIndex (2,3,8),true,(7567/62500)⟩, ⟨areaIndex (1,2,8),false,(131883/200000)⟩,
   ⟨areaIndex (0,5,8),true,(228653/1000000)⟩, ⟨areaIndex (0,4,8),true,(58217/250000)⟩, ⟨areaIndex (0,1,8),true,(12579/100000)⟩,
   ⟨areaIndex (0,1,7),true,(12923/125000)⟩, ⟨areaIndex (0,7,8),true,(36007/250000)⟩, ⟨areaIndex (3,7,9),true,(7717/62500)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[162, 139, 3, 15, 111],⟨areaIndex (0,2,5),true,(5371/25000)⟩⟩, .regular ⟨.polynomial 12,[146, 151, 17, 160, 145, 20, 117],⟨areaIndex (1,4,7),true,(10117/40000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 166, 152, 147, 21, 146, 112],⟨areaIndex (0,4,7),true,(242691/1000000)⟩⟩, .regular ⟨.polynomial 16,[139, 104, 137, 148, 20, 147, 118],⟨areaIndex (4,7,8),true,(77193/500000)⟩⟩,
   .regular ⟨.polynomial 18,[149, 138, 134, 17, 105, 140, 81],⟨areaIndex (2,3,7),true,(129353/1000000)⟩⟩, .regular ⟨.polynomial 32,[145, 128, 137, 138, 104, 16, 85],⟨areaIndex (4,7,9),true,(96713/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 156, 0],⟨areaIndex (0,4,9),true,(108101/250000)⟩⟩, .regular ⟨.polynomial 23,[20, 151, 2],⟨areaIndex (1,2,3),true,(44843/125000)⟩⟩,
   .regular ⟨.polynomial 24,[144, 142, 4],⟨areaIndex (2,4,8),true,(170193/500000)⟩⟩, .regular ⟨.polynomial 25,[139, 136, 5],⟨areaIndex (3,4,7),true,(170193/500000)⟩⟩,
   .regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(44843/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[128, 141, 18, 165, 20, 155, 9],⟨areaIndex (1,7,8),true,(112111/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(112111/1000000)⟩, ⟨areaIndex (1,2,5),true,(44843/125000)⟩, ⟨areaIndex (3,4,7),true,(170193/500000)⟩,
   ⟨areaIndex (2,4,8),true,(170193/500000)⟩, ⟨areaIndex (1,2,3),true,(44843/125000)⟩, ⟨areaIndex (0,4,9),true,(108101/250000)⟩,
   ⟨areaIndex (4,7,9),true,(96713/1000000)⟩, ⟨areaIndex (2,3,7),true,(129353/1000000)⟩, ⟨areaIndex (4,7,8),true,(77193/500000)⟩,
   ⟨areaIndex (0,4,7),true,(242691/1000000)⟩, ⟨areaIndex (1,4,7),true,(10117/40000)⟩, ⟨areaIndex (0,2,5),true,(5371/25000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[128, 23, 162, 12, 177, 4, 158],⟨areaIndex (1,2,7),true,(17077/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, true⟩,[129, 24, 163, 13, 130, 121],⟨areaIndex (3,4,7),false,(25289/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 148, 2, 1, 15, 151, 139],⟨areaIndex (3,7,9),true,(123529/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[125, 0, 156, 159, 23, 169, 17],⟨areaIndex (0,7,8),true,(72247/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[125, 6, 152, 11, 181, 180, 179],⟨areaIndex (0,1,7),true,(51693/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[126, 147, 8, 21, 182, 181, 180],⟨areaIndex (0,1,8),true,(62903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[127, 148, 9, 22, 175, 173],⟨areaIndex (0,4,8),true,(232941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[128, 149, 10, 23, 18, 22, 172],⟨areaIndex (0,5,8),true,(233687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[129, 150, 11, 24, 135, 134],⟨areaIndex (1,2,8),false,(659403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[7, 17, 148, 151, 161, 16],⟨areaIndex (2,3,8),true,(60557/500000)⟩⟩,
   .regular ⟨.polynomial 0,[176, 2, 150],⟨areaIndex (0,3,5),true,(419687/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 173, 145],⟨areaIndex (0,8,9),true,(165247/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(165247/500000)⟩, ⟨areaIndex (0,3,5),true,(419687/1000000)⟩, ⟨areaIndex (2,3,8),true,(60557/500000)⟩,
   ⟨areaIndex (1,2,8),false,(659403/1000000)⟩, ⟨areaIndex (0,5,8),true,(233687/1000000)⟩, ⟨areaIndex (0,4,8),true,(232941/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(62903/500000)⟩, ⟨areaIndex (0,1,7),true,(51693/500000)⟩, ⟨areaIndex (0,7,8),true,(72247/500000)⟩,
   ⟨areaIndex (3,7,9),true,(123529/1000000)⟩, ⟨areaIndex (3,4,7),false,(25289/40000)⟩, ⟨areaIndex (1,2,7),true,(17077/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 30,[168, 165, 9],⟨areaIndex (1,3,9),true,(309529/1000000)⟩⟩, .regular ⟨.polynomial 5,[189, 15, 180, 169, 137],⟨areaIndex (0,3,7),true,(116221/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[188, 165, 3, 15, 137],⟨areaIndex (0,2,5),true,(217237/1000000)⟩⟩, .regular ⟨.polynomial 12,[172, 177, 17, 186, 171, 20, 143],⟨areaIndex (1,4,7),true,(126529/500000)⟩⟩,
   .regular ⟨.polynomial 14,[22, 192, 178, 173, 21, 172, 138],⟨areaIndex (0,4,7),true,(242829/1000000)⟩⟩, .regular ⟨.polynomial 16,[165, 130, 163, 174, 20, 173, 144],⟨areaIndex (4,7,8),true,(154403/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[175, 164, 160, 17, 131, 166, 107],⟨areaIndex (2,3,7),true,(16173/125000)⟩⟩, .regular ⟨.polynomial 32,[171, 154, 163, 164, 130, 16, 111],⟨areaIndex (4,7,9),true,(96721/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 182, 0],⟨areaIndex (0,4,9),true,(8651/20000)⟩⟩, .regular ⟨.polynomial 23,[20, 177, 2],⟨areaIndex (1,2,3),true,(359/1000)⟩⟩,
   .regular ⟨.polynomial 24,[170, 168, 4],⟨areaIndex (2,4,8),true,(340403/1000000)⟩⟩, .regular ⟨.polynomial 25,[165, 162, 5],⟨areaIndex (3,4,7),true,(340403/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(340403/1000000)⟩, ⟨areaIndex (2,4,8),true,(340403/1000000)⟩, ⟨areaIndex (1,2,3),true,(359/1000)⟩,
   ⟨areaIndex (0,4,9),true,(8651/20000)⟩, ⟨areaIndex (4,7,9),true,(96721/1000000)⟩, ⟨areaIndex (2,3,7),true,(16173/125000)⟩,
   ⟨areaIndex (4,7,8),true,(154403/1000000)⟩, ⟨areaIndex (0,4,7),true,(242829/1000000)⟩, ⟨areaIndex (1,4,7),true,(126529/500000)⟩,
   ⟨areaIndex (0,2,5),true,(217237/1000000)⟩, ⟨areaIndex (0,3,7),true,(116221/1000000)⟩, ⟨areaIndex (1,3,9),true,(309529/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 26,[2],⟨areaIndex (1,2,5),true,(359/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[154, 167, 18, 191, 20, 181, 9],⟨areaIndex (1,7,8),true,(56063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[154, 23, 188, 12, 203, 4, 184],⟨areaIndex (1,2,7),true,(68329/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,3,4, true⟩,[155, 24, 189, 13, 156, 147],⟨areaIndex (3,4,7),false,(158053/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 174, 2, 1, 15, 177, 165],⟨areaIndex (3,7,9),true,(61769/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[151, 0, 182, 185, 23, 195, 17],⟨areaIndex (0,7,8),true,(18073/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[151, 172, 7, 20, 207, 206, 205],⟨areaIndex (0,1,8),true,(7863/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[152, 173, 8, 21, 200, 198],⟨areaIndex (0,4,8),true,(4659/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[153, 174, 9, 22, 17, 21, 197],⟨areaIndex (0,5,8),true,(58987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,2, true⟩,[154, 175, 10, 23, 160, 159],⟨areaIndex (1,2,8),false,(659401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[6, 16, 173, 176, 186, 15],⟨areaIndex (2,3,8),true,(121121/1000000)⟩⟩, .regular ⟨.polynomial 0,[201, 2, 175],⟨areaIndex (0,3,5),true,(105487/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(105487/250000)⟩, ⟨areaIndex (2,3,8),true,(121121/1000000)⟩, ⟨areaIndex (1,2,8),false,(659401/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(58987/250000)⟩, ⟨areaIndex (0,4,8),true,(4659/20000)⟩, ⟨areaIndex (0,1,8),true,(7863/62500)⟩,
   ⟨areaIndex (0,7,8),true,(18073/125000)⟩, ⟨areaIndex (3,7,9),true,(61769/500000)⟩, ⟨areaIndex (3,4,7),false,(158053/250000)⟩,
   ⟨areaIndex (1,2,7),true,(68329/500000)⟩, ⟨areaIndex (1,7,8),true,(56063/500000)⟩, ⟨areaIndex (1,2,5),true,(359/1000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 28,[6, 198, 170],⟨areaIndex (0,8,9),true,(41323/125000)⟩⟩, .regular ⟨.polynomial 29,[10, 193, 18],⟨areaIndex (1,2,3),true,(179521/500000)⟩⟩,
   .regular ⟨.polynomial 30,[194, 191, 9],⟨areaIndex (1,3,9),true,(154769/500000)⟩⟩, .regular ⟨.polynomial 5,[215, 15, 206, 195, 163],⟨areaIndex (0,3,7),true,(1816/15625)⟩⟩,
   .regular ⟨.polynomial 31,[214, 191, 4, 15, 163],⟨areaIndex (0,2,5),true,(43633/200000)⟩⟩, .regular ⟨.polynomial 12,[198, 203, 17, 212, 197, 20, 169],⟨areaIndex (1,4,7),true,(50617/200000)⟩⟩,
   .regular ⟨.polynomial 13,[187, 218, 204, 4, 210, 198, 164],⟨areaIndex (0,2,7),true,(33171/250000)⟩⟩, .regular ⟨.polynomial 14,[23, 219, 205, 200, 22, 199, 165],⟨areaIndex (0,4,7),true,(242859/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[192, 157, 190, 201, 21, 200, 171],⟨areaIndex (4,7,8),true,(30881/200000)⟩⟩, .regular ⟨.polynomial 18,[202, 191, 187, 18, 158, 193, 134],⟨areaIndex (2,3,7),true,(12939/100000)⟩⟩,
   .regular ⟨.polynomial 32,[198, 181, 190, 191, 157, 17, 138],⟨areaIndex (4,7,9),true,(48361/500000)⟩⟩, .regular ⟨.polynomial 21,[3, 209, 0],⟨areaIndex (0,4,9),true,(432581/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(432581/1000000)⟩, ⟨areaIndex (4,7,9),true,(48361/500000)⟩, ⟨areaIndex (2,3,7),true,(12939/100000)⟩,
   ⟨areaIndex (4,7,8),true,(30881/200000)⟩, ⟨areaIndex (0,4,7),true,(242859/1000000)⟩, ⟨areaIndex (0,2,7),true,(33171/250000)⟩,
   ⟨areaIndex (1,4,7),true,(50617/200000)⟩, ⟨areaIndex (0,2,5),true,(43633/200000)⟩, ⟨areaIndex (0,3,7),true,(1816/15625)⟩,
   ⟨areaIndex (1,3,9),true,(154769/500000)⟩, ⟨areaIndex (1,2,3),true,(179521/500000)⟩, ⟨areaIndex (0,8,9),true,(41323/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 23,[21, 204, 2],⟨areaIndex (1,2,3),true,(44881/125000)⟩⟩, .regular ⟨.polynomial 24,[197, 195, 4],⟨areaIndex (2,4,8),true,(68081/200000)⟩⟩,
   .regular ⟨.polynomial 25,[192, 189, 5],⟨areaIndex (3,4,7),true,(68081/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[180, 193, 19, 217, 46, 207, 9],⟨areaIndex (1,7,8),true,(112129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[180, 23, 214, 12, 229, 3, 210],⟨areaIndex (1,2,7),true,(68333/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[19, 199, 1, 0, 14, 202, 190],⟨areaIndex (3,7,9),true,(123539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[176, 0, 207, 210, 23, 220, 17],⟨areaIndex (0,7,8),true,(144601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[176, 4, 203, 9, 232, 231, 230],⟨areaIndex (0,1,7),true,(103387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[177, 198, 6, 21, 15, 20, 221],⟨areaIndex (0,5,8),true,(118473/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 2, 203],⟨areaIndex (0,2,8),true,(74057/200000)⟩⟩,
   .regular ⟨.polynomial 0,[224, 1, 198],⟨areaIndex (0,3,5),true,(211473/500000)⟩⟩, .regular ⟨.polynomial 28,[4, 221, 193],⟨areaIndex (0,8,9),true,(330601/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(330601/1000000)⟩, ⟨areaIndex (0,3,5),true,(211473/500000)⟩, ⟨areaIndex (0,2,8),true,(74057/200000)⟩,
   ⟨areaIndex (0,5,8),true,(118473/500000)⟩, ⟨areaIndex (0,1,7),true,(103387/1000000)⟩, ⟨areaIndex (0,7,8),true,(144601/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(123539/1000000)⟩, ⟨areaIndex (1,2,7),true,(68333/500000)⟩, ⟨areaIndex (1,7,8),true,(112129/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(68081/200000)⟩, ⟨areaIndex (2,4,8),true,(68081/200000)⟩, ⟨areaIndex (1,2,3),true,(44881/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 30,[216, 213, 6],⟨areaIndex (1,3,9),true,(309539/1000000)⟩⟩, .regular ⟨.polynomial 5,[237, 10, 228, 217, 185],⟨areaIndex (0,3,7),true,(4649/40000)⟩⟩,
   .regular ⟨.polynomial 12,[219, 224, 11, 233, 218, 14, 190],⟨areaIndex (1,4,7),true,(25309/100000)⟩⟩, .regular ⟨.polynomial 16,[211, 176, 209, 220, 13, 219, 190],⟨areaIndex (4,7,8),true,(77203/500000)⟩⟩,
   .regular ⟨.polynomial 18,[221, 210, 206, 11, 177, 212, 153],⟨areaIndex (2,3,7),true,(129391/1000000)⟩⟩, .regular ⟨.polynomial 35,[234, 205, 15, 6, 7, 209, 157],⟨areaIndex (0,4,8),true,(116529/500000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 222, 1],⟨areaIndex (1,2,3),true,(359057/1000000)⟩⟩, .regular ⟨.polynomial 24,[215, 213, 3],⟨areaIndex (2,4,8),true,(170203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[197, 210, 2, 234, 12, 224, 5],⟨areaIndex (1,7,8),true,(11213/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,1,2, false⟩,[197, 15, 231, 7, 246, 2, 227],⟨areaIndex (1,2,7),true,(136667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[36, 216, 1, 0, 9, 219, 207],⟨areaIndex (3,7,9),true,(6177/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[193, 0, 224, 227, 40, 237, 11],⟨areaIndex (0,7,8),true,(36151/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(36151/250000)⟩, ⟨areaIndex (3,7,9),true,(6177/50000)⟩, ⟨areaIndex (1,2,7),true,(136667/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(11213/100000)⟩, ⟨areaIndex (2,4,8),true,(170203/500000)⟩, ⟨areaIndex (1,2,3),true,(359057/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(116529/500000)⟩, ⟨areaIndex (2,3,7),true,(129391/1000000)⟩, ⟨areaIndex (4,7,8),true,(77203/500000)⟩,
   ⟨areaIndex (1,4,7),true,(25309/100000)⟩, ⟨areaIndex (0,3,7),true,(4649/40000)⟩, ⟨areaIndex (1,3,9),true,(309539/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 36,[10, 234, 1],⟨areaIndex (0,3,9),true,(66553/200000)⟩⟩, .regular ⟨.polynomial 28,[1, 235, 207],⟨areaIndex (0,8,9),true,(82651/250000)⟩⟩,
   .regular ⟨.polynomial 29,[4, 230, 9],⟨areaIndex (1,2,3),true,(179529/500000)⟩⟩, .regular ⟨.polynomial 37,[5, 6, 221],⟨areaIndex (1,2,8),true,(341797/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[232, 229, 5],⟨areaIndex (1,3,9),true,(15477/50000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(15477/50000)⟩, ⟨areaIndex (1,2,8),true,(341797/1000000)⟩, ⟨areaIndex (1,2,3),true,(179529/500000)⟩,
   ⟨areaIndex (0,8,9),true,(82651/250000)⟩, ⟨areaIndex (0,3,9),true,(66553/200000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(66553/200000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(82651/250000)⟩, ⟨areaIndex (1,2,3),true,(179529/500000)⟩, ⟨areaIndex (1,2,4),false,(387941/500000)⟩,
   ⟨areaIndex (1,2,8),true,(341797/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(15477/50000)⟩, ⟨areaIndex (1,7,8),true,(11213/100000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(170203/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(6177/50000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state16.contains) = true := by decide +kernel
  intro e he
  exact hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpmmplhStage0
