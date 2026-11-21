module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rppmpmmmp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60869/500000),(263683/1000000)), ((59211/500000),(61481/125000)), ((469489/1000000),(881577/1000000)), ((42197/100000),(907/1000)), ((59211/500000),(61481/125000)), ((250383/500000),(192247/200000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((134801/500000),(673381/1000000)), ((14779/50000),(117109/200000)), ((42161/100000),(907/1000)), ((558353/1000000),(449877/500000)), ((71/100),(1)), ((60869/500000),(281007/500000))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (0,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (0,7,9) false, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(16019803/20000000)⟩, ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,4,5),false,(16812176719/31250000000)⟩,
   ⟨areaIndex (2,4,5),false,(343206983793/500000000000)⟩, ⟨areaIndex (2,3,4),false,(848928769/1000000000)⟩, ⟨areaIndex (1,5,9),false,(456979225369/500000000000)⟩,
   ⟨areaIndex (1,4,9),false,(440789/500000)⟩, ⟨areaIndex (1,4,5),false,(61481/125000)⟩, ⟨areaIndex (1,3,5),false,(95481238283/100000000000)⟩,
   ⟨areaIndex (1,3,4),false,(440789/500000)⟩, ⟨areaIndex (0,5,9),false,(839497/1000000)⟩, ⟨areaIndex (0,4,9),false,(439131/500000)⟩,
   ⟨areaIndex (0,3,5),false,(839497/1000000)⟩, ⟨areaIndex (0,3,4),false,(52669245381/62500000000)⟩, ⟨areaIndex (0,1,8),false,(17250335319/31250000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(107825314677/250000000000)⟩, ⟨areaIndex (2,3,4),true,(28287694613/100000000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(279/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(59211/500000)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,8),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(111307860587/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(32836702681/125000000000)⟩,
   ⟨areaIndex (0,1,9),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(59211/500000)⟩, ⟨areaIndex (0,1,3),true,(9830754619/62500000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (16019803/20000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (16812176719/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (343206983793/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (848928769/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (456979225369/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (440789/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (61481/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (95481238283/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (440789/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (839497/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (439131/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (839497/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (52669245381/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true false
      [((1),[1, 11]), ((-1),[0, 1]), ((1),[0, 10])] (17250335319/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (107825314677/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (28287694613/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (59211/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,5) true true
      [((-1),[2, 5]), ((1),[0, 2])] (111307860587/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (32836702681/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (59211/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (9830754619/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨8,1,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 7 1 3 4 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 7 0 3 4 8

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 8 2 3 5 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 7 0 3 4 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 7 9 0 3 4 5

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .affine (0,2,4,7)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,3,4,8)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,3,5,7)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,3,4,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (1,4,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (3,4,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,4,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((-1),[(0,1,8),(1,4,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 1) (b := 0) (c := 5) (d := 4) (e := 8) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms26 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation28 : Relation := .fan (0,1,8) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,8) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,3,5) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,3,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (1,2,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,4,8) 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (1,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,3,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (2,4,5) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,4,5) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (3,4,9) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨4,0,1,3,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨4,1,3,5,8⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 0 7 1 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .six 1 7 0 3 4 5

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 7 2 3 5 9

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 2 7 0 3 4 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 4 7 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,8)

def clause50 : Clause := [(relation50.index facts false).getD []]

def terms51 : SignedPoly := [((1),[(0,1,8),(0,3,8)]), ((-1023/1000),[(0,1,8)]), ((1023/1000),[(0,1,3)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 3) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms52 : SignedPoly := [((-1),[(2,5,9),(2,4,5)]), ((1156/625),[(2,5,9)]), ((-1156/625),[(2,4,9)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 2) (b := 9)
        (c := 3) (d := 4) (e := 5) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (2,3,9) false hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((38/125) : ℝ)^2 ≤ sarea (W 2) (W 9) (W 3) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (3,4,5) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 5) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (38/125)) (v := (66/125))
        (w := (66/125)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation53 : Relation := .fan (0,2,4) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨4,0,2,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (2,3,5,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 4 3 5 7 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 4 9 0 3 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .affine (0,3,7,8)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 1 2 3 9

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 0 7 1 2 3 4

def clause61 : Clause := [(relation61.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   clause51_holds S hs,
   clause52_holds S hs,
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 48, 23],⟨areaIndex (0,4,8),false,(117677/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 38, 24],⟨areaIndex (1,3,8),false,(254789/500000)⟩⟩,
   .regular ⟨.polynomial 2,[45, 42, 44, 43, 8],⟨areaIndex (1,2,3),true,(25661/250000)⟩⟩, .regular ⟨.polynomial 3,[62, 26, 51, 44, 16],⟨areaIndex (1,3,8),true,(61781/250000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 26, 54, 34, 8],⟨areaIndex (0,3,9),true,(162361/1000000)⟩⟩, .regular ⟨.polynomial 5,[53, 27, 0, 28, 18],⟨areaIndex (3,8,9),true,(6893/62500)⟩⟩,
   .regular ⟨.polynomial 6,[3, 28, 47, 36, 10],⟨areaIndex (1,3,9),true,(109761/1000000)⟩⟩, .regular ⟨.polynomial 7,[39, 28, 38, 30, 9],⟨areaIndex (2,3,8),true,(1929/15625)⟩⟩,
   .regular ⟨.polynomial 8,[66, 31, 58, 45, 17],⟨areaIndex (0,4,8),true,(3627/15625)⟩⟩, .regular ⟨.polynomial 9,[46, 30, 44, 32, 7],⟨areaIndex (4,5,8),true,(101837/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[51, 55, 33, 66, 47, 59, 8],⟨areaIndex (0,4,7),true,(194549/1000000)⟩⟩, .regular ⟨.polynomial 11,[61, 45, 34, 67, 59, 49, 10],⟨areaIndex (1,3,7),true,(105307/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(105307/500000)⟩, ⟨areaIndex (0,4,7),true,(194549/1000000)⟩, ⟨areaIndex (4,5,8),true,(101837/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(3627/15625)⟩, ⟨areaIndex (2,3,8),true,(1929/15625)⟩, ⟨areaIndex (1,3,9),true,(109761/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(6893/62500)⟩, ⟨areaIndex (0,3,9),true,(162361/1000000)⟩, ⟨areaIndex (1,3,8),true,(61781/250000)⟩,
   ⟨areaIndex (1,2,3),true,(25661/250000)⟩, ⟨areaIndex (1,3,8),false,(254789/500000)⟩, ⟨areaIndex (0,4,8),false,(117677/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 29, 38, 35, 42, 2, 12],⟨areaIndex (2,4,8),true,(47147/500000)⟩⟩, .regular ⟨.polynomial 13,[63, 28, 35, 59, 8, 31, 24],⟨areaIndex (3,5,7),true,(3757/31250)⟩⟩,
   .regular ⟨.polynomial 14,[64, 29, 38, 58, 61, 33, 26],⟨areaIndex (4,7,9),true,(29523/250000)⟩⟩, .regular ⟨.polynomial 15,[66, 4, 43],⟨areaIndex (0,2,4),true,(380549/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[29, 7, 39],⟨areaIndex (0,3,8),false,(25879/50000)⟩⟩, .regular ⟨.polynomial 17,[66, 63, 3],⟨areaIndex (0,3,5),true,(19139/62500)⟩⟩,
   .regular ⟨.polynomial 18,[27, 14, 41],⟨areaIndex (1,4,8),false,(270727/500000)⟩⟩, .regular ⟨.polynomial 19,[57, 52, 4],⟨areaIndex (1,4,9),true,(76023/250000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 7, 43],⟨areaIndex (2,3,4),true,(1243/4000)⟩⟩, .regular ⟨.polynomial 21,[44, 42, 11],⟨areaIndex (3,4,5),true,(287837/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[45, 16, 39],⟨areaIndex (3,4,9),true,(9259/31250)⟩⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [78, 4] ⟨areaIndex (0,1,4),true,(13133/100000)⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(13133/100000)⟩, ⟨areaIndex (3,4,9),true,(9259/31250)⟩, ⟨areaIndex (3,4,5),true,(287837/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(1243/4000)⟩, ⟨areaIndex (1,4,9),true,(76023/250000)⟩, ⟨areaIndex (1,4,8),false,(270727/500000)⟩,
   ⟨areaIndex (0,3,5),true,(19139/62500)⟩, ⟨areaIndex (0,3,8),false,(25879/50000)⟩, ⟨areaIndex (0,2,4),true,(380549/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(29523/250000)⟩, ⟨areaIndex (3,5,7),true,(3757/31250)⟩, ⟨areaIndex (2,4,8),true,(47147/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2],⟨areaIndex (2,3,5),false,(712163/1000000)⟩⟩, .regular ⟨.polynomial 25,[54],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,8), 7,3,4, false⟩,[40, 60, 71, 82, 76, 67, 49],⟨areaIndex (3,4,7),true,(147753/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,2, false⟩,[40, 0, 16, 76, 80, 11],⟨areaIndex (0,2,7),true,(51321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[41, 1, 17, 77, 88, 25, 71],⟨areaIndex (1,2,7),true,(115753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,9, false⟩,[42, 2, 18, 78, 83, 22, 9],⟨areaIndex (1,7,9),true,(24033/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[43, 53, 21, 78, 6, 39],⟨areaIndex (1,4,8),false,(477927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,5, false⟩,[44, 54, 22, 79, 88, 39, 38],⟨areaIndex (1,5,8),false,(342951/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[45, 55, 23, 80, 85, 11],⟨areaIndex (2,3,8),true,(4121/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,5, false⟩,[46, 56, 24, 81, 85, 8, 36],⟨areaIndex (2,5,8),false,(306381/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[47, 57, 25, 82, 29, 11],⟨areaIndex (3,8,9),true,(116011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[18, 55, 80, 84, 82, 13, 25],⟨areaIndex (4,5,7),true,(32399/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(32399/250000)⟩, ⟨areaIndex (3,8,9),true,(116011/1000000)⟩, ⟨areaIndex (2,5,8),false,(306381/500000)⟩,
   ⟨areaIndex (2,3,8),true,(4121/31250)⟩, ⟨areaIndex (1,5,8),false,(342951/500000)⟩, ⟨areaIndex (1,4,8),false,(477927/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(24033/200000)⟩, ⟨areaIndex (1,2,7),true,(115753/1000000)⟩, ⟨areaIndex (0,2,7),true,(51321/500000)⟩,
   ⟨areaIndex (3,4,7),true,(147753/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(712163/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[46, 51, 80, 82, 86, 14, 13],⟨areaIndex (3,4,7),true,(41721/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[47, 52, 81, 83, 85, 58, 2],⟨areaIndex (3,7,8),true,(58077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[47, 1, 76, 26, 95, 20, 85],⟨areaIndex (0,5,7),true,(115493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[48, 62, 76, 35, 98, 52],⟨areaIndex (0,3,8),false,(470517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[49, 63, 77, 36, 79, 18],⟨areaIndex (4,5,8),true,(51793/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[49, 27, 77, 29, 83, 71, 67],⟨areaIndex (2,7,9),true,(33507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,2,3, false⟩,[10, 58, 76, 78, 39, 73, 9],⟨areaIndex (2,3,7),true,(2362/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[48, 58, 13, 79, 80, 2, 60],⟨areaIndex (4,7,8),true,(56659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[10, 60, 69, 71, 104, 101, 99],⟨areaIndex (0,1,7),true,(121229/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[47, 4, 66, 68, 20, 48],⟨areaIndex (2,5,8),false,(146151/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[47, 63, 11, 69, 3, 74, 4],⟨areaIndex (2,7,8),true,(26573/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[48, 64, 12, 70, 33, 11, 62],⟨areaIndex (5,7,8),true,(20553/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(20553/200000)⟩, ⟨areaIndex (2,7,8),true,(26573/250000)⟩, ⟨areaIndex (2,5,8),false,(146151/250000)⟩,
   ⟨areaIndex (0,1,7),true,(121229/1000000)⟩, ⟨areaIndex (4,7,8),true,(56659/500000)⟩, ⟨areaIndex (2,3,7),true,(2362/15625)⟩,
   ⟨areaIndex (2,7,9),true,(33507/250000)⟩, ⟨areaIndex (4,5,8),true,(51793/500000)⟩, ⟨areaIndex (0,3,8),false,(470517/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(115493/1000000)⟩, ⟨areaIndex (3,7,8),true,(58077/500000)⟩, ⟨areaIndex (3,4,7),true,(41721/125000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 26,[93, 4],⟨areaIndex (0,3,4),true,(44573/62500)⟩⟩, .regular ⟨.polynomial 27,[83, 11],⟨areaIndex (1,3,4),true,(179001/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 95, 84],⟨areaIndex (0,1,8),true,(307229/1000000)⟩⟩, .regular ⟨.polynomial 29,[23, 96, 4],⟨areaIndex (0,2,8),true,(150967/500000)⟩⟩,
   .regular ⟨.polynomial 30,[101, 13, 38],⟨areaIndex (0,3,5),true,(328717/1000000)⟩⟩, .regular ⟨.polynomial 31,[102, 98, 15],⟨areaIndex (0,3,8),true,(151077/500000)⟩⟩,
   .regular ⟨.polynomial 32,[25, 92, 82],⟨areaIndex (1,2,4),true,(301753/1000000)⟩⟩, .regular ⟨.polynomial 33,[93, 89, 11],⟨areaIndex (1,4,8),true,(149659/500000)⟩⟩,
   .regular ⟨.polynomial 34,[94, 26, 41],⟨areaIndex (1,4,9),true,(331257/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 44, 80],⟨areaIndex (2,3,4),true,(159583/500000)⟩⟩,
   .regular ⟨.polynomial 36,[86, 85, 22],⟨areaIndex (2,4,5),true,(78899/250000)⟩⟩, .regular ⟨.polynomial 37,[86, 17, 74],⟨areaIndex (2,5,9),true,(80007/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(80007/250000)⟩, ⟨areaIndex (2,4,5),true,(78899/250000)⟩, ⟨areaIndex (2,3,4),true,(159583/500000)⟩,
   ⟨areaIndex (1,4,9),true,(331257/1000000)⟩, ⟨areaIndex (1,4,8),true,(149659/500000)⟩, ⟨areaIndex (1,2,4),true,(301753/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(151077/500000)⟩, ⟨areaIndex (0,3,5),true,(328717/1000000)⟩, ⟨areaIndex (0,2,8),true,(150967/500000)⟩,
   ⟨areaIndex (0,1,8),true,(307229/1000000)⟩, ⟨areaIndex (1,3,4),true,(179001/250000)⟩, ⟨areaIndex (0,3,4),true,(44573/62500)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 38,[83, 81, 19],⟨areaIndex (3,4,5),true,(144793/500000)⟩⟩, .regular ⟨.polynomial 39,[84, 26, 78],⟨areaIndex (3,4,9),true,(302011/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[115, 107, 10, 111, 22],⟨areaIndex (0,2,7),true,(111601/1000000)⟩⟩, .regular ⟨.polynomial 2,[8, 56, 105, 13, 69],⟨areaIndex (1,2,3),true,(56551/500000)⟩⟩,
   .regular ⟨.polynomial 41,[117, 87, 10, 6, 77],⟨areaIndex (2,3,8),true,(143427/1000000)⟩⟩, .regular ⟨.polynomial 4,[118, 3, 16, 95, 39],⟨areaIndex (0,3,9),true,(101013/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 4, 0, 89, 79],⟨areaIndex (3,8,9),true,(130581/1000000)⟩⟩, .regular ⟨.polynomial 6,[3, 5, 17, 97, 41],⟨areaIndex (1,3,9),true,(139731/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[99, 6, 98, 7, 42],⟨areaIndex (3,5,9),true,(43603/200000)⟩⟩, .regular ⟨.polynomial 43,[45, 8, 116, 19, 82],⟨areaIndex (1,4,5),true,(124147/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[46, 93, 21, 14, 79],⟨areaIndex (0,4,8),true,(31999/125000)⟩⟩, .regular ⟨.polynomial 44,[1, 94, 15, 10, 80],⟨areaIndex (4,5,8),true,(55709/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(55709/500000)⟩, ⟨areaIndex (0,4,8),true,(31999/125000)⟩, ⟨areaIndex (1,4,5),true,(124147/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(43603/200000)⟩, ⟨areaIndex (1,3,9),true,(139731/1000000)⟩, ⟨areaIndex (3,8,9),true,(130581/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(101013/500000)⟩, ⟨areaIndex (2,3,8),true,(143427/1000000)⟩, ⟨areaIndex (1,2,3),true,(56551/500000)⟩,
   ⟨areaIndex (0,2,7),true,(111601/1000000)⟩, ⟨areaIndex (3,4,9),true,(302011/1000000)⟩, ⟨areaIndex (3,4,5),true,(144793/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 10,[22, 117, 95, 27, 16, 121, 70],⟨areaIndex (0,4,7),true,(8297/40000)⟩⟩, .regular ⟨.polynomial 45,[11, 28, 16, 122, 5, 0, 82],⟨areaIndex (0,7,9),true,(13669/125000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 29, 121, 62, 21, 112, 87],⟨areaIndex (1,5,7),true,(50589/500000)⟩⟩, .regular ⟨.polynomial 11,[26, 109, 98, 30, 21, 113, 74],⟨areaIndex (1,3,7),true,(224553/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 47, 16, 0, 106, 1, 51],⟨areaIndex (1,7,9),true,(37389/250000)⟩⟩, .regular ⟨.polynomial 48,[28, 35, 15, 14, 11, 105, 88],⟨areaIndex (2,3,7),true,(168603/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[9, 106, 18, 41, 108, 42, 53],⟨areaIndex (4,7,9),true,(9769/50000)⟩⟩, .regular ⟨.polynomial 12,[110, 96, 19, 102, 109, 7, 79],⟨areaIndex (2,4,8),true,(10017/100000)⟩⟩,
   .regular ⟨.polynomial 13,[31, 95, 18, 41, 14, 44, 91],⟨areaIndex (3,5,7),true,(145043/1000000)⟩⟩, .regular ⟨.polynomial 15,[18, 8, 109],⟨areaIndex (0,2,4),true,(206013/500000)⟩⟩,
   .regular ⟨.polynomial 50,[19, 127, 35],⟨areaIndex (0,2,8),true,(310893/1000000)⟩⟩, .regular ⟨.polynomial 16,[96, 29, 106],⟨areaIndex (0,4,8),false,(223777/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),false,(223777/500000)⟩, ⟨areaIndex (0,2,8),true,(310893/1000000)⟩, ⟨areaIndex (0,2,4),true,(206013/500000)⟩,
   ⟨areaIndex (3,5,7),true,(145043/1000000)⟩, ⟨areaIndex (2,4,8),true,(10017/100000)⟩, ⟨areaIndex (4,7,9),true,(9769/50000)⟩,
   ⟨areaIndex (2,3,7),true,(168603/1000000)⟩, ⟨areaIndex (1,7,9),true,(37389/250000)⟩, ⟨areaIndex (1,3,7),true,(224553/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(50589/500000)⟩, ⟨areaIndex (0,7,9),true,(13669/125000)⟩, ⟨areaIndex (0,4,7),true,(8297/40000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 17,[133, 45, 3],⟨areaIndex (0,3,5),true,(5524/15625)⟩⟩, .regular ⟨.polynomial 18,[94, 29, 108],⟨areaIndex (1,3,8),false,(24463/50000)⟩⟩,
   .regular ⟨.polynomial 19,[124, 9, 7],⟨areaIndex (1,4,9),true,(27371/62500)⟩⟩, .regular ⟨.polynomial 20,[22, 7, 110],⟨areaIndex (2,3,4),true,(336597/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[111, 109, 16],⟨areaIndex (3,4,5),true,(148709/500000)⟩⟩, .regular ⟨.polynomial 22,[112, 22, 106],⟨areaIndex (3,4,9),true,(316581/1000000)⟩⟩,
   .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [39, 50] ⟨areaIndex (0,1,3),true,(82961/500000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [40, 60] ⟨areaIndex (0,1,4),true,(163697/1000000)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(351291/500000)⟩⟩, .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,5),false,(663403/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[35],⟨areaIndex (2,3,4),false,(171101/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[108, 58, 22, 144, 155, 31, 40],⟨areaIndex (1,2,7),true,(24197/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(24197/200000)⟩, ⟨areaIndex (2,3,4),false,(171101/250000)⟩, ⟨areaIndex (2,4,5),false,(663403/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(351291/500000)⟩, ⟨areaIndex (0,1,4),true,(163697/1000000)⟩, ⟨areaIndex (0,1,3),true,(82961/500000)⟩,
   ⟨areaIndex (3,4,9),true,(316581/1000000)⟩, ⟨areaIndex (3,4,5),true,(148709/500000)⟩, ⟨areaIndex (2,3,4),true,(336597/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(27371/62500)⟩, ⟨areaIndex (1,3,8),false,(24463/50000)⟩, ⟨areaIndex (0,3,5),true,(5524/15625)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[109, 119, 25, 42, 5, 46],⟨areaIndex (1,3,8),true,(55007/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[110, 120, 26, 43, 5, 106],⟨areaIndex (1,4,8),false,(450133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[111, 121, 27, 44, 151, 10],⟨areaIndex (2,3,8),true,(149677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[112, 122, 28, 45, 17, 4],⟨areaIndex (2,4,8),false,(31801/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[113, 123, 29, 46, 34, 10],⟨areaIndex (3,8,9),true,(27161/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[61, 63, 146, 150, 154, 18],⟨areaIndex (0,2,7),true,(28343/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[62, 64, 147, 151, 149, 13, 30],⟨areaIndex (4,5,7),true,(34261/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[113, 118, 29, 64, 54, 14, 13],⟨areaIndex (3,4,7),true,(346111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[114, 119, 30, 65, 50, 125, 3],⟨areaIndex (3,7,8),true,(122059/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[114, 1, 143, 29, 162, 20, 152],⟨areaIndex (0,5,7),true,(30121/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[115, 129, 50, 9, 15, 119],⟨areaIndex (0,3,8),false,(90037/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[116, 130, 51, 10, 37, 18],⟨areaIndex (4,5,8),true,(114077/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(114077/1000000)⟩, ⟨areaIndex (0,3,8),false,(90037/200000)⟩, ⟨areaIndex (0,5,7),true,(30121/250000)⟩,
   ⟨areaIndex (3,7,8),true,(122059/1000000)⟩, ⟨areaIndex (3,4,7),true,(346111/1000000)⟩, ⟨areaIndex (4,5,7),true,(34261/250000)⟩,
   ⟨areaIndex (0,2,7),true,(28343/250000)⟩, ⟨areaIndex (3,8,9),true,(27161/200000)⟩, ⟨areaIndex (2,4,8),false,(31801/100000)⟩,
   ⟨areaIndex (2,3,8),true,(149677/1000000)⟩, ⟨areaIndex (1,4,8),false,(450133/1000000)⟩, ⟨areaIndex (1,3,8),true,(55007/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[116, 27, 33, 32, 150, 138, 48],⟨areaIndex (2,7,9),true,(18299/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[114, 124, 32, 34, 53, 1, 126],⟨areaIndex (4,7,8),true,(58721/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[64, 62, 63, 137, 170, 167, 59],⟨areaIndex (0,1,7),true,(127079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[113, 3, 132, 134, 18, 17],⟨areaIndex (2,5,8),false,(574357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[113, 129, 11, 135, 34, 140, 3],⟨areaIndex (2,7,8),true,(55143/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[114, 130, 12, 136, 32, 10, 128],⟨areaIndex (5,7,8),true,(6787/62500)⟩⟩,
   .support 52 ⟨areaIndex (2,5,9), areaIndex (2,4,5), areaIndex (2,4,9), (1156/625)⟩ [54, 20] ⟨areaIndex (2,4,9),true,(102621/500000)⟩, .regular ⟨.polynomial 26,[160, 5],⟨areaIndex (0,3,4),true,(179323/250000)⟩⟩,
   .regular ⟨.polynomial 27,[150, 11],⟨areaIndex (1,3,4),true,(721909/1000000)⟩⟩, .regular ⟨.polynomial 28,[6, 162, 151],⟨areaIndex (0,1,8),true,(313079/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 45, 146],⟨areaIndex (0,2,4),true,(413797/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 164, 6],⟨areaIndex (0,2,8),true,(158329/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(158329/500000)⟩, ⟨areaIndex (0,2,4),true,(413797/1000000)⟩, ⟨areaIndex (0,1,8),true,(313079/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(721909/1000000)⟩, ⟨areaIndex (0,3,4),true,(179323/250000)⟩, ⟨areaIndex (2,4,9),true,(102621/500000)⟩,
   ⟨areaIndex (5,7,8),true,(6787/62500)⟩, ⟨areaIndex (2,7,8),true,(55143/500000)⟩, ⟨areaIndex (2,5,8),false,(574357/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(127079/1000000)⟩, ⟨areaIndex (4,7,8),true,(58721/500000)⟩, ⟨areaIndex (2,7,9),true,(18299/125000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 30,[169, 14, 39],⟨areaIndex (0,3,5),true,(358527/1000000)⟩⟩, .regular ⟨.polynomial 31,[170, 166, 16],⟨areaIndex (0,3,8),true,(308059/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 160, 150],⟨areaIndex (1,2,4),true,(61397/200000)⟩⟩, .regular ⟨.polynomial 33,[161, 157, 13],⟨areaIndex (1,4,8),true,(151721/500000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 44, 147],⟨areaIndex (2,3,4),true,(342847/1000000)⟩⟩, .regular ⟨.polynomial 36,[153, 152, 22],⟨areaIndex (2,4,5),true,(80761/250000)⟩⟩,
   .regular ⟨.polynomial 37,[153, 17, 141],⟨areaIndex (2,5,9),true,(41549/125000)⟩⟩, .regular ⟨.polynomial 38,[150, 148, 19],⟨areaIndex (3,4,5),true,(300077/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[151, 27, 145],⟨areaIndex (3,4,9),true,(64361/200000)⟩⟩, .regular ⟨.polynomial 40,[182, 174, 9, 178, 22],⟨areaIndex (0,2,7),true,(119683/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 62, 172, 13, 136],⟨areaIndex (1,2,3),true,(124813/1000000)⟩⟩, .regular ⟨.polynomial 41,[184, 154, 9, 6, 144],⟨areaIndex (2,3,8),true,(154321/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(154321/1000000)⟩, ⟨areaIndex (1,2,3),true,(124813/1000000)⟩, ⟨areaIndex (0,2,7),true,(119683/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(64361/200000)⟩, ⟨areaIndex (3,4,5),true,(300077/1000000)⟩, ⟨areaIndex (2,5,9),true,(41549/125000)⟩,
   ⟨areaIndex (2,4,5),true,(80761/250000)⟩, ⟨areaIndex (2,3,4),true,(342847/1000000)⟩, ⟨areaIndex (1,4,8),true,(151721/500000)⟩,
   ⟨areaIndex (1,2,4),true,(61397/200000)⟩, ⟨areaIndex (0,3,8),true,(308059/1000000)⟩, ⟨areaIndex (0,3,5),true,(358527/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 4,[185, 3, 16, 162, 37],⟨areaIndex (0,3,9),true,(110493/500000)⟩⟩, .regular ⟨.polynomial 5,[11, 4, 0, 156, 146],⟨areaIndex (3,8,9),true,(71013/500000)⟩⟩,
   .regular ⟨.polynomial 6,[3, 5, 17, 164, 39],⟨areaIndex (1,3,9),true,(156783/1000000)⟩⟩, .regular ⟨.polynomial 42,[166, 6, 165, 7, 40],⟨areaIndex (3,5,9),true,(60893/250000)⟩⟩,
   .regular ⟨.polynomial 43,[44, 8, 183, 19, 149],⟨areaIndex (1,4,5),true,(137959/1000000)⟩⟩, .regular ⟨.polynomial 8,[45, 160, 21, 13, 146],⟨areaIndex (0,4,8),true,(264163/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 155, 0, 23, 149],⟨areaIndex (2,4,8),true,(105549/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 162, 15, 11, 148],⟨areaIndex (4,5,8),true,(117841/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 185, 163, 29, 16, 189, 54],⟨areaIndex (0,4,7),true,(219057/1000000)⟩⟩, .regular ⟨.polynomial 45,[12, 30, 54, 190, 6, 0, 150],⟨areaIndex (0,7,9),true,(16443/125000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 31, 189, 66, 21, 180, 155],⟨areaIndex (1,5,7),true,(54799/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 177, 166, 32, 21, 181, 59],⟨areaIndex (1,3,7),true,(23947/100000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(23947/100000)⟩, ⟨areaIndex (1,5,7),true,(54799/500000)⟩, ⟨areaIndex (0,7,9),true,(16443/125000)⟩,
   ⟨areaIndex (0,4,7),true,(219057/1000000)⟩, ⟨areaIndex (4,5,8),true,(117841/1000000)⟩, ⟨areaIndex (2,4,8),true,(105549/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(264163/1000000)⟩, ⟨areaIndex (1,4,5),true,(137959/1000000)⟩, ⟨areaIndex (3,5,9),true,(60893/250000)⟩,
   ⟨areaIndex (1,3,9),true,(156783/1000000)⟩, ⟨areaIndex (3,8,9),true,(71013/500000)⟩, ⟨areaIndex (0,3,9),true,(110493/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 47,[8, 48, 17, 0, 174, 1, 51],⟨areaIndex (1,7,9),true,(10609/62500)⟩⟩, .regular ⟨.polynomial 48,[29, 36, 16, 15, 12, 173, 156],⟨areaIndex (2,3,7),true,(93407/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 174, 19, 42, 176, 43, 53],⟨areaIndex (4,7,9),true,(214127/1000000)⟩⟩, .regular ⟨.polynomial 12,[178, 164, 20, 170, 177, 7, 47],⟨areaIndex (3,5,9),true,(257799/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[32, 163, 19, 42, 15, 45, 159],⟨areaIndex (3,5,7),true,(19323/125000)⟩⟩, .regular ⟨.polynomial 15,[19, 8, 177],⟨areaIndex (0,2,4),true,(21587/50000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 195, 37],⟨areaIndex (0,2,8),true,(322969/1000000)⟩⟩, .regular ⟨.polynomial 16,[164, 29, 174],⟨areaIndex (0,4,8),false,(441649/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[201, 46, 3],⟨areaIndex (0,3,5),true,(92017/250000)⟩⟩, .regular ⟨.polynomial 18,[162, 29, 176],⟨areaIndex (1,3,8),false,(30321/62500)⟩⟩,
   .regular ⟨.polynomial 19,[192, 9, 7],⟨areaIndex (1,4,9),true,(476871/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 16, 178],⟨areaIndex (2,3,4),true,(35287/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(35287/100000)⟩, ⟨areaIndex (1,4,9),true,(476871/1000000)⟩, ⟨areaIndex (1,3,8),false,(30321/62500)⟩,
   ⟨areaIndex (0,3,5),true,(92017/250000)⟩, ⟨areaIndex (0,4,8),false,(441649/1000000)⟩, ⟨areaIndex (0,2,8),true,(322969/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(21587/50000)⟩, ⟨areaIndex (3,5,7),true,(19323/125000)⟩, ⟨areaIndex (3,5,9),true,(257799/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(214127/1000000)⟩, ⟨areaIndex (2,3,7),true,(93407/500000)⟩, ⟨areaIndex (1,7,9),true,(10609/62500)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 55,[10, 183, 7],⟨areaIndex (2,3,5),true,(217199/500000)⟩⟩, .regular ⟨.polynomial 21,[180, 178, 17],⟨areaIndex (3,4,5),true,(303841/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[181, 24, 175],⟨areaIndex (3,4,9),true,(164013/500000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 52] ⟨areaIndex (0,1,3),true,(21913/125000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 62] ⟨areaIndex (0,1,4),true,(4383/25000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(696159/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(64713/100000)⟩⟩, .regular ⟨.polynomial 25,[37],⟨areaIndex (2,3,4),false,(169239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[177, 187, 26, 42, 4, 47],⟨areaIndex (1,3,8),true,(141623/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[178, 188, 27, 43, 4, 174],⟨areaIndex (1,4,8),false,(442673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[179, 189, 28, 44, 219, 10],⟨areaIndex (2,3,8),true,(31597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[180, 190, 29, 45, 17, 3],⟨areaIndex (2,4,8),false,(61427/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(61427/200000)⟩, ⟨areaIndex (2,3,8),true,(31597/200000)⟩, ⟨areaIndex (1,4,8),false,(442673/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(141623/500000)⟩, ⟨areaIndex (2,3,4),false,(169239/250000)⟩, ⟨areaIndex (2,4,5),false,(64713/100000)⟩,
   ⟨areaIndex (2,3,5),false,(696159/1000000)⟩, ⟨areaIndex (0,1,4),true,(4383/25000)⟩, ⟨areaIndex (0,1,3),true,(21913/125000)⟩,
   ⟨areaIndex (3,4,9),true,(164013/500000)⟩, ⟨areaIndex (3,4,5),true,(303841/1000000)⟩, ⟨areaIndex (2,3,5),true,(217199/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[181, 191, 30, 46, 35, 9],⟨areaIndex (3,8,9),true,(1443/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[62, 64, 214, 218, 222, 18],⟨areaIndex (0,2,7),true,(120987/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[63, 65, 215, 219, 217, 12, 30],⟨areaIndex (4,5,7),true,(141687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[182, 24, 29, 30, 231, 48, 213],⟨areaIndex (1,2,7),true,(2501/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[182, 187, 30, 66, 56, 14, 13],⟨areaIndex (3,4,7),true,(176557/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[183, 188, 31, 67, 51, 194, 4],⟨areaIndex (3,7,8),true,(62093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[183, 1, 212, 30, 231, 21, 221],⟨areaIndex (0,5,7),true,(122017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[184, 198, 51, 10, 15, 188],⟨areaIndex (0,3,8),false,(445253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[185, 199, 52, 11, 39, 18],⟨areaIndex (4,5,8),true,(3723/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[185, 28, 34, 33, 219, 207, 50],⟨areaIndex (2,7,9),true,(1913/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 68, 212, 216, 43, 19, 9],⟨areaIndex (3,7,9),true,(18621/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[184, 194, 34, 36, 55, 2, 196],⟨areaIndex (4,7,8),true,(119267/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(119267/1000000)⟩, ⟨areaIndex (3,7,9),true,(18621/100000)⟩, ⟨areaIndex (2,7,9),true,(1913/12500)⟩,
   ⟨areaIndex (4,5,8),true,(3723/31250)⟩, ⟨areaIndex (0,3,8),false,(445253/1000000)⟩, ⟨areaIndex (0,5,7),true,(122017/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(62093/500000)⟩, ⟨areaIndex (3,4,7),true,(176557/500000)⟩, ⟨areaIndex (1,2,7),true,(2501/20000)⟩,
   ⟨areaIndex (4,5,7),true,(141687/1000000)⟩, ⟨areaIndex (0,2,7),true,(120987/1000000)⟩, ⟨areaIndex (3,8,9),true,(1443/10000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 207, 240, 237, 62],⟨areaIndex (0,1,7),true,(25727/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[183, 4, 202, 204, 19, 18],⟨areaIndex (2,5,8),false,(283671/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[183, 199, 13, 205, 36, 210, 4],⟨areaIndex (2,7,8),true,(113617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[184, 200, 14, 206, 34, 12, 198],⟨areaIndex (5,7,8),true,(891/8000)⟩⟩,
   .regular ⟨.polynomial 26,[229, 4],⟨areaIndex (0,3,4),true,(719117/1000000)⟩⟩, .regular ⟨.polynomial 27,[219, 11],⟨areaIndex (1,3,4),true,(181009/250000)⟩⟩,
   .regular ⟨.polynomial 28,[5, 231, 220],⟨areaIndex (0,1,8),true,(62927/200000)⟩⟩, .regular ⟨.polynomial 53,[17, 46, 215],⟨areaIndex (0,2,4),true,(108261/250000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 233, 5],⟨areaIndex (0,2,8),true,(81901/250000)⟩⟩, .regular ⟨.polynomial 30,[238, 14, 40],⟨areaIndex (0,3,5),true,(369601/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[239, 235, 16],⟨areaIndex (0,3,8),true,(155093/500000)⟩⟩, .regular ⟨.polynomial 32,[19, 229, 219],⟨areaIndex (1,2,4),true,(6221/20000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(6221/20000)⟩, ⟨areaIndex (0,3,8),true,(155093/500000)⟩, ⟨areaIndex (0,3,5),true,(369601/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(81901/250000)⟩, ⟨areaIndex (0,2,4),true,(108261/250000)⟩, ⟨areaIndex (0,1,8),true,(62927/200000)⟩,
   ⟨areaIndex (1,3,4),true,(181009/250000)⟩, ⟨areaIndex (0,3,4),true,(719117/1000000)⟩, ⟨areaIndex (5,7,8),true,(891/8000)⟩,
   ⟨areaIndex (2,7,8),true,(113617/1000000)⟩, ⟨areaIndex (2,5,8),false,(283671/500000)⟩, ⟨areaIndex (0,1,7),true,(25727/200000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 33,[230, 226, 12],⟨areaIndex (1,4,8),true,(305267/1000000)⟩⟩, .regular ⟨.polynomial 35,[26, 54, 216],⟨areaIndex (2,3,4),true,(178267/500000)⟩⟩,
   .regular ⟨.polynomial 36,[222, 221, 23],⟨areaIndex (2,4,5),true,(327687/1000000)⟩⟩, .regular ⟨.polynomial 37,[222, 17, 210],⟨areaIndex (2,5,9),true,(2119/6250)⟩⟩,
   .regular ⟨.polynomial 38,[219, 217, 19],⟨areaIndex (3,4,5),true,(19071/62500)⟩⟩, .regular ⟨.polynomial 39,[220, 28, 214],⟨areaIndex (3,4,9),true,(3303/10000)⟩⟩,
   .regular ⟨.polynomial 40,[251, 243, 9, 247, 22],⟨areaIndex (0,2,7),true,(24659/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 64, 241, 13, 205],⟨areaIndex (1,2,3),true,(65849/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 4, 230, 5, 38],⟨areaIndex (2,4,9),true,(217413/1000000)⟩⟩, .regular ⟨.polynomial 41,[254, 224, 10, 7, 214],⟨areaIndex (2,3,8),true,(5007/31250)⟩⟩,
   .regular ⟨.polynomial 4,[255, 4, 17, 232, 38],⟨areaIndex (0,3,9),true,(45393/200000)⟩⟩, .regular ⟨.polynomial 5,[12, 5, 0, 226, 216],⟨areaIndex (3,8,9),true,(1173/8000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(1173/8000)⟩, ⟨areaIndex (0,3,9),true,(45393/200000)⟩, ⟨areaIndex (2,3,8),true,(5007/31250)⟩,
   ⟨areaIndex (2,4,9),true,(217413/1000000)⟩, ⟨areaIndex (1,2,3),true,(65849/500000)⟩, ⟨areaIndex (0,2,7),true,(24659/200000)⟩,
   ⟨areaIndex (3,4,9),true,(3303/10000)⟩, ⟨areaIndex (3,4,5),true,(19071/62500)⟩, ⟨areaIndex (2,5,9),true,(2119/6250)⟩,
   ⟨areaIndex (2,4,5),true,(327687/1000000)⟩, ⟨areaIndex (2,3,4),true,(178267/500000)⟩, ⟨areaIndex (1,4,8),true,(305267/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 6,[4, 6, 18, 234, 40],⟨areaIndex (1,3,9),true,(6549/40000)⟩⟩, .regular ⟨.polynomial 43,[44, 8, 252, 19, 218],⟨areaIndex (1,4,5),true,(28677/200000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 229, 21, 13, 215],⟨areaIndex (0,4,8),true,(133753/500000)⟩⟩, .regular ⟨.polynomial 54,[19, 224, 0, 6, 218],⟨areaIndex (2,4,8),true,(28019/250000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 231, 15, 11, 217],⟨areaIndex (4,5,8),true,(60393/500000)⟩⟩, .regular ⟨.polynomial 57,[224, 24, 30, 256, 61, 68, 220],⟨areaIndex (3,5,7),true,(80083/500000)⟩⟩,
   .regular ⟨.polynomial 10,[24, 255, 233, 29, 17, 259, 56],⟨areaIndex (0,4,7),true,(8879/40000)⟩⟩, .regular ⟨.polynomial 45,[13, 30, 56, 260, 6, 0, 220],⟨areaIndex (0,7,9),true,(69863/500000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 31, 259, 68, 22, 250, 225],⟨areaIndex (1,5,7),true,(113793/1000000)⟩⟩, .regular ⟨.polynomial 11,[28, 247, 236, 32, 22, 251, 61],⟨areaIndex (1,3,7),true,(30479/125000)⟩⟩,
   .regular ⟨.polynomial 47,[66, 42, 18, 0, 244, 1, 52],⟨areaIndex (1,7,9),true,(180259/1000000)⟩⟩, .regular ⟨.polynomial 48,[30, 37, 17, 16, 12, 243, 226],⟨areaIndex (2,3,7),true,(195711/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(195711/1000000)⟩, ⟨areaIndex (1,7,9),true,(180259/1000000)⟩, ⟨areaIndex (1,3,7),true,(30479/125000)⟩,
   ⟨areaIndex (1,5,7),true,(113793/1000000)⟩, ⟨areaIndex (0,7,9),true,(69863/500000)⟩, ⟨areaIndex (0,4,7),true,(8879/40000)⟩,
   ⟨areaIndex (3,5,7),true,(80083/500000)⟩, ⟨areaIndex (4,5,8),true,(60393/500000)⟩, ⟨areaIndex (2,4,8),true,(28019/250000)⟩,
   ⟨areaIndex (0,4,8),true,(133753/500000)⟩, ⟨areaIndex (1,4,5),true,(28677/200000)⟩, ⟨areaIndex (1,3,9),true,(6549/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 49,[68, 244, 20, 43, 246, 45, 54],⟨areaIndex (4,7,9),true,(225339/1000000)⟩⟩, .regular ⟨.polynomial 12,[60, 234, 21, 240, 247, 8, 49],⟨areaIndex (3,5,9),true,(270769/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[267, 235, 263, 20, 27, 1, 229],⟨areaIndex (3,7,8),true,(124409/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 8, 247],⟨areaIndex (0,2,4),true,(43827/100000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 265, 37],⟨areaIndex (0,2,8),true,(41239/125000)⟩⟩, .regular ⟨.polynomial 17,[270, 46, 11],⟨areaIndex (0,3,5),true,(375183/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[271, 267, 3],⟨areaIndex (0,3,8),true,(310409/1000000)⟩⟩, .regular ⟨.polynomial 18,[232, 30, 246],⟨areaIndex (1,3,8),false,(483311/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[262, 9, 7],⟨areaIndex (1,4,9),true,(249299/500000)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 248],⟨areaIndex (2,3,4),true,(3653/10000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 253, 16],⟨areaIndex (2,3,5),true,(448877/1000000)⟩⟩, .regular ⟨.polynomial 21,[250, 248, 18],⟨areaIndex (3,4,5),true,(153393/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,5),true,(153393/500000)⟩, ⟨areaIndex (2,3,5),true,(448877/1000000)⟩, ⟨areaIndex (2,3,4),true,(3653/10000)⟩,
   ⟨areaIndex (1,4,9),true,(249299/500000)⟩, ⟨areaIndex (1,3,8),false,(483311/1000000)⟩, ⟨areaIndex (0,3,8),true,(310409/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(375183/1000000)⟩, ⟨areaIndex (0,2,8),true,(41239/125000)⟩, ⟨areaIndex (0,2,4),true,(43827/100000)⟩,
   ⟨areaIndex (3,7,8),true,(124409/1000000)⟩, ⟨areaIndex (3,5,9),true,(270769/1000000)⟩, ⟨areaIndex (4,7,9),true,(225339/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[251, 24, 245],⟨areaIndex (3,4,9),true,(2661/8000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [42, 53] ⟨areaIndex (0,1,3),true,(44423/250000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [43, 64] ⟨areaIndex (0,1,4),true,(89243/500000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(346607/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(6347/10000)⟩⟩, .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(672313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[247, 257, 27, 11, 247],⟨areaIndex (0,4,8),false,(439299/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[248, 258, 28, 12, 5, 49],⟨areaIndex (1,3,8),true,(143153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[249, 259, 29, 13, 5, 245],⟨areaIndex (1,4,8),false,(87973/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[250, 260, 30, 14, 290, 11],⟨areaIndex (2,3,8),true,(163547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[251, 261, 31, 15, 18, 4],⟨areaIndex (2,4,8),false,(302107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[252, 262, 32, 16, 36, 10],⟨areaIndex (3,8,9),true,(9223/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(9223/62500)⟩, ⟨areaIndex (2,4,8),false,(302107/1000000)⟩, ⟨areaIndex (2,3,8),true,(163547/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(87973/200000)⟩, ⟨areaIndex (1,3,8),true,(143153/500000)⟩, ⟨areaIndex (0,4,8),false,(439299/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(672313/1000000)⟩, ⟨areaIndex (2,4,5),false,(6347/10000)⟩, ⟨areaIndex (2,3,5),false,(346607/500000)⟩,
   ⟨areaIndex (0,1,4),true,(89243/500000)⟩, ⟨areaIndex (0,1,3),true,(44423/250000)⟩, ⟨areaIndex (3,4,9),true,(2661/8000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[64, 21, 285, 289, 293, 19],⟨areaIndex (0,2,7),true,(123777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 22, 286, 290, 288, 13, 32],⟨areaIndex (4,5,7),true,(143457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[253, 25, 30, 31, 302, 50, 284],⟨areaIndex (1,2,7),true,(12769/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[253, 258, 31, 68, 58, 15, 14],⟨areaIndex (3,4,7),true,(356219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[254, 259, 32, 69, 21, 265, 4],⟨areaIndex (3,7,8),true,(25003/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[254, 1, 283, 31, 302, 23, 292],⟨areaIndex (0,5,7),true,(7673/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[255, 269, 53, 10, 16, 259],⟨areaIndex (0,3,8),false,(55407/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[256, 270, 54, 11, 41, 19],⟨areaIndex (4,5,8),true,(121357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[256, 38, 35, 34, 290, 278, 52],⟨areaIndex (2,7,9),true,(155831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 69, 283, 287, 44, 20, 9],⟨areaIndex (3,7,9),true,(7643/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[255, 265, 35, 37, 57, 2, 267],⟨areaIndex (4,7,8),true,(1878/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[69, 67, 68, 278, 311, 308, 64],⟨areaIndex (0,1,7),true,(12933/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12933/100000)⟩, ⟨areaIndex (4,7,8),true,(1878/15625)⟩, ⟨areaIndex (3,7,9),true,(7643/40000)⟩,
   ⟨areaIndex (2,7,9),true,(155831/1000000)⟩, ⟨areaIndex (4,5,8),true,(121357/1000000)⟩, ⟨areaIndex (0,3,8),false,(55407/125000)⟩,
   ⟨areaIndex (0,5,7),true,(7673/62500)⟩, ⟨areaIndex (3,7,8),true,(25003/200000)⟩, ⟨areaIndex (3,4,7),true,(356219/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(12769/100000)⟩, ⟨areaIndex (4,5,7),true,(143457/1000000)⟩, ⟨areaIndex (0,2,7),true,(123777/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[254, 4, 273, 275, 20, 19],⟨areaIndex (2,5,8),false,(281633/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[254, 270, 13, 276, 37, 281, 4],⟨areaIndex (2,7,8),true,(115183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[255, 271, 14, 277, 44, 12, 269],⟨areaIndex (5,7,8),true,(112729/1000000)⟩⟩, .regular ⟨.polynomial 26,[300, 4],⟨areaIndex (0,3,4),true,(360021/500000)⟩⟩,
   .regular ⟨.polynomial 27,[290, 11],⟨areaIndex (1,3,4),true,(144973/200000)⟩⟩, .regular ⟨.polynomial 28,[5, 302, 291],⟨areaIndex (0,1,8),true,(31533/100000)⟩⟩,
   .regular ⟨.polynomial 53,[17, 47, 286],⟨areaIndex (0,2,4),true,(13711/31250)⟩⟩, .regular ⟨.polynomial 29,[18, 304, 5],⟨areaIndex (0,2,8),true,(8299/25000)⟩⟩,
   .regular ⟨.polynomial 30,[309, 14, 50],⟨areaIndex (0,3,5),true,(187967/500000)⟩⟩, .regular ⟨.polynomial 31,[310, 306, 16],⟨areaIndex (0,3,8),true,(62203/200000)⟩⟩,
   .regular ⟨.polynomial 32,[19, 300, 290],⟨areaIndex (1,2,4),true,(31369/100000)⟩⟩, .regular ⟨.polynomial 33,[301, 297, 12],⟨areaIndex (1,4,8),true,(19137/62500)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(19137/62500)⟩, ⟨areaIndex (1,2,4),true,(31369/100000)⟩, ⟨areaIndex (0,3,8),true,(62203/200000)⟩,
   ⟨areaIndex (0,3,5),true,(187967/500000)⟩, ⟨areaIndex (0,2,8),true,(8299/25000)⟩, ⟨areaIndex (0,2,4),true,(13711/31250)⟩,
   ⟨areaIndex (0,1,8),true,(31533/100000)⟩, ⟨areaIndex (1,3,4),true,(144973/200000)⟩, ⟨areaIndex (0,3,4),true,(360021/500000)⟩,
   ⟨areaIndex (5,7,8),true,(112729/1000000)⟩, ⟨areaIndex (2,7,8),true,(115183/1000000)⟩, ⟨areaIndex (2,5,8),false,(281633/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 35,[26, 56, 287],⟨areaIndex (2,3,4),true,(368623/1000000)⟩⟩, .regular ⟨.polynomial 36,[293, 292, 23],⟨areaIndex (2,4,5),true,(329457/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[293, 17, 281],⟨areaIndex (2,5,9),true,(341831/1000000)⟩⟩, .regular ⟨.polynomial 38,[290, 288, 19],⟨areaIndex (3,4,5),true,(307357/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[291, 28, 285],⟨areaIndex (3,4,9),true,(5212/15625)⟩⟩, .regular ⟨.polynomial 40,[322, 314, 9, 318, 22],⟨areaIndex (0,2,7),true,(31191/250000)⟩⟩,
   .regular ⟨.polynomial 2,[7, 65, 312, 13, 276],⟨areaIndex (1,2,3),true,(5389/40000)⟩⟩, .regular ⟨.polynomial 56,[6, 4, 301, 5, 39],⟨areaIndex (2,4,9),true,(225971/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[325, 295, 10, 7, 285],⟨areaIndex (2,3,8),true,(41259/250000)⟩⟩, .regular ⟨.polynomial 4,[326, 4, 17, 303, 39],⟨areaIndex (0,3,9),true,(229937/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 5, 0, 297, 287],⟨areaIndex (3,8,9),true,(37121/250000)⟩⟩, .regular ⟨.polynomial 6,[4, 6, 18, 305, 41],⟨areaIndex (1,3,9),true,(167113/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(167113/1000000)⟩, ⟨areaIndex (3,8,9),true,(37121/250000)⟩, ⟨areaIndex (0,3,9),true,(229937/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(41259/250000)⟩, ⟨areaIndex (2,4,9),true,(225971/1000000)⟩, ⟨areaIndex (1,2,3),true,(5389/40000)⟩,
   ⟨areaIndex (0,2,7),true,(31191/250000)⟩, ⟨areaIndex (3,4,9),true,(5212/15625)⟩, ⟨areaIndex (3,4,5),true,(307357/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(341831/1000000)⟩, ⟨areaIndex (2,4,5),true,(329457/1000000)⟩, ⟨areaIndex (2,3,4),true,(368623/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[45, 8, 323, 19, 289],⟨areaIndex (1,4,5),true,(145093/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 300, 21, 13, 286],⟨areaIndex (0,4,8),true,(53783/200000)⟩⟩,
   .regular ⟨.polynomial 54,[19, 295, 0, 6, 289],⟨areaIndex (2,4,8),true,(115649/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 302, 15, 11, 288],⟨areaIndex (4,5,8),true,(61029/500000)⟩⟩,
   .regular ⟨.polynomial 57,[295, 24, 30, 327, 62, 69, 291],⟨areaIndex (3,5,7),true,(82457/500000)⟩⟩, .regular ⟨.polynomial 10,[24, 326, 304, 29, 17, 330, 57],⟨areaIndex (0,4,7),true,(55821/250000)⟩⟩,
   .regular ⟨.polynomial 45,[13, 30, 57, 331, 6, 0, 291],⟨areaIndex (0,7,9),true,(143859/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 31, 330, 69, 22, 321, 296],⟨areaIndex (1,5,7),true,(57783/500000)⟩⟩,
   .regular ⟨.polynomial 11,[28, 318, 307, 32, 22, 322, 49],⟨areaIndex (1,3,7),true,(122827/500000)⟩⟩, .regular ⟨.polynomial 47,[67, 42, 18, 0, 315, 1, 53],⟨areaIndex (1,7,9),true,(93257/500000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 37, 17, 16, 12, 314, 297],⟨areaIndex (2,3,7),true,(49873/250000)⟩⟩, .regular ⟨.polynomial 49,[69, 315, 20, 43, 317, 45, 55],⟨areaIndex (4,7,9),true,(115613/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(115613/500000)⟩, ⟨areaIndex (2,3,7),true,(49873/250000)⟩, ⟨areaIndex (1,7,9),true,(93257/500000)⟩,
   ⟨areaIndex (1,3,7),true,(122827/500000)⟩, ⟨areaIndex (1,5,7),true,(57783/500000)⟩, ⟨areaIndex (0,7,9),true,(143859/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(55821/250000)⟩, ⟨areaIndex (3,5,7),true,(82457/500000)⟩, ⟨areaIndex (4,5,8),true,(61029/500000)⟩,
   ⟨areaIndex (2,4,8),true,(115649/1000000)⟩, ⟨areaIndex (0,4,8),true,(53783/200000)⟩, ⟨areaIndex (1,4,5),true,(145093/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 12,[61, 305, 21, 311, 318, 8, 49],⟨areaIndex (3,5,9),true,(35123/125000)⟩⟩, .regular ⟨.polynomial 58,[338, 306, 334, 20, 27, 1, 300],⟨areaIndex (3,7,8),true,(31763/250000)⟩⟩,
   .regular ⟨.polynomial 15,[20, 8, 318],⟨areaIndex (0,2,4),true,(55131/125000)⟩⟩, .regular ⟨.polynomial 50,[21, 336, 37],⟨areaIndex (0,2,8),true,(332947/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[341, 46, 11],⟨areaIndex (0,3,5),true,(190341/500000)⟩⟩, .regular ⟨.polynomial 59,[342, 338, 3],⟨areaIndex (0,3,8),true,(78263/250000)⟩⟩,
   .regular ⟨.polynomial 18,[303, 30, 317],⟨areaIndex (1,3,8),false,(241193/500000)⟩⟩, .regular ⟨.polynomial 19,[333, 9, 7],⟨areaIndex (1,4,9),true,(25537/50000)⟩⟩,
   .regular ⟨.polynomial 20,[23, 17, 319],⟨areaIndex (2,3,4),true,(74737/200000)⟩⟩, .regular ⟨.polynomial 55,[10, 324, 16],⟨areaIndex (2,3,5),true,(228703/500000)⟩⟩,
   .regular ⟨.polynomial 21,[321, 319, 18],⟨areaIndex (3,4,5),true,(154029/500000)⟩⟩, .regular ⟨.polynomial 22,[322, 24, 316],⟨areaIndex (3,4,9),true,(83621/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(83621/250000)⟩, ⟨areaIndex (3,4,5),true,(154029/500000)⟩, ⟨areaIndex (2,3,5),true,(228703/500000)⟩,
   ⟨areaIndex (2,3,4),true,(74737/200000)⟩, ⟨areaIndex (1,4,9),true,(25537/50000)⟩, ⟨areaIndex (1,3,8),false,(241193/500000)⟩,
   ⟨areaIndex (0,3,8),true,(78263/250000)⟩, ⟨areaIndex (0,3,5),true,(190341/500000)⟩, ⟨areaIndex (0,2,8),true,(332947/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(55131/125000)⟩, ⟨areaIndex (3,7,8),true,(31763/250000)⟩, ⟨areaIndex (3,5,9),true,(35123/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [42, 53] ⟨areaIndex (0,1,3),true,(1787/10000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [43, 64] ⟨areaIndex (0,1,4),true,(35949/200000)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(345971/500000)⟩⟩, .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,5),false,(125263/200000)⟩⟩,
   .regular ⟨.polynomial 25,[38],⟨areaIndex (2,3,4),false,(670543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[318, 328, 27, 11, 318],⟨areaIndex (0,4,8),false,(27291/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[319, 329, 28, 12, 5, 49],⟨areaIndex (1,3,8),true,(72249/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[320, 330, 29, 13, 5, 316],⟨areaIndex (1,4,8),false,(436961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[321, 331, 30, 14, 361, 11],⟨areaIndex (2,3,8),true,(2622/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[322, 332, 31, 15, 18, 4],⟨areaIndex (2,4,8),false,(149387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[323, 333, 32, 16, 36, 10],⟨areaIndex (3,8,9),true,(14963/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[64, 21, 356, 360, 364, 19],⟨areaIndex (0,2,7),true,(124971/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(124971/1000000)⟩, ⟨areaIndex (3,8,9),true,(14963/100000)⟩, ⟨areaIndex (2,4,8),false,(149387/500000)⟩,
   ⟨areaIndex (2,3,8),true,(2622/15625)⟩, ⟨areaIndex (1,4,8),false,(436961/1000000)⟩, ⟨areaIndex (1,3,8),true,(72249/250000)⟩,
   ⟨areaIndex (0,4,8),false,(27291/62500)⟩, ⟨areaIndex (2,3,4),false,(670543/1000000)⟩, ⟨areaIndex (2,4,5),false,(125263/200000)⟩,
   ⟨areaIndex (2,3,5),false,(345971/500000)⟩, ⟨areaIndex (0,1,4),true,(35949/200000)⟩, ⟨areaIndex (0,1,3),true,(1787/10000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 22, 357, 361, 359, 13, 32],⟨areaIndex (4,5,7),true,(72109/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[324, 25, 30, 31, 373, 50, 355],⟨areaIndex (1,2,7),true,(32287/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[324, 329, 31, 68, 58, 15, 14],⟨areaIndex (3,4,7),true,(178781/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[324, 0, 353, 30, 372, 22, 362],⟨areaIndex (0,5,7),true,(30837/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[325, 339, 52, 9, 15, 329],⟨areaIndex (0,3,8),false,(221133/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[326, 340, 53, 10, 40, 18],⟨areaIndex (4,5,8),true,(122301/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[326, 37, 34, 33, 360, 348, 51],⟨areaIndex (2,7,9),true,(157019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[11, 68, 353, 357, 43, 19, 8],⟨areaIndex (3,7,9),true,(96891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[325, 335, 34, 36, 56, 2, 337],⟨areaIndex (4,7,8),true,(3771/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 348, 381, 378, 63],⟨areaIndex (0,1,7),true,(32427/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[324, 4, 343, 345, 19, 18],⟨areaIndex (2,5,8),false,(112197/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[324, 340, 12, 346, 36, 351, 4],⟨areaIndex (2,7,8),true,(115849/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(115849/1000000)⟩, ⟨areaIndex (2,5,8),false,(112197/200000)⟩, ⟨areaIndex (0,1,7),true,(32427/250000)⟩,
   ⟨areaIndex (4,7,8),true,(3771/31250)⟩, ⟨areaIndex (3,7,9),true,(96891/500000)⟩, ⟨areaIndex (2,7,9),true,(157019/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122301/1000000)⟩, ⟨areaIndex (0,3,8),false,(221133/500000)⟩, ⟨areaIndex (0,5,7),true,(30837/250000)⟩,
   ⟨areaIndex (3,4,7),true,(178781/500000)⟩, ⟨areaIndex (1,2,7),true,(32287/250000)⟩, ⟨areaIndex (4,5,7),true,(72109/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[325, 341, 13, 347, 43, 11, 339],⟨areaIndex (5,7,8),true,(113679/1000000)⟩⟩, .regular ⟨.polynomial 26,[370, 4],⟨areaIndex (0,3,4),true,(360261/500000)⟩⟩,
   .regular ⟨.polynomial 27,[360, 36],⟨areaIndex (1,3,4),true,(363451/500000)⟩⟩, .regular ⟨.polynomial 28,[5, 372, 361],⟨areaIndex (0,1,8),true,(78927/250000)⟩⟩,
   .regular ⟨.polynomial 53,[16, 46, 356],⟨areaIndex (0,2,4),true,(88251/200000)⟩⟩, .regular ⟨.polynomial 29,[17, 374, 5],⟨areaIndex (0,2,8),true,(16691/50000)⟩⟩,
   .regular ⟨.polynomial 30,[379, 14, 49],⟨areaIndex (0,3,5),true,(190631/500000)⟩⟩, .regular ⟨.polynomial 32,[17, 369, 359],⟨areaIndex (1,2,4),true,(78787/250000)⟩⟩,
   .regular ⟨.polynomial 33,[370, 366, 11],⟨areaIndex (1,4,8),true,(19167/62500)⟩⟩, .regular ⟨.polynomial 35,[24, 54, 356],⟨areaIndex (2,3,4),true,(376457/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[362, 361, 21],⟨areaIndex (2,4,5),true,(165109/500000)⟩⟩, .regular ⟨.polynomial 37,[362, 16, 350],⟨areaIndex (2,5,9),true,(343019/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(343019/1000000)⟩, ⟨areaIndex (2,4,5),true,(165109/500000)⟩, ⟨areaIndex (2,3,4),true,(376457/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(19167/62500)⟩, ⟨areaIndex (1,2,4),true,(78787/250000)⟩, ⟨areaIndex (0,3,5),true,(190631/500000)⟩,
   ⟨areaIndex (0,2,8),true,(16691/50000)⟩, ⟨areaIndex (0,2,4),true,(88251/200000)⟩, ⟨areaIndex (0,1,8),true,(78927/250000)⟩,
   ⟨areaIndex (1,3,4),true,(363451/500000)⟩, ⟨areaIndex (0,3,4),true,(360261/500000)⟩, ⟨areaIndex (5,7,8),true,(113679/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 38,[359, 357, 18],⟨areaIndex (3,4,5),true,(308301/1000000)⟩⟩, .regular ⟨.polynomial 39,[360, 26, 354],⟨areaIndex (3,4,9),true,(33563/100000)⟩⟩,
   .regular ⟨.polynomial 40,[391, 383, 8, 387, 21],⟨areaIndex (0,2,7),true,(25087/200000)⟩⟩, .regular ⟨.polynomial 2,[7, 63, 381, 12, 345],⟨areaIndex (1,2,3),true,(68211/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 4, 370, 5, 37],⟨areaIndex (2,4,9),true,(46201/200000)⟩⟩, .regular ⟨.polynomial 41,[394, 364, 47, 7, 354],⟨areaIndex (2,3,8),true,(84419/500000)⟩⟩,
   .regular ⟨.polynomial 4,[395, 4, 16, 372, 37],⟨areaIndex (0,3,9),true,(231419/1000000)⟩⟩, .regular ⟨.polynomial 5,[49, 5, 0, 366, 356],⟨areaIndex (3,8,9),true,(7511/50000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 6, 17, 374, 39],⟨areaIndex (1,3,9),true,(1691/10000)⟩⟩, .regular ⟨.polynomial 43,[43, 8, 392, 18, 358],⟨areaIndex (1,4,5),true,(72989/500000)⟩⟩,
   .regular ⟨.polynomial 8,[44, 369, 20, 13, 355],⟨areaIndex (0,4,8),true,(269607/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 364, 0, 6, 358],⟨areaIndex (2,4,8),true,(58819/500000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(58819/500000)⟩, ⟨areaIndex (0,4,8),true,(269607/1000000)⟩, ⟨areaIndex (1,4,5),true,(72989/500000)⟩,
   ⟨areaIndex (1,3,9),true,(1691/10000)⟩, ⟨areaIndex (3,8,9),true,(7511/50000)⟩, ⟨areaIndex (0,3,9),true,(231419/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(84419/500000)⟩, ⟨areaIndex (2,4,9),true,(46201/200000)⟩, ⟨areaIndex (1,2,3),true,(68211/500000)⟩,
   ⟨areaIndex (0,2,7),true,(25087/200000)⟩, ⟨areaIndex (3,4,9),true,(33563/100000)⟩, ⟨areaIndex (3,4,5),true,(308301/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 44,[2, 371, 15, 11, 357],⟨areaIndex (4,5,8),true,(122647/1000000)⟩⟩, .regular ⟨.polynomial 57,[364, 23, 29, 396, 60, 67, 360],⟨areaIndex (3,5,7),true,(42063/250000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 395, 373, 28, 17, 399, 55],⟨areaIndex (0,4,7),true,(224271/1000000)⟩⟩, .regular ⟨.polynomial 45,[13, 29, 55, 400, 6, 0, 360],⟨areaIndex (0,7,9),true,(146279/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 30, 399, 67, 21, 390, 365],⟨areaIndex (1,5,7),true,(58319/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 387, 376, 31, 59, 391, 47],⟨areaIndex (1,3,7),true,(123879/500000)⟩⟩,
   .regular ⟨.polynomial 47,[65, 40, 18, 0, 384, 1, 51],⟨areaIndex (1,7,9),true,(190943/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 36, 17, 16, 12, 383, 366],⟨areaIndex (2,3,7),true,(100629/500000)⟩⟩,
   .regular ⟨.polynomial 49,[67, 384, 20, 41, 386, 43, 53],⟨areaIndex (4,7,9),true,(58601/250000)⟩⟩, .regular ⟨.polynomial 12,[59, 374, 21, 380, 387, 8, 47],⟨areaIndex (3,5,9),true,(143663/500000)⟩⟩,
   .regular ⟨.polynomial 58,[407, 375, 403, 20, 64, 1, 369],⟨areaIndex (3,7,8),true,(6447/50000)⟩⟩, .regular ⟨.polynomial 15,[20, 8, 387],⟨areaIndex (0,2,4),true,(221353/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(221353/500000)⟩, ⟨areaIndex (3,7,8),true,(6447/50000)⟩, ⟨areaIndex (3,5,9),true,(143663/500000)⟩,
   ⟨areaIndex (4,7,9),true,(58601/250000)⟩, ⟨areaIndex (2,3,7),true,(100629/500000)⟩, ⟨areaIndex (1,7,9),true,(190943/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(123879/500000)⟩, ⟨areaIndex (1,5,7),true,(58319/500000)⟩, ⟨areaIndex (0,7,9),true,(146279/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(224271/1000000)⟩, ⟨areaIndex (3,5,7),true,(42063/250000)⟩, ⟨areaIndex (4,5,8),true,(122647/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 50,[21, 405, 36],⟨areaIndex (0,2,8),true,(83571/250000)⟩⟩, .regular ⟨.polynomial 17,[410, 45, 11],⟨areaIndex (0,3,5),true,(1923/5000)⟩⟩,
   .regular ⟨.polynomial 59,[411, 407, 3],⟨areaIndex (0,3,8),true,(15747/50000)⟩⟩, .regular ⟨.polynomial 18,[372, 30, 386],⟨areaIndex (1,3,8),false,(240953/500000)⟩⟩,
   .regular ⟨.polynomial 19,[402, 9, 7],⟨areaIndex (1,4,9),true,(518347/1000000)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 388],⟨areaIndex (2,3,4),true,(94869/250000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 393, 16],⟨areaIndex (2,3,5),true,(46251/100000)⟩⟩, .regular ⟨.polynomial 21,[390, 388, 18],⟨areaIndex (3,4,5),true,(308647/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[391, 24, 385],⟨areaIndex (3,4,9),true,(16811/50000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 52] ⟨areaIndex (0,1,3),true,(8961/50000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 62] ⟨areaIndex (0,1,4),true,(180857/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(691353/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(691353/1000000)⟩, ⟨areaIndex (0,1,4),true,(180857/1000000)⟩, ⟨areaIndex (0,1,3),true,(8961/50000)⟩,
   ⟨areaIndex (3,4,9),true,(16811/50000)⟩, ⟨areaIndex (3,4,5),true,(308647/1000000)⟩, ⟨areaIndex (2,3,5),true,(46251/100000)⟩,
   ⟨areaIndex (2,3,4),true,(94869/250000)⟩, ⟨areaIndex (1,4,9),true,(518347/1000000)⟩, ⟨areaIndex (1,3,8),false,(240953/500000)⟩,
   ⟨areaIndex (0,3,8),true,(15747/50000)⟩, ⟨areaIndex (0,3,5),true,(1923/5000)⟩, ⟨areaIndex (0,2,8),true,(83571/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(53749/100000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(155131/250000)⟩⟩,
   .regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(334891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[388, 398, 28, 12, 388],⟨areaIndex (0,4,8),false,(27173/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[389, 399, 29, 13, 6, 49],⟨areaIndex (1,3,8),true,(291439/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[390, 400, 30, 14, 6, 386],⟨areaIndex (1,4,8),false,(434863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[391, 401, 31, 15, 431, 12],⟨areaIndex (2,3,8),true,(170809/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[392, 402, 32, 16, 19, 4],⟨areaIndex (2,4,8),false,(296697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[393, 403, 33, 17, 37, 11],⟨areaIndex (3,8,9),true,(18899/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[64, 22, 426, 430, 434, 20],⟨areaIndex (0,2,7),true,(31383/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 23, 427, 431, 429, 14, 33],⟨areaIndex (4,5,7),true,(7229/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[394, 26, 31, 32, 443, 51, 425],⟨areaIndex (1,2,7),true,(129999/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(129999/1000000)⟩, ⟨areaIndex (4,5,7),true,(7229/50000)⟩, ⟨areaIndex (0,2,7),true,(31383/250000)⟩,
   ⟨areaIndex (3,8,9),true,(18899/125000)⟩, ⟨areaIndex (2,4,8),false,(296697/1000000)⟩, ⟨areaIndex (2,3,8),true,(170809/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(434863/1000000)⟩, ⟨areaIndex (1,3,8),true,(291439/1000000)⟩, ⟨areaIndex (0,4,8),false,(27173/62500)⟩,
   ⟨areaIndex (2,3,4),false,(334891/500000)⟩, ⟨areaIndex (2,4,5),false,(155131/250000)⟩, ⟨areaIndex (3,4,5),false,(53749/100000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[394, 399, 32, 68, 58, 16, 15],⟨areaIndex (3,4,7),true,(179163/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[394, 0, 423, 31, 442, 23, 432],⟨areaIndex (0,5,7),true,(123761/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[395, 409, 53, 9, 16, 399],⟨areaIndex (0,3,8),false,(55219/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[396, 410, 54, 10, 41, 19],⟨areaIndex (4,5,8),true,(122767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[396, 38, 35, 34, 430, 418, 52],⟨areaIndex (2,7,9),true,(1263/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[11, 68, 423, 427, 44, 20, 8],⟨areaIndex (3,7,9),true,(195731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[395, 405, 35, 37, 57, 2, 407],⟨areaIndex (4,7,8),true,(120961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[68, 66, 67, 418, 451, 448, 63],⟨areaIndex (0,1,7),true,(406/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[19, 4, 413, 415, 20, 18],⟨areaIndex (2,5,8),false,(139869/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[394, 410, 12, 416, 37, 421, 4],⟨areaIndex (2,7,8),true,(581/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[395, 411, 13, 417, 44, 11, 409],⟨areaIndex (5,7,8),true,(114321/1000000)⟩⟩, .regular ⟨.polynomial 26,[440, 4],⟨areaIndex (0,3,4),true,(720811/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(720811/1000000)⟩, ⟨areaIndex (5,7,8),true,(114321/1000000)⟩, ⟨areaIndex (2,7,8),true,(581/5000)⟩,
   ⟨areaIndex (2,5,8),false,(139869/250000)⟩, ⟨areaIndex (0,1,7),true,(406/3125)⟩, ⟨areaIndex (4,7,8),true,(120961/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(195731/1000000)⟩, ⟨areaIndex (2,7,9),true,(1263/8000)⟩, ⟨areaIndex (4,5,8),true,(122767/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(55219/125000)⟩, ⟨areaIndex (0,5,7),true,(123761/1000000)⟩, ⟨areaIndex (3,4,7),true,(179163/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 27,[430, 37],⟨areaIndex (1,3,4),true,(72879/100000)⟩⟩, .regular ⟨.polynomial 28,[5, 442, 431],⟨areaIndex (0,1,8),true,(3949/12500)⟩⟩,
   .regular ⟨.polynomial 53,[16, 47, 426],⟨areaIndex (0,2,4),true,(442803/1000000)⟩⟩, .regular ⟨.polynomial 29,[17, 444, 5],⟨areaIndex (0,2,8),true,(83683/250000)⟩⟩,
   .regular ⟨.polynomial 30,[449, 14, 50],⟨areaIndex (0,3,5),true,(385013/1000000)⟩⟩, .regular ⟨.polynomial 32,[17, 439, 429],⟨areaIndex (1,2,4),true,(315999/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[440, 436, 11],⟨areaIndex (1,4,8),true,(306961/1000000)⟩⟩, .regular ⟨.polynomial 35,[24, 55, 426],⟨areaIndex (2,3,4),true,(381447/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[432, 431, 21],⟨areaIndex (2,4,5),true,(16529/50000)⟩⟩, .regular ⟨.polynomial 37,[432, 16, 420],⟨areaIndex (2,5,9),true,(2751/8000)⟩⟩,
   .regular ⟨.polynomial 38,[429, 427, 18],⟨areaIndex (3,4,5),true,(308767/1000000)⟩⟩, .regular ⟨.polynomial 39,[430, 26, 424],⟨areaIndex (3,4,9),true,(42149/125000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(42149/125000)⟩, ⟨areaIndex (3,4,5),true,(308767/1000000)⟩, ⟨areaIndex (2,5,9),true,(2751/8000)⟩,
   ⟨areaIndex (2,4,5),true,(16529/50000)⟩, ⟨areaIndex (2,3,4),true,(381447/1000000)⟩, ⟨areaIndex (1,4,8),true,(306961/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(315999/1000000)⟩, ⟨areaIndex (0,3,5),true,(385013/1000000)⟩, ⟨areaIndex (0,2,8),true,(83683/250000)⟩,
   ⟨areaIndex (0,2,4),true,(442803/1000000)⟩, ⟨areaIndex (0,1,8),true,(3949/12500)⟩, ⟨areaIndex (1,3,4),true,(72879/100000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[461, 453, 8, 457, 21],⟨areaIndex (0,2,7),true,(125773/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 64, 451, 12, 415],⟨areaIndex (1,2,3),true,(27499/200000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 4, 440, 5, 38],⟨areaIndex (2,4,9),true,(117099/500000)⟩⟩, .regular ⟨.polynomial 41,[464, 434, 48, 7, 424],⟨areaIndex (2,3,8),true,(85773/500000)⟩⟩,
   .regular ⟨.polynomial 4,[465, 4, 16, 442, 37],⟨areaIndex (0,3,9),true,(116167/500000)⟩⟩, .regular ⟨.polynomial 5,[50, 5, 0, 436, 426],⟨areaIndex (3,8,9),true,(18957/125000)⟩⟩,
   .regular ⟨.polynomial 6,[4, 6, 17, 444, 39],⟨areaIndex (1,3,9),true,(170413/1000000)⟩⟩, .regular ⟨.polynomial 43,[44, 8, 462, 18, 428],⟨areaIndex (1,4,5),true,(146693/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 439, 20, 13, 425],⟨areaIndex (0,4,8),true,(270061/1000000)⟩⟩, .regular ⟨.polynomial 54,[18, 434, 0, 6, 428],⟨areaIndex (2,4,8),true,(118903/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 441, 15, 11, 427],⟨areaIndex (4,5,8),true,(61493/500000)⟩⟩, .regular ⟨.polynomial 57,[434, 23, 29, 466, 61, 68, 430],⟨areaIndex (3,5,7),true,(21303/125000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(21303/125000)⟩, ⟨areaIndex (4,5,8),true,(61493/500000)⟩, ⟨areaIndex (2,4,8),true,(118903/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(270061/1000000)⟩, ⟨areaIndex (1,4,5),true,(146693/1000000)⟩, ⟨areaIndex (1,3,9),true,(170413/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(18957/125000)⟩, ⟨areaIndex (0,3,9),true,(116167/500000)⟩, ⟨areaIndex (2,3,8),true,(85773/500000)⟩,
   ⟨areaIndex (2,4,9),true,(117099/500000)⟩, ⟨areaIndex (1,2,3),true,(27499/200000)⟩, ⟨areaIndex (0,2,7),true,(125773/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 10,[23, 465, 443, 28, 17, 469, 56],⟨areaIndex (0,4,7),true,(44991/200000)⟩⟩, .regular ⟨.polynomial 45,[13, 29, 56, 470, 6, 0, 430],⟨areaIndex (0,7,9),true,(147859/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 30, 469, 68, 21, 460, 435],⟨areaIndex (1,5,7),true,(58717/500000)⟩⟩, .regular ⟨.polynomial 11,[27, 457, 446, 31, 60, 461, 47],⟨areaIndex (1,3,7),true,(49869/200000)⟩⟩,
   .regular ⟨.polynomial 47,[66, 40, 18, 0, 454, 1, 52],⟨areaIndex (1,7,9),true,(193847/1000000)⟩⟩, .regular ⟨.polynomial 48,[29, 36, 17, 16, 12, 453, 436],⟨areaIndex (2,3,7),true,(101231/500000)⟩⟩,
   .regular ⟨.polynomial 49,[68, 454, 20, 41, 456, 43, 54],⟨areaIndex (4,7,9),true,(29541/125000)⟩⟩, .regular ⟨.polynomial 12,[60, 444, 21, 450, 457, 8, 47],⟨areaIndex (3,5,9),true,(18207/62500)⟩⟩,
   .regular ⟨.polynomial 58,[477, 445, 473, 20, 65, 1, 439],⟨areaIndex (3,7,8),true,(130299/1000000)⟩⟩, .regular ⟨.polynomial 15,[20, 8, 457],⟨areaIndex (0,2,4),true,(27733/62500)⟩⟩,
   .regular ⟨.polynomial 50,[21, 475, 36],⟨areaIndex (0,2,8),true,(334973/1000000)⟩⟩, .regular ⟨.polynomial 17,[480, 45, 11],⟨areaIndex (0,3,5),true,(77437/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(77437/200000)⟩, ⟨areaIndex (0,2,8),true,(334973/1000000)⟩, ⟨areaIndex (0,2,4),true,(27733/62500)⟩,
   ⟨areaIndex (3,7,8),true,(130299/1000000)⟩, ⟨areaIndex (3,5,9),true,(18207/62500)⟩, ⟨areaIndex (4,7,9),true,(29541/125000)⟩,
   ⟨areaIndex (2,3,7),true,(101231/500000)⟩, ⟨areaIndex (1,7,9),true,(193847/1000000)⟩, ⟨areaIndex (1,3,7),true,(49869/200000)⟩,
   ⟨areaIndex (1,5,7),true,(58717/500000)⟩, ⟨areaIndex (0,7,9),true,(147859/1000000)⟩, ⟨areaIndex (0,4,7),true,(44991/200000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 59,[481, 477, 3],⟨areaIndex (0,3,8),true,(316299/1000000)⟩⟩, .regular ⟨.polynomial 18,[442, 30, 456],⟨areaIndex (1,3,8),false,(481617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[472, 9, 7],⟨areaIndex (1,4,9),true,(20927/40000)⟩⟩, .regular ⟨.polynomial 20,[23, 17, 458],⟨areaIndex (2,3,4),true,(383449/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 463, 16],⟨areaIndex (2,3,5),true,(232943/500000)⟩⟩, .regular ⟨.polynomial 21,[460, 458, 18],⟨areaIndex (3,4,5),true,(154493/500000)⟩⟩,
   .regular ⟨.polynomial 22,[461, 24, 455],⟨areaIndex (3,4,9),true,(42207/125000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [41, 52] ⟨areaIndex (0,1,3),true,(179499/1000000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [42, 62] ⟨areaIndex (0,1,4),true,(90813/500000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(345507/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(267057/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(616551/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(616551/1000000)⟩, ⟨areaIndex (3,4,5),false,(267057/500000)⟩, ⟨areaIndex (2,3,5),false,(345507/500000)⟩,
   ⟨areaIndex (0,1,4),true,(90813/500000)⟩, ⟨areaIndex (0,1,3),true,(179499/1000000)⟩, ⟨areaIndex (3,4,9),true,(42207/125000)⟩,
   ⟨areaIndex (3,4,5),true,(154493/500000)⟩, ⟨areaIndex (2,3,5),true,(232943/500000)⟩, ⟨areaIndex (2,3,4),true,(383449/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(20927/40000)⟩, ⟨areaIndex (1,3,8),false,(481617/1000000)⟩, ⟨areaIndex (0,3,8),true,(316299/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 25,[39],⟨areaIndex (2,3,4),false,(33471/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[458, 468, 28, 12, 458],⟨areaIndex (0,4,8),false,(433409/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[459, 469, 29, 13, 6, 49],⟨areaIndex (1,3,8),true,(5867/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[460, 470, 30, 14, 6, 456],⟨areaIndex (1,4,8),false,(433357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[461, 471, 31, 15, 501, 12],⟨areaIndex (2,3,8),true,(10807/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[462, 472, 32, 16, 19, 4],⟨areaIndex (2,4,8),false,(295317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[463, 473, 33, 17, 37, 11],⟨areaIndex (3,8,9),true,(76187/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[64, 22, 496, 500, 504, 20],⟨areaIndex (0,2,7),true,(125823/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[65, 23, 497, 501, 499, 14, 33],⟨areaIndex (4,5,7),true,(144783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[66, 24, 498, 502, 464, 14, 470],⟨areaIndex (4,7,9),false,(208903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[465, 27, 32, 33, 514, 52, 496],⟨areaIndex (1,2,7),true,(65271/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[465, 470, 33, 69, 59, 17, 16],⟨areaIndex (3,4,7),true,(179417/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(179417/500000)⟩, ⟨areaIndex (1,2,7),true,(65271/500000)⟩, ⟨areaIndex (4,7,9),false,(208903/500000)⟩,
   ⟨areaIndex (4,5,7),true,(144783/1000000)⟩, ⟨areaIndex (0,2,7),true,(125823/1000000)⟩, ⟨areaIndex (3,8,9),true,(76187/500000)⟩,
   ⟨areaIndex (2,4,8),false,(295317/1000000)⟩, ⟨areaIndex (2,3,8),true,(10807/62500)⟩, ⟨areaIndex (1,4,8),false,(433357/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(5867/20000)⟩, ⟨areaIndex (0,4,8),false,(433409/1000000)⟩, ⟨areaIndex (2,3,4),false,(33471/50000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[465, 0, 494, 32, 513, 24, 503],⟨areaIndex (0,5,7),true,(62017/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[466, 480, 54, 10, 17, 470],⟨areaIndex (0,3,8),false,(220723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[467, 481, 55, 11, 42, 20],⟨areaIndex (4,5,8),true,(61531/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[467, 39, 36, 35, 501, 489, 53],⟨areaIndex (2,7,9),true,(79257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 69, 494, 498, 45, 21, 9],⟨areaIndex (3,7,9),true,(197171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[466, 476, 36, 38, 58, 2, 478],⟨areaIndex (4,7,8),true,(121147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[69, 67, 68, 489, 522, 519, 64],⟨areaIndex (0,1,7),true,(26011/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 4, 484, 486, 21, 19],⟨areaIndex (2,5,8),false,(55773/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[465, 481, 13, 487, 38, 492, 4],⟨areaIndex (2,7,8),true,(116447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[466, 482, 14, 488, 45, 12, 480],⟨areaIndex (5,7,8),true,(14343/125000)⟩⟩,
   .regular ⟨.polynomial 26,[511, 4],⟨areaIndex (0,3,4),true,(720997/1000000)⟩⟩, .regular ⟨.polynomial 27,[501, 38],⟨areaIndex (1,3,4),true,(730149/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(730149/1000000)⟩, ⟨areaIndex (0,3,4),true,(720997/1000000)⟩, ⟨areaIndex (5,7,8),true,(14343/125000)⟩,
   ⟨areaIndex (2,7,8),true,(116447/1000000)⟩, ⟨areaIndex (2,5,8),false,(55773/100000)⟩, ⟨areaIndex (0,1,7),true,(26011/200000)⟩,
   ⟨areaIndex (4,7,8),true,(121147/1000000)⟩, ⟨areaIndex (3,7,9),true,(197171/1000000)⟩, ⟨areaIndex (2,7,9),true,(79257/500000)⟩,
   ⟨areaIndex (4,5,8),true,(61531/500000)⟩, ⟨areaIndex (0,3,8),false,(220723/500000)⟩, ⟨areaIndex (0,5,7),true,(62017/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 28,[5, 513, 502],⟨areaIndex (0,1,8),true,(63211/200000)⟩⟩, .regular ⟨.polynomial 53,[17, 48, 497],⟨areaIndex (0,2,4),true,(221889/500000)⟩⟩,
   .regular ⟨.polynomial 29,[18, 515, 5],⟨areaIndex (0,2,8),true,(33527/100000)⟩⟩, .regular ⟨.polynomial 30,[520, 14, 51],⟨areaIndex (0,3,5),true,(193729/500000)⟩⟩,
   .regular ⟨.polynomial 32,[17, 510, 500],⟨areaIndex (1,2,4),true,(158271/500000)⟩⟩, .regular ⟨.polynomial 33,[511, 507, 11],⟨areaIndex (1,4,8),true,(307147/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[25, 56, 497],⟨areaIndex (2,3,4),true,(76963/200000)⟩⟩, .regular ⟨.polynomial 36,[503, 502, 22],⟨areaIndex (2,4,5),true,(330783/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[503, 16, 491],⟨areaIndex (2,5,9),true,(172257/500000)⟩⟩, .regular ⟨.polynomial 38,[500, 498, 18],⟨areaIndex (3,4,5),true,(154531/500000)⟩⟩,
   .regular ⟨.polynomial 39,[501, 27, 495],⟨areaIndex (3,4,9),true,(169187/500000)⟩⟩, .regular ⟨.polynomial 40,[532, 524, 8, 528, 21],⟨areaIndex (0,2,7),true,(125973/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(125973/1000000)⟩, ⟨areaIndex (3,4,9),true,(169187/500000)⟩, ⟨areaIndex (3,4,5),true,(154531/500000)⟩,
   ⟨areaIndex (2,5,9),true,(172257/500000)⟩, ⟨areaIndex (2,4,5),true,(330783/1000000)⟩, ⟨areaIndex (2,3,4),true,(76963/200000)⟩,
   ⟨areaIndex (1,4,8),true,(307147/1000000)⟩, ⟨areaIndex (1,2,4),true,(158271/500000)⟩, ⟨areaIndex (0,3,5),true,(193729/500000)⟩,
   ⟨areaIndex (0,2,8),true,(33527/100000)⟩, ⟨areaIndex (0,2,4),true,(221889/500000)⟩, ⟨areaIndex (0,1,8),true,(63211/200000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 2,[7, 65, 522, 12, 486],⟨areaIndex (1,2,3),true,(69107/500000)⟩⟩, .regular ⟨.polynomial 56,[6, 4, 511, 5, 39],⟨areaIndex (2,4,9),true,(59093/250000)⟩⟩,
   .regular ⟨.polynomial 41,[535, 505, 49, 7, 495],⟨areaIndex (2,3,8),true,(6937/40000)⟩⟩, .regular ⟨.polynomial 4,[536, 4, 16, 513, 38],⟨areaIndex (0,3,9),true,(4659/20000)⟩⟩,
   .regular ⟨.polynomial 5,[51, 5, 0, 507, 497],⟨areaIndex (3,8,9),true,(19089/125000)⟩⟩, .regular ⟨.polynomial 6,[4, 6, 17, 515, 40],⟨areaIndex (1,3,9),true,(1713/10000)⟩⟩,
   .regular ⟨.polynomial 43,[45, 8, 533, 18, 499],⟨areaIndex (1,4,5),true,(147189/1000000)⟩⟩, .regular ⟨.polynomial 8,[46, 510, 20, 13, 496],⟨areaIndex (0,4,8),true,(270359/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[18, 505, 0, 6, 499],⟨areaIndex (2,4,8),true,(23951/200000)⟩⟩, .regular ⟨.polynomial 44,[2, 512, 15, 11, 498],⟨areaIndex (4,5,8),true,(61603/500000)⟩⟩,
   .regular ⟨.polynomial 57,[505, 23, 29, 537, 62, 69, 501],⟨areaIndex (3,5,7),true,(171841/1000000)⟩⟩, .regular ⟨.polynomial 10,[23, 536, 514, 28, 17, 540, 57],⟨areaIndex (0,4,7),true,(112707/500000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(112707/500000)⟩, ⟨areaIndex (3,5,7),true,(171841/1000000)⟩, ⟨areaIndex (4,5,8),true,(61603/500000)⟩,
   ⟨areaIndex (2,4,8),true,(23951/200000)⟩, ⟨areaIndex (0,4,8),true,(270359/1000000)⟩, ⟨areaIndex (1,4,5),true,(147189/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1713/10000)⟩, ⟨areaIndex (3,8,9),true,(19089/125000)⟩, ⟨areaIndex (0,3,9),true,(4659/20000)⟩,
   ⟨areaIndex (2,3,8),true,(6937/40000)⟩, ⟨areaIndex (2,4,9),true,(59093/250000)⟩, ⟨areaIndex (1,2,3),true,(69107/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 45,[13, 29, 57, 541, 6, 0, 501],⟨areaIndex (0,7,9),true,(14891/100000)⟩⟩, .regular ⟨.polynomial 46,[15, 30, 540, 69, 21, 531, 506],⟨areaIndex (1,5,7),true,(58987/500000)⟩⟩,
   .regular ⟨.polynomial 11,[27, 528, 517, 31, 61, 532, 48],⟨areaIndex (1,3,7),true,(250487/1000000)⟩⟩, .regular ⟨.polynomial 47,[67, 40, 18, 0, 525, 1, 53],⟨areaIndex (1,7,9),true,(195793/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 36, 17, 16, 12, 524, 507],⟨areaIndex (2,3,7),true,(203331/1000000)⟩⟩, .regular ⟨.polynomial 60,[527, 535, 11, 525, 539, 41, 43],⟨areaIndex (1,2,3),true,(8669/62500)⟩⟩,
   .regular ⟨.polynomial 49,[70, 526, 21, 42, 528, 45, 56],⟨areaIndex (4,7,9),true,(237593/1000000)⟩⟩, .regular ⟨.polynomial 12,[62, 516, 22, 522, 529, 9, 49],⟨areaIndex (3,5,9),true,(294007/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[549, 517, 545, 21, 67, 1, 511],⟨areaIndex (3,7,8),true,(26249/200000)⟩⟩, .regular ⟨.polynomial 15,[21, 9, 529],⟨areaIndex (0,2,4),true,(444387/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[22, 547, 37],⟨areaIndex (0,2,8),true,(16771/50000)⟩⟩, .regular ⟨.polynomial 17,[552, 46, 12],⟨areaIndex (0,3,5),true,(3111/8000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(3111/8000)⟩, ⟨areaIndex (0,2,8),true,(16771/50000)⟩, ⟨areaIndex (0,2,4),true,(444387/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(26249/200000)⟩, ⟨areaIndex (3,5,9),true,(294007/1000000)⟩, ⟨areaIndex (4,7,9),true,(237593/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(8669/62500)⟩, ⟨areaIndex (2,3,7),true,(203331/1000000)⟩, ⟨areaIndex (1,7,9),true,(195793/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(250487/1000000)⟩, ⟨areaIndex (1,5,7),true,(58987/500000)⟩, ⟨areaIndex (0,7,9),true,(14891/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 59,[553, 549, 3],⟨areaIndex (0,3,8),true,(63449/200000)⟩⟩, .regular ⟨.polynomial 18,[514, 31, 528],⟨areaIndex (1,3,8),false,(481431/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[544, 10, 7],⟨areaIndex (1,4,9),true,(263193/500000)⟩⟩, .regular ⟨.polynomial 20,[24, 18, 530],⟨areaIndex (2,3,4),true,(19309/50000)⟩⟩,
   .regular ⟨.polynomial 55,[11, 535, 17],⟨areaIndex (2,3,5),true,(117043/250000)⟩⟩, .regular ⟨.polynomial 21,[532, 530, 19],⟨areaIndex (3,4,5),true,(154603/500000)⟩⟩,
   .regular ⟨.polynomial 22,[533, 25, 527],⟨areaIndex (3,4,9),true,(42339/125000)⟩⟩, .support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [42, 53] ⟨areaIndex (0,1,3),true,(17967/100000)⟩,
   .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [43, 64] ⟨areaIndex (0,1,4),true,(182169/1000000)⟩, .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(345397/500000)⟩⟩,
   .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(132957/250000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(30691/50000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(30691/50000)⟩, ⟨areaIndex (3,4,5),false,(132957/250000)⟩, ⟨areaIndex (2,3,5),false,(345397/500000)⟩,
   ⟨areaIndex (0,1,4),true,(182169/1000000)⟩, ⟨areaIndex (0,1,3),true,(17967/100000)⟩, ⟨areaIndex (3,4,9),true,(42339/125000)⟩,
   ⟨areaIndex (3,4,5),true,(154603/500000)⟩, ⟨areaIndex (2,3,5),true,(117043/250000)⟩, ⟨areaIndex (2,3,4),true,(19309/50000)⟩,
   ⟨areaIndex (1,4,9),true,(263193/500000)⟩, ⟨areaIndex (1,3,8),false,(481431/1000000)⟩, ⟨areaIndex (0,3,8),true,(63449/200000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 25,[40],⟨areaIndex (2,3,4),false,(669217/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,4, false⟩,[530, 540, 29, 12, 530],⟨areaIndex (0,4,8),false,(432463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[531, 541, 30, 13, 6, 50],⟨areaIndex (1,3,8),true,(294699/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[532, 542, 31, 14, 6, 528],⟨areaIndex (1,4,8),false,(432307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[533, 543, 32, 15, 573, 12],⟨areaIndex (2,3,8),true,(174371/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[534, 544, 33, 16, 19, 4],⟨areaIndex (2,4,8),false,(294389/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[535, 545, 34, 17, 38, 11],⟨areaIndex (3,8,9),true,(153219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,0,2, false⟩,[65, 22, 568, 572, 576, 20],⟨areaIndex (0,2,7),true,(25201/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[66, 23, 569, 573, 571, 14, 34],⟨areaIndex (4,5,7),true,(144911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,8), 7,4,9, false⟩,[67, 24, 570, 574, 536, 14, 542],⟨areaIndex (4,7,9),false,(26079/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[537, 27, 33, 34, 586, 53, 568],⟨areaIndex (1,2,7),true,(130901/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[537, 542, 34, 70, 60, 17, 16],⟨areaIndex (3,4,7),true,(359183/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(359183/1000000)⟩, ⟨areaIndex (1,2,7),true,(130901/1000000)⟩, ⟨areaIndex (4,7,9),false,(26079/62500)⟩,
   ⟨areaIndex (4,5,7),true,(144911/1000000)⟩, ⟨areaIndex (0,2,7),true,(25201/200000)⟩, ⟨areaIndex (3,8,9),true,(153219/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(294389/1000000)⟩, ⟨areaIndex (2,3,8),true,(174371/1000000)⟩, ⟨areaIndex (1,4,8),false,(432307/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(294699/1000000)⟩, ⟨areaIndex (0,4,8),false,(432463/1000000)⟩, ⟨areaIndex (2,3,4),false,(669217/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[537, 0, 566, 33, 585, 24, 575],⟨areaIndex (0,5,7),true,(31053/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[538, 552, 55, 10, 17, 542],⟨areaIndex (0,3,8),false,(441251/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[539, 553, 56, 11, 43, 20],⟨areaIndex (4,5,8),true,(15407/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[539, 40, 37, 36, 573, 561, 54],⟨areaIndex (2,7,9),true,(79491/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[12, 70, 566, 570, 46, 21, 9],⟨areaIndex (3,7,9),true,(19819/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[538, 548, 37, 39, 59, 2, 550],⟨areaIndex (4,7,8),true,(15159/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[70, 68, 69, 561, 594, 591, 65],⟨areaIndex (0,1,7),true,(130193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,2,5, false⟩,[20, 4, 556, 558, 21, 19],⟨areaIndex (2,5,8),false,(69567/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[537, 553, 13, 559, 39, 564, 4],⟨areaIndex (2,7,8),true,(58313/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[538, 554, 14, 560, 46, 12, 552],⟨areaIndex (5,7,8),true,(4601/40000)⟩⟩,
   .regular ⟨.polynomial 26,[583, 4],⟨areaIndex (0,3,4),true,(360561/500000)⟩⟩, .regular ⟨.polynomial 27,[573, 38],⟨areaIndex (1,3,4),true,(146219/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(146219/200000)⟩, ⟨areaIndex (0,3,4),true,(360561/500000)⟩, ⟨areaIndex (5,7,8),true,(4601/40000)⟩,
   ⟨areaIndex (2,7,8),true,(58313/500000)⟩, ⟨areaIndex (2,5,8),false,(69567/125000)⟩, ⟨areaIndex (0,1,7),true,(130193/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(15159/125000)⟩, ⟨areaIndex (3,7,9),true,(19819/100000)⟩, ⟨areaIndex (2,7,9),true,(79491/500000)⟩,
   ⟨areaIndex (4,5,8),true,(15407/125000)⟩, ⟨areaIndex (0,3,8),false,(441251/1000000)⟩, ⟨areaIndex (0,5,7),true,(31053/250000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 28,[5, 585, 574],⟨areaIndex (0,1,8),true,(316193/1000000)⟩⟩, .regular ⟨.polynomial 53,[17, 49, 569],⟨areaIndex (0,2,4),true,(444419/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[591, 13, 51],⟨areaIndex (0,3,5),true,(389053/1000000)⟩⟩, .regular ⟨.polynomial 32,[16, 581, 571],⟨areaIndex (1,2,4),true,(316901/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[582, 578, 10],⟨areaIndex (1,4,8),true,(38409/125000)⟩⟩, .regular ⟨.polynomial 35,[24, 56, 568],⟨areaIndex (2,3,4),true,(193563/500000)⟩⟩,
   .regular ⟨.polynomial 36,[574, 573, 21],⟨areaIndex (2,4,5),true,(330911/1000000)⟩⟩, .regular ⟨.polynomial 37,[574, 15, 562],⟨areaIndex (2,5,9),true,(172491/500000)⟩⟩,
   .regular ⟨.polynomial 38,[571, 569, 17],⟨areaIndex (3,4,5),true,(38657/125000)⟩⟩, .regular ⟨.polynomial 39,[572, 26, 566],⟨areaIndex (3,4,9),true,(339219/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 2, 580, 3, 36],⟨areaIndex (2,4,9),true,(5947/25000)⟩⟩, .regular ⟨.polynomial 41,[604, 574, 46, 5, 564],⟨areaIndex (2,3,8),true,(174727/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(174727/1000000)⟩, ⟨areaIndex (2,4,9),true,(5947/25000)⟩, ⟨areaIndex (3,4,9),true,(339219/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(38657/125000)⟩, ⟨areaIndex (2,5,9),true,(172491/500000)⟩, ⟨areaIndex (2,4,5),true,(330911/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(193563/500000)⟩, ⟨areaIndex (1,4,8),true,(38409/125000)⟩, ⟨areaIndex (1,2,4),true,(316901/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(389053/1000000)⟩, ⟨areaIndex (0,2,4),true,(444419/1000000)⟩, ⟨areaIndex (0,1,8),true,(316193/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 4,[605, 2, 13, 582, 35],⟨areaIndex (0,3,9),true,(233369/1000000)⟩⟩, .regular ⟨.polynomial 5,[48, 3, 0, 576, 566],⟨areaIndex (3,8,9),true,(9591/62500)⟩⟩,
   .regular ⟨.polynomial 6,[56, 4, 14, 584, 37],⟨areaIndex (1,3,9),true,(85953/500000)⟩⟩, .regular ⟨.polynomial 43,[42, 6, 602, 15, 568],⟨areaIndex (1,4,5),true,(73767/500000)⟩⟩,
   .regular ⟨.polynomial 8,[43, 579, 17, 11, 565],⟨areaIndex (0,4,8),true,(135281/500000)⟩⟩, .regular ⟨.polynomial 54,[15, 574, 0, 6, 568],⟨areaIndex (2,4,8),true,(60171/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 581, 13, 9, 567],⟨areaIndex (4,5,8),true,(61677/500000)⟩⟩, .regular ⟨.polynomial 57,[574, 20, 26, 606, 59, 67, 570],⟨areaIndex (3,5,7),true,(86403/500000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 605, 583, 25, 15, 609, 54],⟨areaIndex (0,4,7),true,(45147/200000)⟩⟩, .regular ⟨.polynomial 45,[11, 26, 54, 610, 6, 0, 570],⟨areaIndex (0,7,9),true,(37411/250000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 27, 609, 67, 19, 600, 575],⟨areaIndex (1,5,7),true,(29589/250000)⟩⟩, .regular ⟨.polynomial 11,[24, 597, 586, 28, 58, 601, 45],⟨areaIndex (1,3,7),true,(50259/200000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(50259/200000)⟩, ⟨areaIndex (1,5,7),true,(29589/250000)⟩, ⟨areaIndex (0,7,9),true,(37411/250000)⟩,
   ⟨areaIndex (0,4,7),true,(45147/200000)⟩, ⟨areaIndex (3,5,7),true,(86403/500000)⟩, ⟨areaIndex (4,5,8),true,(61677/500000)⟩,
   ⟨areaIndex (2,4,8),true,(60171/500000)⟩, ⟨areaIndex (0,4,8),true,(135281/500000)⟩, ⟨areaIndex (1,4,5),true,(73767/500000)⟩,
   ⟨areaIndex (1,3,9),true,(85953/500000)⟩, ⟨areaIndex (3,8,9),true,(9591/62500)⟩, ⟨areaIndex (0,3,9),true,(233369/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 47,[64, 37, 16, 0, 594, 1, 50],⟨areaIndex (1,7,9),true,(98571/500000)⟩⟩, .regular ⟨.polynomial 60,[595, 603, 10, 593, 607, 37, 39],⟨areaIndex (1,2,3),true,(139097/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[66, 594, 18, 38, 596, 41, 52],⟨areaIndex (4,7,9),true,(119233/500000)⟩⟩, .regular ⟨.polynomial 12,[58, 584, 19, 590, 597, 8, 45],⟨areaIndex (3,5,9),true,(5917/20000)⟩⟩,
   .regular ⟨.polynomial 58,[617, 585, 613, 18, 63, 1, 579],⟨areaIndex (3,7,8),true,(65953/500000)⟩⟩, .regular ⟨.polynomial 17,[618, 40, 9],⟨areaIndex (0,3,5),true,(195009/500000)⟩⟩,
   .regular ⟨.polynomial 59,[619, 615, 1],⟨areaIndex (0,3,8),true,(158953/500000)⟩⟩, .regular ⟨.polynomial 18,[580, 26, 594],⟨areaIndex (1,3,8),false,(240653/500000)⟩⟩,
   .regular ⟨.polynomial 19,[610, 7, 5],⟨areaIndex (1,4,9),true,(16519/31250)⟩⟩, .regular ⟨.polynomial 20,[21, 15, 596],⟨areaIndex (2,3,4),true,(388069/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[597, 595, 15],⟨areaIndex (3,4,5),true,(154677/500000)⟩⟩, .regular ⟨.polynomial 22,[598, 21, 592],⟨areaIndex (3,4,9),true,(5304/15625)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(5304/15625)⟩, ⟨areaIndex (3,4,5),true,(154677/500000)⟩, ⟨areaIndex (2,3,4),true,(388069/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(16519/31250)⟩, ⟨areaIndex (1,3,8),false,(240653/500000)⟩, ⟨areaIndex (0,3,8),true,(158953/500000)⟩,
   ⟨areaIndex (0,3,5),true,(195009/500000)⟩, ⟨areaIndex (3,7,8),true,(65953/500000)⟩, ⟨areaIndex (3,5,9),true,(5917/20000)⟩,
   ⟨areaIndex (4,7,9),true,(119233/500000)⟩, ⟨areaIndex (1,2,3),true,(139097/1000000)⟩, ⟨areaIndex (1,7,9),true,(98571/500000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [35, 46] ⟨areaIndex (0,1,3),true,(179809/1000000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [36, 57] ⟨areaIndex (0,1,4),true,(182573/1000000)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(345323/500000)⟩⟩, .regular ⟨.polynomial 25,[32],⟨areaIndex (2,3,4),false,(669089/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[593, 603, 23, 9, 3, 40],⟨areaIndex (1,3,8),true,(73911/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[594, 604, 24, 10, 3, 590],⟨areaIndex (1,4,8),false,(431571/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[595, 605, 25, 11, 635, 8],⟨areaIndex (2,3,8),true,(87693/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[596, 606, 26, 12, 30, 7],⟨areaIndex (3,8,9),true,(153811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,8), 7,4,5, false⟩,[54, 15, 629, 633, 631, 9, 25],⟨areaIndex (4,5,7),true,(144997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[596, 18, 23, 24, 645, 41, 627],⟨areaIndex (1,2,7),true,(131149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[596, 601, 24, 57, 47, 11, 10],⟨areaIndex (3,4,7),true,(359423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[596, 0, 625, 23, 644, 17, 634],⟨areaIndex (0,5,7),true,(124333/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(124333/1000000)⟩, ⟨areaIndex (3,4,7),true,(359423/1000000)⟩, ⟨areaIndex (1,2,7),true,(131149/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(144997/1000000)⟩, ⟨areaIndex (3,8,9),true,(153811/1000000)⟩, ⟨areaIndex (2,3,8),true,(87693/500000)⟩,
   ⟨areaIndex (1,4,8),false,(431571/1000000)⟩, ⟨areaIndex (1,3,8),true,(73911/250000)⟩, ⟨areaIndex (2,3,4),false,(669089/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(345323/500000)⟩, ⟨areaIndex (0,1,4),true,(182573/1000000)⟩, ⟨areaIndex (0,1,3),true,(179809/1000000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,0,3, true⟩,[597, 611, 43, 7, 11, 601],⟨areaIndex (0,3,8),false,(110279/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[598, 612, 44, 8, 33, 14],⟨areaIndex (4,5,8),true,(30847/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[598, 30, 27, 26, 632, 620, 42],⟨areaIndex (2,7,9),true,(79659/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,4), 7,3,9, true⟩,[9, 57, 625, 629, 36, 15, 7],⟨areaIndex (3,7,9),true,(1989/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[597, 607, 27, 29, 47, 2, 609],⟨areaIndex (4,7,8),true,(60679/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,0,1, false⟩,[57, 55, 56, 620, 653, 650, 52],⟨areaIndex (0,1,7),true,(16287/125000)⟩⟩,
   .regular ⟨.polynomial 26,[639, 1],⟨areaIndex (0,3,4),true,(90151/125000)⟩⟩, .regular ⟨.polynomial 27,[629, 26],⟨areaIndex (1,3,4),true,(182939/250000)⟩⟩,
   .regular ⟨.polynomial 28,[2, 641, 630],⟨areaIndex (0,1,8),true,(39537/125000)⟩⟩, .regular ⟨.polynomial 32,[11, 635, 625],⟨areaIndex (1,2,4),true,(317149/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[636, 632, 5],⟨areaIndex (1,4,8),true,(153679/500000)⟩⟩, .regular ⟨.polynomial 35,[16, 41, 622],⟨areaIndex (2,3,4),true,(48591/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(48591/125000)⟩, ⟨areaIndex (1,4,8),true,(153679/500000)⟩, ⟨areaIndex (1,2,4),true,(317149/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(39537/125000)⟩, ⟨areaIndex (1,3,4),true,(182939/250000)⟩, ⟨areaIndex (0,3,4),true,(90151/125000)⟩,
   ⟨areaIndex (0,1,7),true,(16287/125000)⟩, ⟨areaIndex (4,7,8),true,(60679/500000)⟩, ⟨areaIndex (3,7,9),true,(1989/10000)⟩,
   ⟨areaIndex (2,7,9),true,(79659/500000)⟩, ⟨areaIndex (4,5,8),true,(30847/250000)⟩, ⟨areaIndex (0,3,8),false,(110279/250000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 36,[628, 627, 15],⟨areaIndex (2,4,5),true,(330997/1000000)⟩⟩, .regular ⟨.polynomial 37,[628, 10, 616],⟨areaIndex (2,5,9),true,(172659/500000)⟩⟩,
   .regular ⟨.polynomial 38,[625, 623, 12],⟨areaIndex (3,4,5),true,(77347/250000)⟩⟩, .regular ⟨.polynomial 39,[626, 19, 620],⟨areaIndex (3,4,9),true,(339811/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[4, 2, 634, 3, 25],⟨areaIndex (2,4,9),true,(59733/250000)⟩⟩, .regular ⟨.polynomial 4,[658, 1, 10, 635, 25],⟨areaIndex (0,3,9),true,(116829/500000)⟩⟩,
   .regular ⟨.polynomial 5,[35, 2, 0, 629, 619],⟨areaIndex (3,8,9),true,(153977/1000000)⟩⟩, .regular ⟨.polynomial 6,[41, 3, 11, 637, 27],⟨areaIndex (1,3,9),true,(172353/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[30, 5, 655, 12, 621],⟨areaIndex (1,4,5),true,(18473/125000)⟩⟩, .regular ⟨.polynomial 8,[31, 632, 14, 10, 618],⟨areaIndex (0,4,8),true,(54141/200000)⟩⟩,
   .regular ⟨.polynomial 44,[1, 633, 11, 7, 619],⟨areaIndex (4,5,8),true,(1929/15625)⟩⟩, .regular ⟨.polynomial 57,[626, 16, 19, 658, 43, 50, 622],⟨areaIndex (3,5,7),true,(173471/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(173471/1000000)⟩, ⟨areaIndex (4,5,8),true,(1929/15625)⟩, ⟨areaIndex (0,4,8),true,(54141/200000)⟩,
   ⟨areaIndex (1,4,5),true,(18473/125000)⟩, ⟨areaIndex (1,3,9),true,(172353/1000000)⟩, ⟨areaIndex (3,8,9),true,(153977/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(116829/500000)⟩, ⟨areaIndex (2,4,9),true,(59733/250000)⟩, ⟨areaIndex (3,4,9),true,(339811/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(77347/250000)⟩, ⟨areaIndex (2,5,9),true,(172659/500000)⟩, ⟨areaIndex (2,4,5),true,(330997/1000000)⟩] ++ state49

theorem steps50_checked : replay facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 61,[46, 51, 12, 18, 14, 661, 621],⟨areaIndex (0,2,7),true,(126527/1000000)⟩⟩, .regular ⟨.polynomial 10,[17, 658, 636, 19, 14, 662, 41],⟨areaIndex (0,4,7),true,(112979/500000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 20, 41, 663, 6, 0, 623],⟨areaIndex (0,7,9),true,(150163/1000000)⟩⟩, .regular ⟨.polynomial 48,[20, 24, 11, 2, 9, 643, 626],⟨areaIndex (2,3,7),true,(8181/40000)⟩⟩,
   .regular ⟨.polynomial 49,[48, 644, 14, 29, 646, 31, 37],⟨areaIndex (4,7,9),true,(239071/1000000)⟩⟩, .regular ⟨.polynomial 58,[666, 634, 662, 13, 46, 0, 628],⟨areaIndex (3,7,8),true,(132367/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[5, 4, 646],⟨areaIndex (0,2,4),true,(89097/200000)⟩⟩, .regular ⟨.polynomial 17,[668, 31, 7],⟨areaIndex (0,3,5),true,(97701/250000)⟩⟩,
   .regular ⟨.polynomial 59,[669, 665, 2],⟨areaIndex (0,3,8),true,(318367/1000000)⟩⟩, .regular ⟨.polynomial 55,[5, 648, 9],⟨areaIndex (2,3,5),true,(117749/250000)⟩⟩,
   .regular ⟨.polynomial 21,[645, 643, 11],⟨areaIndex (3,4,5),true,(19341/62500)⟩⟩, .regular ⟨.polynomial 22,[646, 16, 640],⟨areaIndex (3,4,9),true,(339977/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(339977/1000000)⟩, ⟨areaIndex (3,4,5),true,(19341/62500)⟩, ⟨areaIndex (2,3,5),true,(117749/250000)⟩,
   ⟨areaIndex (0,3,8),true,(318367/1000000)⟩, ⟨areaIndex (0,3,5),true,(97701/250000)⟩, ⟨areaIndex (0,2,4),true,(89097/200000)⟩,
   ⟨areaIndex (3,7,8),true,(132367/1000000)⟩, ⟨areaIndex (4,7,9),true,(239071/1000000)⟩, ⟨areaIndex (2,3,7),true,(8181/40000)⟩,
   ⟨areaIndex (0,7,9),true,(150163/1000000)⟩, ⟨areaIndex (0,4,7),true,(112979/500000)⟩, ⟨areaIndex (0,2,7),true,(126527/1000000)⟩] ++ state50

theorem steps51_checked : replay facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.support 51 ⟨areaIndex (0,1,8), areaIndex (0,3,8), areaIndex (0,1,3), (1023/1000)⟩ [27, 35] ⟨areaIndex (0,1,3),true,(179909/1000000)⟩, .support 23 ⟨areaIndex (0,1,8), areaIndex (1,4,8), areaIndex (0,1,4), (1023/1000)⟩ [28, 43] ⟨areaIndex (0,1,4),true,(9143/50000)⟩,
   .regular ⟨.polynomial 24,[3],⟨areaIndex (2,3,5),false,(43159/62500)⟩⟩, .regular ⟨.polynomial 24,[5],⟨areaIndex (3,4,5),false,(132251/250000)⟩⟩,
   .regular ⟨.polynomial 25,[27],⟨areaIndex (2,3,4),false,(669003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[642, 652, 19, 8, 4, 33],⟨areaIndex (1,3,8),true,(18519/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[643, 653, 20, 9, 4, 639],⟨areaIndex (1,4,8),false,(431057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[644, 654, 21, 10, 12, 2],⟨areaIndex (2,4,8),false,(293267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[642, 647, 17, 44, 37, 9, 8],⟨areaIndex (3,4,7),true,(35959/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,4,5, false⟩,[642, 656, 34, 3, 24, 10],⟨areaIndex (4,5,8),true,(3087/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,2,9, false⟩,[6, 0, 655, 657, 664, 29, 32],⟨areaIndex (2,8,9),true,(163013/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(163013/1000000)⟩, ⟨areaIndex (4,5,8),true,(3087/25000)⟩, ⟨areaIndex (3,4,7),true,(35959/100000)⟩,
   ⟨areaIndex (2,4,8),false,(293267/1000000)⟩, ⟨areaIndex (1,4,8),false,(431057/1000000)⟩, ⟨areaIndex (1,3,8),true,(18519/62500)⟩,
   ⟨areaIndex (2,3,4),false,(669003/1000000)⟩, ⟨areaIndex (3,4,5),false,(132251/250000)⟩, ⟨areaIndex (2,3,5),false,(43159/62500)⟩,
   ⟨areaIndex (0,1,4),true,(9143/50000)⟩, ⟨areaIndex (0,1,3),true,(179909/1000000)⟩] ++ state51

theorem steps52_checked : replay facts clauses state51 steps52 = some state52 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(39537/125000)⟩, ⟨areaIndex (0,3,4),true,(90151/125000)⟩,
   ⟨areaIndex (0,3,5),true,(97701/250000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(318367/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(112979/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(182939/250000)⟩,
   ⟨areaIndex (1,4,8),true,(153679/500000)⟩, ⟨areaIndex (1,4,8),false,(431057/1000000)⟩, ⟨areaIndex (2,3,5),false,(43159/62500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),false,(293267/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(163013/1000000)⟩, ⟨areaIndex (3,4,5),true,(19341/62500)⟩, ⟨areaIndex (3,4,7),true,(35959/100000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(339977/1000000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hb46 := replay_sound hs hx hr hb45 steps45_checked
  have hb47 := replay_sound hs hx hr hb46 steps46_checked
  have hb48 := replay_sound hs hx hr hb47 steps47_checked
  have hb49 := replay_sound hs hx hr hb48 steps48_checked
  have hb50 := replay_sound hs hx hr hb49 steps49_checked
  have hb51 := replay_sound hs hx hr hb50 steps50_checked
  have hb52 := replay_sound hs hx hr hb51 steps51_checked
  have hb53 := replay_sound hs hx hr hb52 steps52_checked
  have hsub : exported.all (state52.contains) = true := by decide +kernel
  intro e he
  exact hb53 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RppmpmmmpStage1
