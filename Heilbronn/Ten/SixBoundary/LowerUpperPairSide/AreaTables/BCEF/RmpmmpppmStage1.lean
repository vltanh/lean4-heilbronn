module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmmpppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26121/200000),(544167/1000000)), ((10697/100000),(34067/125000)), ((573057/1000000),(408467/500000)), ((329647/500000),(907/1000)), ((10697/100000),(34067/125000)), ((329647/500000),(999801/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((496087/1000000),(141483/200000)), ((34519/250000),(90079/250000)), ((278309/500000),(408467/500000)), ((69857/125000),(424583/500000)), ((215851/250000),(1)), ((398989/1000000),(304403/500000))]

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
   Bracket.fact (2,4,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (3,5,7) true,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (2,4,8) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(130171811349/250000000000)⟩, ⟨areaIndex (3,4,9),false,(46637249133/100000000000)⟩, ⟨areaIndex (2,4,9),false,(355349781061/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(849683909/1000000000)⟩, ⟨areaIndex (1,3,5),false,(98987407703/100000000000)⟩, ⟨areaIndex (1,3,4),false,(89303/100000)⟩,
   ⟨areaIndex (1,2,9),false,(54028792873/125000000000)⟩, ⟨areaIndex (1,2,3),false,(160984337/250000000)⟩, ⟨areaIndex (0,3,4),false,(81284113767/100000000000)⟩,
   ⟨areaIndex (0,1,4),false,(34067/125000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(31143412081/62500000000)⟩, ⟨areaIndex (1,5,8),true,(84900484231/250000000000)⟩,
   ⟨areaIndex (1,4,9),true,(147717/250000)⟩, ⟨areaIndex (1,4,8),true,(142041/500000)⟩, ⟨areaIndex (1,4,7),true,(223551/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(10697/100000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(329647/500000)⟩,
   ⟨areaIndex (1,3,4),true,(90933/125000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(300521/1000000)⟩, ⟨areaIndex (0,4,9),true,(93987895257/250000000000)⟩,
   ⟨areaIndex (0,4,8),true,(17060164533/100000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(44618493189/125000000000)⟩, ⟨areaIndex (0,2,8),true,(311310781479/1000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(319427835471/1000000000000)⟩, ⟨areaIndex (0,2,3),true,(433573932273/1000000000000)⟩,
   ⟨areaIndex (0,1,9),true,(1414739159/10000000000)⟩, ⟨areaIndex (0,1,8),true,(185167349/1562500000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(10697/100000)⟩, ⟨areaIndex (0,1,3),true,(18715886233/100000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (130171811349/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (46637249133/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (355349781061/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (849683909/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (98987407703/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (89303/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (54028792873/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (160984337/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (81284113767/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (34067/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (31143412081/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (84900484231/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (147717/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,8) false true
      [((1),[4, 11]), ((-1),[1, 11]), ((-1),[10]), ((1),[1])] (142041/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (223551/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (10697/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (329647/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (90933/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (300521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (93987895257/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (17060164533/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (44618493189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (311310781479/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (319427835471/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (433573932273/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (1414739159/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (185167349/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10697/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (18715886233/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,4,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,8⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 8 2 3 4 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 7 2 3 4 9

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 8 2 3 4 9

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 9 0 2 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 9 2 4 7 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 9 2 5 7 8

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 3 4 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 7 1 3 4 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 4 9 0 3 5 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 9 0 1 2 3

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 1 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,2,7,8)

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .affine (0,2,7,9)

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .affine (0,3,5,8)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (1,2,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,4,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,4,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def terms27 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation31 : Relation := .fan (0,2,3) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (0,2,8) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,3,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,3,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (2,3,4) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (2,5,8) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,3,4,7,8⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,1,2,3,8⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 4 0 3 5 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 2 4 1 3 7 9

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 2 7 1 3 4 5

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 5 0 2 4 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 8 9 2 3 4 5

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (0,3,4,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,2,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 1 7 8 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 4 7 1 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 0 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 8 9 1 3 4 7

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨4,1,2,5,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 5 0 2 3 4

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (3,4,7,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .fan (3,4,7) 8

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .fan (2,4,8) 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,2,7,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[5, 34, 16],⟨areaIndex (1,4,8),false,(70703/100000)⟩⟩, .regular ⟨.polynomial 1,[57, 44, 54, 50, 10],⟨areaIndex (0,2,5),true,(2199/15625)⟩⟩,
   .regular ⟨.polynomial 2,[42, 26, 39, 28, 9],⟨areaIndex (2,4,9),true,(344093/1000000)⟩⟩, .regular ⟨.polynomial 3,[58, 19, 47, 39, 11],⟨areaIndex (1,3,8),true,(20929/200000)⟩⟩,
   .regular ⟨.polynomial 4,[54, 20, 48, 30, 12],⟨areaIndex (2,3,8),true,(129009/1000000)⟩⟩, .regular ⟨.polynomial 5,[55, 20, 51, 29, 8],⟨areaIndex (0,3,9),true,(45359/250000)⟩⟩,
   .regular ⟨.polynomial 6,[55, 23, 49, 32, 14],⟨areaIndex (2,4,5),true,(115949/1000000)⟩⟩, .regular ⟨.polynomial 7,[40, 22, 37, 24, 12],⟨areaIndex (4,5,9),true,(11869/125000)⟩⟩,
   .regular ⟨.polynomial 8,[23, 55, 5, 52, 32, 50, 11],⟨areaIndex (0,8,9),true,(31711/200000)⟩⟩, .regular ⟨.polynomial 9,[35, 36, 24, 48, 33, 41, 11],⟨areaIndex (1,3,7),true,(156577/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[25, 48, 7, 6, 34, 41, 13],⟨areaIndex (1,8,9),true,(82541/500000)⟩⟩, .regular ⟨.polynomial 11,[59, 0, 30, 62, 58, 38, 17],⟨areaIndex (0,7,8),true,(66471/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(66471/500000)⟩, ⟨areaIndex (1,8,9),true,(82541/500000)⟩, ⟨areaIndex (1,3,7),true,(156577/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(31711/200000)⟩, ⟨areaIndex (4,5,9),true,(11869/125000)⟩, ⟨areaIndex (2,4,5),true,(115949/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(45359/250000)⟩, ⟨areaIndex (2,3,8),true,(129009/1000000)⟩, ⟨areaIndex (1,3,8),true,(20929/200000)⟩,
   ⟨areaIndex (2,4,9),true,(344093/1000000)⟩, ⟨areaIndex (0,2,5),true,(2199/15625)⟩, ⟨areaIndex (1,4,8),false,(70703/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[35, 1, 31, 42, 34, 39, 18],⟨areaIndex (4,7,8),true,(222683/1000000)⟩⟩, .regular ⟨.polynomial 13,[34, 2, 32, 41, 33, 40, 19],⟨areaIndex (5,7,8),true,(50691/250000)⟩⟩,
   .regular ⟨.polynomial 14,[25, 38, 24, 39, 6, 9, 17],⟨areaIndex (5,8,9),true,(20111/200000)⟩⟩, .regular ⟨.polynomial 15,[51, 34, 31, 54, 11, 38, 14],⟨areaIndex (2,3,7),true,(24337/200000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 26, 30, 57, 60, 8, 17],⟨areaIndex (0,5,8),true,(149539/1000000)⟩⟩, .regular ⟨.polynomial 17,[73, 30, 67, 44, 72, 35, 24],⟨areaIndex (0,7,9),true,(2577/25000)⟩⟩,
   .regular ⟨.polynomial 18,[44, 45, 54, 36, 58, 31, 25],⟨areaIndex (4,7,9),true,(49739/200000)⟩⟩, .regular ⟨.polynomial 19,[67, 7, 38],⟨areaIndex (0,2,8),true,(159471/500000)⟩⟩,
   .regular ⟨.polynomial 20,[68, 2, 38],⟨areaIndex (0,2,9),true,(7227/25000)⟩⟩, .regular ⟨.polynomial 21,[65, 4, 35],⟨areaIndex (0,3,5),true,(335539/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[61, 12, 6],⟨areaIndex (1,2,3),true,(185631/500000)⟩⟩, .regular ⟨.polynomial 23,[26, 7, 46],⟨areaIndex (3,4,7),false,(634999/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(634999/1000000)⟩, ⟨areaIndex (1,2,3),true,(185631/500000)⟩, ⟨areaIndex (0,3,5),true,(335539/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(7227/25000)⟩, ⟨areaIndex (0,2,8),true,(159471/500000)⟩, ⟨areaIndex (4,7,9),true,(49739/200000)⟩,
   ⟨areaIndex (0,7,9),true,(2577/25000)⟩, ⟨areaIndex (0,5,8),true,(149539/1000000)⟩, ⟨areaIndex (2,3,7),true,(24337/200000)⟩,
   ⟨areaIndex (5,8,9),true,(20111/200000)⟩, ⟨areaIndex (5,7,8),true,(50691/250000)⟩, ⟨areaIndex (4,7,8),true,(222683/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 43, 11],⟨areaIndex (2,4,8),true,(408683/1000000)⟩⟩, .regular ⟨.polynomial 25,[48, 43, 6],⟨areaIndex (2,4,9),true,(86939/200000)⟩⟩,
   .regular ⟨.polynomial 26,[47, 45, 12],⟨areaIndex (2,5,8),true,(97191/250000)⟩⟩, .regular ⟨.polynomial 27,[4],⟨areaIndex (1,2,5),true,(185631/500000)⟩⟩,
   .regular ⟨.polynomial 28,[45],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, false⟩,[37, 45, 71, 73, 83, 34],⟨areaIndex (1,4,8),false,(338221/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, false⟩,[38, 46, 72, 74, 79, 33],⟨areaIndex (2,4,8),false,(618707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[39, 47, 73, 75, 10, 55, 5],⟨areaIndex (2,8,9),true,(4829/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[38, 50, 59, 71, 87, 82, 26],⟨areaIndex (0,3,7),true,(118459/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[39, 51, 60, 72, 85, 13, 24],⟨areaIndex (0,7,8),true,(681/4000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[40, 52, 61, 73, 70, 60, 49],⟨areaIndex (3,4,7),true,(92957/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[41, 53, 62, 74, 31, 30, 47],⟨areaIndex (3,7,8),true,(103253/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(103253/1000000)⟩, ⟨areaIndex (3,4,7),true,(92957/200000)⟩, ⟨areaIndex (0,7,8),true,(681/4000)⟩,
   ⟨areaIndex (0,3,7),true,(118459/500000)⟩, ⟨areaIndex (2,8,9),true,(4829/31250)⟩, ⟨areaIndex (2,4,8),false,(618707/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(338221/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(185631/500000)⟩,
   ⟨areaIndex (2,5,8),true,(97191/250000)⟩, ⟨areaIndex (2,4,9),true,(86939/200000)⟩, ⟨areaIndex (2,4,8),true,(408683/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[42, 54, 63, 75, 65, 9, 21],⟨areaIndex (5,7,8),true,(107/500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[40, 2, 60, 21, 9, 72, 70],⟨areaIndex (1,5,7),true,(311993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[41, 3, 61, 22, 41],⟨areaIndex (2,4,7),false,(131607/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[42, 4, 62, 23, 10, 56],⟨areaIndex (3,5,7),false,(132903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[43, 56, 15, 35, 96, 95, 94],⟨areaIndex (0,1,8),true,(140409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[44, 57, 16, 36, 90, 87],⟨areaIndex (0,4,8),true,(206647/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[45, 58, 17, 37, 40, 20, 85],⟨areaIndex (0,5,8),true,(214881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 59, 18, 38, 15, 78, 76],⟨areaIndex (1,5,8),true,(80311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[13, 31, 63, 67, 93, 24],⟨areaIndex (0,2,7),true,(19191/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,3, false⟩,[14, 32, 64, 68, 71, 40],⟨areaIndex (2,3,7),true,(123709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[15, 33, 65, 69, 70, 61, 58],⟨areaIndex (3,7,9),true,(60479/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,3, false⟩,[23, 34, 11, 63, 73, 1],⟨areaIndex (2,3,8),true,(32741/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(32741/250000)⟩, ⟨areaIndex (3,7,9),true,(60479/500000)⟩, ⟨areaIndex (2,3,7),true,(123709/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(19191/200000)⟩, ⟨areaIndex (1,5,8),true,(80311/200000)⟩, ⟨areaIndex (0,5,8),true,(214881/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(206647/1000000)⟩, ⟨areaIndex (0,1,8),true,(140409/1000000)⟩, ⟨areaIndex (3,5,7),false,(132903/200000)⟩,
   ⟨areaIndex (2,4,7),false,(131607/500000)⟩, ⟨areaIndex (1,5,7),true,(311993/1000000)⟩, ⟨areaIndex (5,7,8),true,(107/500)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 11, 12, 62, 51, 41, 9],⟨areaIndex (2,4,8),false,(308783/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[49, 34, 61, 63, 39, 11, 76],⟨areaIndex (1,7,8),true,(18049/125000)⟩⟩,
   .regular ⟨.polynomial 29,[69, 14],⟨areaIndex (2,3,4),true,(703103/1000000)⟩⟩, .regular ⟨.polynomial 30,[70, 15],⟨areaIndex (2,3,5),true,(703103/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[7, 19, 6],⟨areaIndex (0,2,3),true,(228291/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 19, 72],⟨areaIndex (0,2,8),true,(71841/200000)⟩⟩,
   .regular ⟨.polynomial 33,[98, 12, 70],⟨areaIndex (0,3,4),true,(392647/1000000)⟩⟩, .regular ⟨.polynomial 34,[99, 12, 69],⟨areaIndex (0,3,5),true,(400881/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 46, 10],⟨areaIndex (1,2,3),true,(186643/500000)⟩⟩, .regular ⟨.polynomial 36,[96, 7, 76],⟨areaIndex (1,2,8),true,(41299/125000)⟩⟩,
   .regular ⟨.polynomial 37,[61, 12, 81],⟨areaIndex (3,4,7),false,(25319/40000)⟩⟩, .regular ⟨.polynomial 38,[80, 78, 22],⟨areaIndex (2,5,8),true,(2/5)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(2/5)⟩, ⟨areaIndex (3,4,7),false,(25319/40000)⟩, ⟨areaIndex (1,2,8),true,(41299/125000)⟩,
   ⟨areaIndex (1,2,3),true,(186643/500000)⟩, ⟨areaIndex (0,3,5),true,(400881/1000000)⟩, ⟨areaIndex (0,3,4),true,(392647/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(71841/200000)⟩, ⟨areaIndex (0,2,3),true,(228291/500000)⟩, ⟨areaIndex (2,3,5),true,(703103/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(703103/1000000)⟩, ⟨areaIndex (1,7,8),true,(18049/125000)⟩, ⟨areaIndex (2,4,8),false,(308783/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[109, 79, 6, 83, 11],⟨areaIndex (0,2,7),true,(25549/250000)⟩⟩, .regular ⟨.polynomial 40,[4, 54, 33, 10, 32],⟨areaIndex (1,2,4),true,(335521/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 81, 4, 85, 13],⟨areaIndex (1,2,7),true,(2507/25000)⟩⟩, .regular ⟨.polynomial 42,[11, 86, 17, 56, 66],⟨areaIndex (2,5,7),true,(93837/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 83, 16, 87, 15],⟨areaIndex (2,3,7),true,(125603/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 80, 10, 89, 68],⟨areaIndex (0,3,9),true,(96449/500000)⟩⟩,
   .regular ⟨.polynomial 44,[102, 19, 56, 81, 7],⟨areaIndex (1,3,9),true,(208029/1000000)⟩⟩, .regular ⟨.polynomial 45,[116, 83, 12, 42, 70],⟨areaIndex (0,4,8),true,(111909/500000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 85, 101, 17, 73],⟨areaIndex (2,4,5),true,(119161/1000000)⟩⟩, .regular ⟨.polynomial 47,[7, 85, 105, 44, 72],⟨areaIndex (1,4,8),true,(19331/50000)⟩⟩,
   .regular ⟨.polynomial 48,[103, 80, 100, 81, 40],⟨areaIndex (4,5,9),true,(95941/1000000)⟩⟩, .regular ⟨.polynomial 49,[124, 19, 15, 43, 75],⟨areaIndex (0,2,5),true,(216411/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(216411/1000000)⟩, ⟨areaIndex (4,5,9),true,(95941/1000000)⟩, ⟨areaIndex (1,4,8),true,(19331/50000)⟩,
   ⟨areaIndex (2,4,5),true,(119161/1000000)⟩, ⟨areaIndex (0,4,8),true,(111909/500000)⟩, ⟨areaIndex (1,3,9),true,(208029/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(96449/500000)⟩, ⟨areaIndex (2,3,7),true,(125603/1000000)⟩, ⟨areaIndex (2,5,7),true,(93837/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(2507/25000)⟩, ⟨areaIndex (1,2,4),true,(335521/1000000)⟩, ⟨areaIndex (0,2,7),true,(25549/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 8,[87, 18, 46, 116, 96, 4, 75],⟨areaIndex (0,8,9),true,(190023/1000000)⟩⟩, .regular ⟨.polynomial 10,[88, 15, 47, 69, 97, 3, 76],⟨areaIndex (1,8,9),true,(204339/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[97, 0, 93, 104, 49, 101, 80],⟨areaIndex (4,7,8),true,(32379/125000)⟩⟩, .regular ⟨.polynomial 13,[11, 1, 94, 103, 15, 102, 81],⟨areaIndex (5,7,8),true,(237641/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[20, 51, 90, 125, 120, 7, 79],⟨areaIndex (0,5,8),true,(240821/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 15, 104, 26, 10, 100, 79],⟨areaIndex (1,3,7),true,(44083/250000)⟩⟩,
   .regular ⟨.polynomial 52,[95, 15, 111, 13, 113, 101, 83],⟨areaIndex (2,5,7),true,(94147/1000000)⟩⟩, .regular ⟨.polynomial 15,[115, 98, 95, 16, 75, 102, 49],⟨areaIndex (2,3,7),true,(32047/250000)⟩⟩,
   .regular ⟨.polynomial 53,[129, 94, 55, 24, 26, 97, 51],⟨areaIndex (0,4,8),true,(31277/125000)⟩⟩, .regular ⟨.polynomial 17,[137, 34, 28, 108, 136, 99, 88],⟨areaIndex (0,7,9),true,(2761/25000)⟩⟩,
   .regular ⟨.polynomial 18,[31, 109, 118, 100, 20, 35, 89],⟨areaIndex (4,7,9),true,(4213/15625)⟩⟩, .regular ⟨.polynomial 54,[100, 51, 14, 95, 31, 93, 86],⟨areaIndex (5,8,9),true,(3341/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(3341/31250)⟩, ⟨areaIndex (4,7,9),true,(4213/15625)⟩, ⟨areaIndex (0,7,9),true,(2761/25000)⟩,
   ⟨areaIndex (0,4,8),true,(31277/125000)⟩, ⟨areaIndex (2,3,7),true,(32047/250000)⟩, ⟨areaIndex (2,5,7),true,(94147/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(44083/250000)⟩, ⟨areaIndex (0,5,8),true,(240821/1000000)⟩, ⟨areaIndex (5,7,8),true,(237641/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(32379/125000)⟩, ⟨areaIndex (1,8,9),true,(204339/1000000)⟩, ⟨areaIndex (0,8,9),true,(190023/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[23, 51, 4],⟨areaIndex (0,2,3),true,(233651/500000)⟩⟩, .regular ⟨.polynomial 19,[24, 51, 104],⟨areaIndex (0,2,8),true,(182723/500000)⟩⟩,
   .regular ⟨.polynomial 20,[25, 4, 104],⟨areaIndex (0,2,9),true,(76409/250000)⟩⟩, .regular ⟨.polynomial 56,[131, 6, 103],⟨areaIndex (0,3,4),true,(54527/125000)⟩⟩,
   .regular ⟨.polynomial 21,[132, 11, 102],⟨areaIndex (0,3,5),true,(426821/1000000)⟩⟩, .regular ⟨.polynomial 22,[26, 11, 9],⟨areaIndex (1,2,3),true,(253/625)⟩⟩,
   .regular ⟨.polynomial 57,[27, 40, 109],⟨areaIndex (1,2,8),true,(42209/125000)⟩⟩, .regular ⟨.polynomial 23,[94, 11, 114],⟨areaIndex (3,4,7),false,(39281/62500)⟩⟩,
   .regular ⟨.polynomial 24,[115, 111, 17],⟨areaIndex (2,4,8),true,(55629/125000)⟩⟩, .regular ⟨.polynomial 25,[116, 111, 10],⟨areaIndex (2,4,9),true,(28477/62500)⟩⟩,
   .regular ⟨.polynomial 26,[15, 113, 18],⟨areaIndex (2,5,8),true,(106197/250000)⟩⟩, .regular ⟨.polynomial 27,[5],⟨areaIndex (1,2,5),true,(253/625)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(253/625)⟩, ⟨areaIndex (2,5,8),true,(106197/250000)⟩, ⟨areaIndex (2,4,9),true,(28477/62500)⟩,
   ⟨areaIndex (2,4,8),true,(55629/125000)⟩, ⟨areaIndex (3,4,7),false,(39281/62500)⟩, ⟨areaIndex (1,2,8),true,(42209/125000)⟩,
   ⟨areaIndex (1,2,3),true,(253/625)⟩, ⟨areaIndex (0,3,5),true,(426821/1000000)⟩, ⟨areaIndex (0,3,4),true,(54527/125000)⟩,
   ⟨areaIndex (0,2,9),true,(76409/250000)⟩, ⟨areaIndex (0,2,8),true,(182723/500000)⟩, ⟨areaIndex (0,2,3),true,(233651/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[104, 112, 15, 140, 11, 45],⟨areaIndex (2,3,8),true,(13391/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[105, 113, 16, 141, 10, 121, 3],⟨areaIndex (2,8,9),true,(79409/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[106, 114, 17, 142, 16, 51, 15],⟨areaIndex (7,8,9),true,(131891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[105, 117, 126, 36, 154, 14, 33],⟨areaIndex (0,3,7),true,(124383/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[106, 118, 127, 37, 59, 14, 27],⟨areaIndex (0,7,8),true,(200339/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[107, 119, 128, 38, 137, 50, 116],⟨areaIndex (3,4,7),true,(58343/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[108, 120, 129, 39, 98, 5, 114],⟨areaIndex (3,7,8),true,(104307/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[109, 121, 130, 40, 136, 34, 32],⟨areaIndex (4,5,7),true,(10331/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[110, 122, 131, 41, 60, 9, 20],⟨areaIndex (5,7,8),true,(238703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[108, 3, 128, 25, 161, 160, 159],⟨areaIndex (0,1,7),true,(105413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[109, 4, 129, 26, 10, 141, 139],⟨areaIndex (1,5,7),true,(13241/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,4, false⟩,[110, 5, 130, 27, 110],⟨areaIndex (2,4,7),false,(7961/31250)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,7),false,(7961/31250)⟩, ⟨areaIndex (1,5,7),true,(13241/40000)⟩, ⟨areaIndex (0,1,7),true,(105413/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(238703/1000000)⟩, ⟨areaIndex (4,5,7),true,(10331/100000)⟩, ⟨areaIndex (3,7,8),true,(104307/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(58343/125000)⟩, ⟨areaIndex (0,7,8),true,(200339/1000000)⟩, ⟨areaIndex (0,3,7),true,(124383/500000)⟩,
   ⟨areaIndex (7,8,9),true,(131891/1000000)⟩, ⟨areaIndex (2,8,9),true,(79409/500000)⟩, ⟨areaIndex (2,3,8),true,(13391/100000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[111, 6, 131, 28, 56, 39],⟨areaIndex (2,5,7),true,(94933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[112, 7, 132, 29, 80, 126],⟨areaIndex (3,5,7),false,(328431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[113, 126, 17, 13, 166, 165, 164],⟨areaIndex (0,1,8),true,(72259/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,4, true⟩,[114, 127, 18, 14, 160, 23],⟨areaIndex (0,4,8),true,(52687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[115, 128, 19, 15, 40, 23, 155],⟨areaIndex (0,5,8),true,(5627/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[116, 129, 20, 16, 17, 148, 146],⟨areaIndex (1,5,8),true,(214427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[85, 128, 19, 17, 85],⟨areaIndex (2,5,8),false,(68009/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[66, 40, 134, 138, 164, 29],⟨areaIndex (0,2,7),true,(20627/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[67, 41, 135, 139, 140, 131, 128],⟨areaIndex (3,7,9),true,(121009/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[2, 12, 136, 8, 21, 26],⟨areaIndex (1,2,7),true,(10249/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 13, 15, 132, 121, 49, 10],⟨areaIndex (2,4,8),false,(152901/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,7, false⟩,[119, 35, 131, 133, 41, 12, 146],⟨areaIndex (1,7,8),true,(9539/62500)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(9539/62500)⟩, ⟨areaIndex (2,4,8),false,(152901/250000)⟩, ⟨areaIndex (1,2,7),true,(10249/100000)⟩,
   ⟨areaIndex (3,7,9),true,(121009/1000000)⟩, ⟨areaIndex (0,2,7),true,(20627/200000)⟩, ⟨areaIndex (2,5,8),false,(68009/100000)⟩,
   ⟨areaIndex (1,5,8),true,(214427/500000)⟩, ⟨areaIndex (0,5,8),true,(5627/20000)⟩, ⟨areaIndex (0,4,8),true,(52687/200000)⟩,
   ⟨areaIndex (0,1,8),true,(72259/500000)⟩, ⟨areaIndex (3,5,7),false,(328431/500000)⟩, ⟨areaIndex (2,5,7),true,(94933/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 29,[139, 17],⟨areaIndex (2,3,4),true,(704157/1000000)⟩⟩, .regular ⟨.polynomial 30,[140, 18],⟨areaIndex (2,3,5),true,(704157/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[6, 22, 42],⟨areaIndex (0,2,3),true,(480089/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 22, 142],⟨areaIndex (0,2,8),true,(198237/500000)⟩⟩,
   .regular ⟨.polynomial 33,[168, 12, 140],⟨areaIndex (0,3,4),true,(89887/200000)⟩⟩, .regular ⟨.polynomial 34,[169, 12, 139],⟨areaIndex (0,3,5),true,(9347/20000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 48, 46],⟨areaIndex (1,2,3),true,(40701/100000)⟩⟩, .regular ⟨.polynomial 36,[9, 7, 146],⟨areaIndex (1,2,8),true,(174057/500000)⟩⟩,
   .regular ⟨.polynomial 38,[19, 147, 23],⟨areaIndex (2,5,8),true,(106659/250000)⟩⟩, .regular ⟨.polynomial 39,[178, 148, 5, 152, 10],⟨areaIndex (0,2,7),true,(108859/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 61, 34, 9, 101],⟨areaIndex (1,2,4),true,(183871/500000)⟩⟩, .regular ⟨.polynomial 41,[0, 150, 3, 154, 12],⟨areaIndex (1,2,7),true,(27213/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(27213/250000)⟩, ⟨areaIndex (1,2,4),true,(183871/500000)⟩, ⟨areaIndex (0,2,7),true,(108859/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(106659/250000)⟩, ⟨areaIndex (1,2,8),true,(174057/500000)⟩, ⟨areaIndex (1,2,3),true,(40701/100000)⟩,
   ⟨areaIndex (0,3,5),true,(9347/20000)⟩, ⟨areaIndex (0,3,4),true,(89887/200000)⟩, ⟨areaIndex (0,2,8),true,(198237/500000)⟩,
   ⟨areaIndex (0,2,3),true,(480089/1000000)⟩, ⟨areaIndex (2,3,5),true,(704157/1000000)⟩, ⟨areaIndex (2,3,4),true,(704157/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[10, 155, 52, 63, 135],⟨areaIndex (2,5,7),true,(95049/1000000)⟩⟩, .regular ⟨.polynomial 58,[156, 35, 39, 152, 14],⟨areaIndex (2,7,9),true,(11679/125000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 149, 9, 158, 137],⟨areaIndex (0,3,9),true,(12927/62500)⟩⟩, .regular ⟨.polynomial 44,[171, 18, 57, 150, 43],⟨areaIndex (1,3,9),true,(10917/50000)⟩⟩,
   .regular ⟨.polynomial 45,[185, 152, 11, 43, 139],⟨areaIndex (0,4,8),true,(270359/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 154, 170, 16, 142],⟨areaIndex (2,4,5),true,(61321/500000)⟩⟩,
   .regular ⟨.polynomial 47,[7, 154, 174, 45, 141],⟨areaIndex (1,4,8),true,(105317/250000)⟩⟩, .regular ⟨.polynomial 49,[192, 17, 13, 43, 143],⟨areaIndex (0,2,5),true,(10291/40000)⟩⟩,
   .regular ⟨.polynomial 8,[155, 16, 46, 184, 164, 3, 143],⟨areaIndex (0,8,9),true,(104823/500000)⟩⟩, .regular ⟨.polynomial 10,[156, 13, 47, 137, 165, 2, 144],⟨areaIndex (1,8,9),true,(216529/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[165, 0, 161, 172, 49, 169, 148],⟨areaIndex (4,7,8),true,(67369/250000)⟩⟩, .regular ⟨.polynomial 13,[10, 1, 162, 171, 14, 170, 149],⟨areaIndex (5,7,8),true,(123313/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(123313/500000)⟩, ⟨areaIndex (4,7,8),true,(67369/250000)⟩, ⟨areaIndex (1,8,9),true,(216529/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(104823/500000)⟩, ⟨areaIndex (0,2,5),true,(10291/40000)⟩, ⟨areaIndex (1,4,8),true,(105317/250000)⟩,
   ⟨areaIndex (2,4,5),true,(61321/500000)⟩, ⟨areaIndex (0,4,8),true,(270359/1000000)⟩, ⟨areaIndex (1,3,9),true,(10917/50000)⟩,
   ⟨areaIndex (0,3,9),true,(12927/62500)⟩, ⟨areaIndex (2,7,9),true,(11679/125000)⟩, ⟨areaIndex (2,5,7),true,(95049/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 50,[18, 51, 158, 193, 188, 6, 147],⟨areaIndex (0,5,8),true,(58633/200000)⟩⟩, .regular ⟨.polynomial 51,[28, 14, 172, 24, 9, 168, 147],⟨areaIndex (1,3,7),true,(183329/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[47, 15, 4, 169, 173, 53, 148],⟨areaIndex (1,7,8),true,(30963/200000)⟩⟩, .regular ⟨.polynomial 52,[164, 15, 180, 67, 182, 170, 152],⟨areaIndex (2,5,7),true,(95349/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[184, 167, 164, 16, 144, 171, 118],⟨areaIndex (2,3,7),true,(129367/1000000)⟩⟩, .regular ⟨.polynomial 60,[22, 45, 184, 172, 53, 47, 120],⟨areaIndex (1,4,7),true,(322271/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 161, 24, 57, 10, 166, 121],⟨areaIndex (0,4,8),true,(304917/1000000)⟩⟩, .regular ⟨.polynomial 17,[207, 34, 28, 178, 206, 17, 158],⟨areaIndex (0,7,9),true,(7123/62500)⟩⟩,
   .regular ⟨.polynomial 18,[31, 179, 188, 18, 21, 35, 159],⟨areaIndex (4,7,9),true,(138177/500000)⟩⟩, .regular ⟨.polynomial 62,[189, 54, 3, 165, 7, 163, 61],⟨areaIndex (1,8,9),true,(113737/500000)⟩⟩,
   .regular ⟨.polynomial 54,[171, 56, 16, 166, 32, 164, 157],⟨areaIndex (5,8,9),true,(53939/500000)⟩⟩, .regular ⟨.polynomial 55,[25, 55, 6],⟨areaIndex (0,2,3),true,(30437/62500)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(30437/62500)⟩, ⟨areaIndex (5,8,9),true,(53939/500000)⟩, ⟨areaIndex (1,8,9),true,(113737/500000)⟩,
   ⟨areaIndex (4,7,9),true,(138177/500000)⟩, ⟨areaIndex (0,7,9),true,(7123/62500)⟩, ⟨areaIndex (0,4,8),true,(304917/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(322271/1000000)⟩, ⟨areaIndex (2,3,7),true,(129367/1000000)⟩, ⟨areaIndex (2,5,7),true,(95349/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(30963/200000)⟩, ⟨areaIndex (1,3,7),true,(183329/1000000)⟩, ⟨areaIndex (0,5,8),true,(58633/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 19,[26, 55, 175],⟨areaIndex (0,2,8),true,(201099/500000)⟩⟩, .regular ⟨.polynomial 20,[27, 5, 23],⟨areaIndex (0,2,9),true,(316259/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[202, 7, 174],⟨areaIndex (0,3,4),true,(490917/1000000)⟩⟩, .regular ⟨.polynomial 21,[203, 14, 173],⟨areaIndex (0,3,5),true,(95833/200000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 14, 11],⟨areaIndex (1,2,3),true,(105387/250000)⟩⟩, .regular ⟨.polynomial 57,[29, 14, 180],⟨areaIndex (1,2,8),true,(356667/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[165, 13, 185],⟨areaIndex (3,4,7),false,(627317/1000000)⟩⟩, .regular ⟨.polynomial 24,[44, 182, 20],⟨areaIndex (2,4,7),false,(31141/125000)⟩⟩,
   .regular ⟨.polynomial 24,[187, 183, 21],⟨areaIndex (2,4,8),true,(113869/250000)⟩⟩, .regular ⟨.polynomial 25,[188, 31, 12],⟨areaIndex (2,4,9),true,(231393/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 185, 22],⟨areaIndex (2,5,8),true,(17399/40000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(105387/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(105387/250000)⟩, ⟨areaIndex (2,5,8),true,(17399/40000)⟩, ⟨areaIndex (2,4,9),true,(231393/500000)⟩,
   ⟨areaIndex (2,4,8),true,(113869/250000)⟩, ⟨areaIndex (2,4,7),false,(31141/125000)⟩, ⟨areaIndex (3,4,7),false,(627317/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(356667/1000000)⟩, ⟨areaIndex (1,2,3),true,(105387/250000)⟩, ⟨areaIndex (0,3,5),true,(95833/200000)⟩,
   ⟨areaIndex (0,3,4),true,(490917/1000000)⟩, ⟨areaIndex (0,2,9),true,(316259/1000000)⟩, ⟨areaIndex (0,2,8),true,(201099/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[176, 184, 17, 212, 62, 22, 18],⟨areaIndex (1,7,8),true,(39863/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[177, 185, 18, 213, 13, 48],⟨areaIndex (2,3,8),true,(136283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[178, 186, 19, 214, 12, 194, 4],⟨areaIndex (2,8,9),true,(40213/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[179, 187, 20, 215, 19, 54, 18],⟨areaIndex (7,8,9),true,(33797/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[179, 23, 26, 40, 205, 34, 189],⟨areaIndex (4,5,7),true,(20849/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[179, 39, 200, 41, 228, 17, 38],⟨areaIndex (0,3,7),true,(128313/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[180, 40, 201, 42, 63, 17, 33],⟨areaIndex (0,7,8),true,(108181/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[181, 41, 202, 43, 211, 54, 190],⟨areaIndex (3,4,7),true,(467419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[182, 42, 203, 44, 172, 6, 188],⟨areaIndex (3,7,8),true,(10483/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[183, 43, 204, 45, 63, 10, 22],⟨areaIndex (5,7,8),true,(6191/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[181, 2, 201, 29, 234, 233, 232],⟨areaIndex (0,1,7),true,(13179/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[182, 3, 202, 30, 57, 41],⟨areaIndex (2,5,7),true,(1496/15625)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1496/15625)⟩, ⟨areaIndex (0,1,7),true,(13179/125000)⟩, ⟨areaIndex (5,7,8),true,(6191/25000)⟩,
   ⟨areaIndex (3,7,8),true,(10483/100000)⟩, ⟨areaIndex (3,4,7),true,(467419/1000000)⟩, ⟨areaIndex (0,7,8),true,(108181/500000)⟩,
   ⟨areaIndex (0,3,7),true,(128313/500000)⟩, ⟨areaIndex (4,5,7),true,(20849/200000)⟩, ⟨areaIndex (7,8,9),true,(33797/250000)⟩,
   ⟨areaIndex (2,8,9),true,(40213/250000)⟩, ⟨areaIndex (2,3,8),true,(136283/1000000)⟩, ⟨areaIndex (1,7,8),true,(39863/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[183, 4, 203, 31, 151, 197],⟨areaIndex (3,5,7),false,(327737/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[184, 197, 16, 11, 237, 236, 235],⟨areaIndex (0,1,8),true,(72857/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[185, 198, 17, 12, 42, 22, 225],⟨areaIndex (0,5,8),true,(63597/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[186, 199, 18, 13, 15, 218, 216],⟨areaIndex (1,5,8),true,(109369/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[65, 41, 203, 207, 233, 27],⟨areaIndex (0,2,7),true,(109729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[66, 42, 204, 208, 54, 23],⟨areaIndex (1,2,7),true,(110153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[67, 43, 205, 209, 20, 15],⟨areaIndex (2,7,9),true,(94829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[68, 44, 206, 210, 211, 202, 199],⟨areaIndex (3,7,9),true,(121283/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[25, 45, 11, 204, 205, 7],⟨areaIndex (3,5,8),false,(248827/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[8, 11, 12, 203, 192, 51, 25],⟨areaIndex (2,4,8),false,(152243/250000)⟩⟩,
   .regular ⟨.polynomial 29,[209, 13],⟨areaIndex (2,3,4),true,(17617/25000)⟩⟩, .regular ⟨.polynomial 30,[210, 14],⟨areaIndex (2,3,5),true,(17617/25000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(17617/25000)⟩, ⟨areaIndex (2,3,4),true,(17617/25000)⟩, ⟨areaIndex (2,4,8),false,(152243/250000)⟩,
   ⟨areaIndex (3,5,8),false,(248827/1000000)⟩, ⟨areaIndex (3,7,9),true,(121283/1000000)⟩, ⟨areaIndex (2,7,9),true,(94829/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(110153/1000000)⟩, ⟨areaIndex (0,2,7),true,(109729/1000000)⟩, ⟨areaIndex (1,5,8),true,(109369/250000)⟩,
   ⟨areaIndex (0,5,8),true,(63597/200000)⟩, ⟨areaIndex (0,1,8),true,(72857/500000)⟩, ⟨areaIndex (3,5,7),false,(327737/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[7, 18, 43],⟨areaIndex (0,2,3),true,(247861/500000)⟩⟩, .regular ⟨.polynomial 32,[8, 18, 212],⟨areaIndex (0,2,8),true,(419091/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[238, 11, 208],⟨areaIndex (0,3,5),true,(100797/200000)⟩⟩, .regular ⟨.polynomial 35,[9, 49, 46],⟨areaIndex (1,2,3),true,(422849/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 27, 215],⟨areaIndex (1,2,8),true,(72521/200000)⟩⟩, .regular ⟨.polynomial 63,[220, 10, 44],⟨areaIndex (2,4,9),true,(464183/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 217, 20],⟨areaIndex (2,5,8),true,(13637/31250)⟩⟩, .regular ⟨.polynomial 39,[248, 218, 5, 222, 9],⟨areaIndex (0,2,7),true,(112783/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4, 62, 32, 9, 171],⟨areaIndex (1,2,4),true,(384691/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 220, 4, 224, 11],⟨areaIndex (1,2,7),true,(28531/250000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 225, 53, 64, 205],⟨areaIndex (2,5,7),true,(95801/1000000)⟩⟩, .regular ⟨.polynomial 58,[226, 32, 5, 222, 13],⟨areaIndex (2,7,9),true,(95453/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(95453/1000000)⟩, ⟨areaIndex (2,5,7),true,(95801/1000000)⟩, ⟨areaIndex (1,2,7),true,(28531/250000)⟩,
   ⟨areaIndex (1,2,4),true,(384691/1000000)⟩, ⟨areaIndex (0,2,7),true,(112783/1000000)⟩, ⟨areaIndex (2,5,8),true,(13637/31250)⟩,
   ⟨areaIndex (2,4,9),true,(464183/1000000)⟩, ⟨areaIndex (1,2,8),true,(72521/200000)⟩, ⟨areaIndex (1,2,3),true,(422849/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(100797/200000)⟩, ⟨areaIndex (0,2,8),true,(419091/1000000)⟩, ⟨areaIndex (0,2,3),true,(247861/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 5,[11, 219, 45, 228, 207],⟨areaIndex (0,3,9),true,(108253/500000)⟩⟩, .regular ⟨.polynomial 44,[241, 17, 59, 220, 42],⟨areaIndex (1,3,9),true,(11109/50000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 217, 239, 41, 176],⟨areaIndex (2,4,5),true,(31229/250000)⟩⟩, .regular ⟨.polynomial 49,[260, 15, 12, 39, 211],⟨areaIndex (0,2,5),true,(4388/15625)⟩⟩,
   .regular ⟨.polynomial 8,[223, 14, 10, 252, 232, 57, 211],⟨areaIndex (0,8,9),true,(221791/1000000)⟩⟩, .regular ⟨.polynomial 65,[16, 242, 18, 262, 50, 41, 213],⟨areaIndex (0,2,4),true,(328837/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[233, 56, 229, 240, 45, 237, 216],⟨areaIndex (4,7,8),true,(137039/500000)⟩⟩, .regular ⟨.polynomial 13,[8, 57, 230, 239, 12, 238, 217],⟨areaIndex (5,7,8),true,(125763/500000)⟩⟩,
   .regular ⟨.polynomial 50,[17, 47, 226, 2, 256, 5, 215],⟨areaIndex (0,5,8),true,(319827/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 12, 240, 22, 7, 236, 215],⟨areaIndex (1,3,7),true,(93467/500000)⟩⟩,
   .regular ⟨.polynomial 59,[42, 13, 60, 237, 241, 49, 216],⟨areaIndex (1,7,8),true,(10159/62500)⟩⟩, .regular ⟨.polynomial 52,[232, 13, 248, 66, 250, 238, 220],⟨areaIndex (2,5,7),true,(96039/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(96039/1000000)⟩, ⟨areaIndex (1,7,8),true,(10159/62500)⟩, ⟨areaIndex (1,3,7),true,(93467/500000)⟩,
   ⟨areaIndex (0,5,8),true,(319827/1000000)⟩, ⟨areaIndex (5,7,8),true,(125763/500000)⟩, ⟨areaIndex (4,7,8),true,(137039/500000)⟩,
   ⟨areaIndex (0,2,4),true,(328837/1000000)⟩, ⟨areaIndex (0,8,9),true,(221791/1000000)⟩, ⟨areaIndex (0,2,5),true,(4388/15625)⟩,
   ⟨areaIndex (2,4,5),true,(31229/250000)⟩, ⟨areaIndex (1,3,9),true,(11109/50000)⟩, ⟨areaIndex (0,3,9),true,(108253/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 15,[252, 235, 232, 14, 212, 239, 186],⟨areaIndex (2,3,7),true,(130091/1000000)⟩⟩, .regular ⟨.polynomial 60,[21, 44, 252, 240, 49, 41, 188],⟨areaIndex (1,4,7),true,(83361/250000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 229, 23, 53, 10, 234, 189],⟨areaIndex (0,4,8),true,(66543/200000)⟩⟩, .regular ⟨.polynomial 17,[275, 31, 26, 246, 274, 15, 226],⟨areaIndex (0,7,9),true,(116853/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[29, 247, 256, 16, 19, 32, 227],⟨areaIndex (4,7,9),true,(141031/500000)⟩⟩, .regular ⟨.polynomial 62,[257, 49, 3, 233, 7, 231, 58],⟨areaIndex (1,8,9),true,(58479/250000)⟩⟩,
   .regular ⟨.polynomial 54,[239, 51, 15, 234, 30, 232, 225],⟨areaIndex (5,8,9),true,(54203/500000)⟩⟩, .regular ⟨.polynomial 55,[23, 49, 6],⟨areaIndex (0,2,3),true,(999/2000)⟩⟩,
   .regular ⟨.polynomial 19,[24, 49, 243],⟨areaIndex (0,2,8),true,(84429/200000)⟩⟩, .regular ⟨.polynomial 20,[25, 5, 21],⟨areaIndex (0,2,9),true,(325089/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[270, 7, 242],⟨areaIndex (0,3,4),true,(103743/200000)⟩⟩, .regular ⟨.polynomial 21,[271, 14, 241],⟨areaIndex (0,3,5),true,(505827/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(505827/1000000)⟩, ⟨areaIndex (0,3,4),true,(103743/200000)⟩, ⟨areaIndex (0,2,9),true,(325089/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(84429/200000)⟩, ⟨areaIndex (0,2,3),true,(999/2000)⟩, ⟨areaIndex (5,8,9),true,(54203/500000)⟩,
   ⟨areaIndex (1,8,9),true,(58479/250000)⟩, ⟨areaIndex (4,7,9),true,(141031/500000)⟩, ⟨areaIndex (0,7,9),true,(116853/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(66543/200000)⟩, ⟨areaIndex (1,4,7),true,(83361/250000)⟩, ⟨areaIndex (2,3,7),true,(130091/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 22,[26, 14, 11],⟨areaIndex (1,2,3),true,(431149/1000000)⟩⟩, .regular ⟨.polynomial 57,[27, 14, 248],⟨areaIndex (1,2,8),true,(92417/250000)⟩⟩,
   .regular ⟨.polynomial 23,[233, 13, 253],⟨areaIndex (3,4,7),false,(626593/1000000)⟩⟩, .regular ⟨.polynomial 24,[41, 250, 20],⟨areaIndex (2,4,7),false,(120947/500000)⟩⟩,
   .regular ⟨.polynomial 24,[255, 251, 21],⟨areaIndex (2,4,8),true,(230039/500000)⟩⟩, .regular ⟨.polynomial 25,[256, 29, 12],⟨areaIndex (2,4,9),true,(94103/200000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 253, 22],⟨areaIndex (2,5,8),true,(88113/200000)⟩⟩, .regular ⟨.polynomial 66,[251, 58, 24],⟨areaIndex (3,4,7),true,(117977/250000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(431149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[245, 253, 18, 281, 58, 23, 19],⟨areaIndex (1,7,8),true,(2061/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[246, 254, 19, 282, 14, 47],⟨areaIndex (2,3,8),true,(68887/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[247, 255, 20, 283, 13, 263, 5],⟨areaIndex (2,8,9),true,(81373/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(81373/500000)⟩, ⟨areaIndex (2,3,8),true,(68887/500000)⟩, ⟨areaIndex (1,7,8),true,(2061/12500)⟩,
   ⟨areaIndex (1,2,5),true,(431149/1000000)⟩, ⟨areaIndex (3,4,7),true,(117977/250000)⟩, ⟨areaIndex (2,5,8),true,(88113/200000)⟩,
   ⟨areaIndex (2,4,9),true,(94103/200000)⟩, ⟨areaIndex (2,4,8),true,(230039/500000)⟩, ⟨areaIndex (2,4,7),false,(120947/500000)⟩,
   ⟨areaIndex (3,4,7),false,(626593/1000000)⟩, ⟨areaIndex (1,2,8),true,(92417/250000)⟩, ⟨areaIndex (1,2,3),true,(431149/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[248, 256, 21, 284, 20, 52, 19],⟨areaIndex (7,8,9),true,(4299/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[248, 24, 27, 39, 274, 34, 258],⟨areaIndex (4,5,7),true,(105087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[248, 38, 269, 40, 297, 18, 37],⟨areaIndex (0,3,7),true,(262111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[249, 39, 270, 41, 61, 18, 34],⟨areaIndex (0,7,8),true,(112639/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[250, 40, 271, 42, 240, 5, 256],⟨areaIndex (3,7,8),true,(21041/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[251, 41, 272, 43, 61, 10, 22],⟨areaIndex (5,7,8),true,(50509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[249, 10, 269, 29, 302, 301, 300],⟨areaIndex (0,1,7),true,(26361/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[250, 11, 270, 30, 55, 40],⟨areaIndex (2,5,7),true,(48127/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[251, 264, 15, 9, 304, 303, 302],⟨areaIndex (0,1,8),true,(146249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[252, 265, 16, 10, 41, 21, 292],⟨areaIndex (0,5,8),true,(337091/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[253, 266, 17, 11, 13, 285, 283],⟨areaIndex (1,5,8),true,(220759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[61, 40, 270, 274, 41, 26],⟨areaIndex (0,2,7),true,(114687/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(114687/1000000)⟩, ⟨areaIndex (1,5,8),true,(220759/500000)⟩, ⟨areaIndex (0,5,8),true,(337091/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(146249/1000000)⟩, ⟨areaIndex (2,5,7),true,(48127/500000)⟩, ⟨areaIndex (0,1,7),true,(26361/250000)⟩,
   ⟨areaIndex (5,7,8),true,(50509/200000)⟩, ⟨areaIndex (3,7,8),true,(21041/200000)⟩, ⟨areaIndex (0,7,8),true,(112639/500000)⟩,
   ⟨areaIndex (0,3,7),true,(262111/1000000)⟩, ⟨areaIndex (4,5,7),true,(105087/1000000)⟩, ⟨areaIndex (7,8,9),true,(4299/31250)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[62, 41, 271, 275, 51, 22],⟨areaIndex (1,2,7),true,(57601/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[63, 42, 272, 276, 19, 13],⟨areaIndex (2,7,9),true,(96709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[64, 43, 273, 277, 225, 271, 65],⟨areaIndex (3,5,7),false,(65377/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[65, 44, 274, 278, 279, 270, 267],⟨areaIndex (3,7,9),true,(24281/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[25, 45, 11, 272, 273, 1],⟨areaIndex (3,5,8),false,(121211/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 11, 12, 271, 260, 50, 25],⟨areaIndex (2,4,8),false,(75799/125000)⟩⟩,
   .regular ⟨.polynomial 29,[277, 13],⟨areaIndex (2,3,4),true,(141011/200000)⟩⟩, .regular ⟨.polynomial 30,[278, 14],⟨areaIndex (2,3,5),true,(141011/200000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 17, 43],⟨areaIndex (0,2,3),true,(506889/1000000)⟩⟩, .regular ⟨.polynomial 32,[9, 17, 280],⟨areaIndex (0,2,8),true,(86593/200000)⟩⟩,
   .regular ⟨.polynomial 34,[306, 12, 276],⟨areaIndex (0,3,5),true,(523091/1000000)⟩⟩, .regular ⟨.polynomial 35,[10, 49, 46],⟨areaIndex (1,2,3),true,(432227/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(432227/1000000)⟩, ⟨areaIndex (0,3,5),true,(523091/1000000)⟩, ⟨areaIndex (0,2,8),true,(86593/200000)⟩,
   ⟨areaIndex (0,2,3),true,(506889/1000000)⟩, ⟨areaIndex (2,3,5),true,(141011/200000)⟩, ⟨areaIndex (2,3,4),true,(141011/200000)⟩,
   ⟨areaIndex (2,4,8),false,(75799/125000)⟩, ⟨areaIndex (3,5,8),false,(121211/500000)⟩, ⟨areaIndex (3,7,9),true,(24281/200000)⟩,
   ⟨areaIndex (3,5,7),false,(65377/100000)⟩, ⟨areaIndex (2,7,9),true,(96709/1000000)⟩, ⟨areaIndex (1,2,7),true,(57601/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[11, 26, 283],⟨areaIndex (1,2,8),true,(186541/500000)⟩⟩, .regular ⟨.polynomial 63,[288, 11, 44],⟨areaIndex (2,4,9),true,(471771/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[18, 285, 20],⟨areaIndex (2,5,8),true,(441799/1000000)⟩⟩, .regular ⟨.polynomial 67,[283, 22, 56],⟨areaIndex (3,4,7),true,(472283/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[58, 287, 6, 291, 10],⟨areaIndex (0,2,7),true,(58417/500000)⟩⟩, .regular ⟨.polynomial 40,[5, 62, 32, 10, 240],⟨areaIndex (1,2,4),true,(394681/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 289, 5, 293, 12],⟨areaIndex (1,2,7),true,(29437/250000)⟩⟩, .regular ⟨.polynomial 42,[11, 294, 54, 64, 274],⟨areaIndex (2,5,7),true,(19259/200000)⟩⟩,
   .regular ⟨.polynomial 58,[295, 32, 6, 291, 14],⟨areaIndex (2,7,9),true,(97313/1000000)⟩⟩, .regular ⟨.polynomial 5,[12, 288, 46, 297, 276],⟨areaIndex (0,3,9),true,(44643/200000)⟩⟩,
   .regular ⟨.polynomial 44,[310, 18, 60, 289, 43],⟨areaIndex (1,3,9),true,(28023/125000)⟩⟩, .regular ⟨.polynomial 64,[5, 286, 308, 42, 245],⟨areaIndex (2,4,5),true,(127017/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(127017/1000000)⟩, ⟨areaIndex (1,3,9),true,(28023/125000)⟩, ⟨areaIndex (0,3,9),true,(44643/200000)⟩,
   ⟨areaIndex (2,7,9),true,(97313/1000000)⟩, ⟨areaIndex (2,5,7),true,(19259/200000)⟩, ⟨areaIndex (1,2,7),true,(29437/250000)⟩,
   ⟨areaIndex (1,2,4),true,(394681/1000000)⟩, ⟨areaIndex (0,2,7),true,(58417/500000)⟩, ⟨areaIndex (3,4,7),true,(472283/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(441799/1000000)⟩, ⟨areaIndex (2,4,9),true,(471771/1000000)⟩, ⟨areaIndex (1,2,8),true,(186541/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 49,[329, 16, 13, 39, 280],⟨areaIndex (0,2,5),true,(147039/500000)⟩⟩, .regular ⟨.polynomial 8,[292, 15, 11, 321, 301, 58, 280],⟨areaIndex (0,8,9),true,(11511/50000)⟩⟩,
   .regular ⟨.polynomial 65,[17, 311, 19, 331, 51, 41, 282],⟨areaIndex (0,2,4),true,(86737/250000)⟩⟩, .regular ⟨.polynomial 12,[302, 57, 298, 309, 46, 306, 285],⟨areaIndex (4,7,8),true,(138227/500000)⟩⟩,
   .regular ⟨.polynomial 13,[8, 58, 299, 308, 13, 307, 286],⟨areaIndex (5,7,8),true,(127193/500000)⟩⟩, .regular ⟨.polynomial 51,[25, 11, 308, 22, 6, 304, 283],⟨areaIndex (1,3,7),true,(94509/500000)⟩⟩,
   .regular ⟨.polynomial 59,[41, 12, 60, 305, 309, 49, 284],⟨areaIndex (1,7,8),true,(167211/1000000)⟩⟩, .regular ⟨.polynomial 52,[300, 12, 316, 66, 318, 306, 288],⟨areaIndex (2,5,7),true,(96503/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[320, 303, 300, 13, 280, 307, 254],⟨areaIndex (2,3,7),true,(13059/100000)⟩⟩, .regular ⟨.polynomial 60,[21, 43, 320, 308, 48, 17, 256],⟨areaIndex (1,4,7),true,(342183/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[25, 297, 23, 53, 9, 302, 257],⟨areaIndex (0,4,8),true,(347467/1000000)⟩⟩, .regular ⟨.polynomial 17,[343, 31, 26, 314, 342, 14, 294],⟨areaIndex (0,7,9),true,(7439/62500)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(7439/62500)⟩, ⟨areaIndex (0,4,8),true,(347467/1000000)⟩, ⟨areaIndex (1,4,7),true,(342183/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(13059/100000)⟩, ⟨areaIndex (2,5,7),true,(96503/1000000)⟩, ⟨areaIndex (1,7,8),true,(167211/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(94509/500000)⟩, ⟨areaIndex (5,7,8),true,(127193/500000)⟩, ⟨areaIndex (4,7,8),true,(138227/500000)⟩,
   ⟨areaIndex (0,2,4),true,(86737/250000)⟩, ⟨areaIndex (0,8,9),true,(11511/50000)⟩, ⟨areaIndex (0,2,5),true,(147039/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 18,[29, 315, 324, 15, 18, 32, 295],⟨areaIndex (4,7,9),true,(286173/1000000)⟩⟩, .regular ⟨.polynomial 62,[325, 48, 3, 301, 7, 299, 58],⟨areaIndex (1,8,9),true,(47711/200000)⟩⟩,
   .regular ⟨.polynomial 54,[307, 50, 14, 302, 30, 300, 293],⟨areaIndex (5,8,9),true,(21777/200000)⟩⟩, .regular ⟨.polynomial 55,[22, 48, 6],⟨areaIndex (0,2,3),true,(101907/200000)⟩⟩,
   .regular ⟨.polynomial 19,[23, 48, 311],⟨areaIndex (0,2,8),true,(54389/125000)⟩⟩, .regular ⟨.polynomial 20,[24, 5, 20],⟨areaIndex (0,2,9),true,(333171/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[338, 7, 310],⟨areaIndex (0,3,4),true,(533467/1000000)⟩⟩, .regular ⟨.polynomial 22,[24, 13, 10],⟨areaIndex (1,2,3),true,(109339/250000)⟩⟩,
   .regular ⟨.polynomial 57,[25, 13, 315],⟨areaIndex (1,2,8),true,(377959/1000000)⟩⟩, .regular ⟨.polynomial 23,[300, 12, 320],⟨areaIndex (3,4,7),false,(313047/500000)⟩⟩,
   .regular ⟨.polynomial 24,[40, 317, 18],⟨areaIndex (2,4,7),false,(118469/500000)⟩⟩, .regular ⟨.polynomial 24,[322, 318, 19],⟨areaIndex (2,4,8),true,(231227/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(231227/500000)⟩, ⟨areaIndex (2,4,7),false,(118469/500000)⟩, ⟨areaIndex (3,4,7),false,(313047/500000)⟩,
   ⟨areaIndex (1,2,8),true,(377959/1000000)⟩, ⟨areaIndex (1,2,3),true,(109339/250000)⟩, ⟨areaIndex (0,3,4),true,(533467/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(333171/1000000)⟩, ⟨areaIndex (0,2,8),true,(54389/125000)⟩, ⟨areaIndex (0,2,3),true,(101907/200000)⟩,
   ⟨areaIndex (5,8,9),true,(21777/200000)⟩, ⟨areaIndex (1,8,9),true,(47711/200000)⟩, ⟨areaIndex (4,7,9),true,(286173/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 25,[323, 27, 11],⟨areaIndex (2,4,9),true,(238243/500000)⟩⟩, .regular ⟨.polynomial 26,[17, 320, 20],⟨areaIndex (2,5,8),true,(443889/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[318, 57, 22],⟨areaIndex (3,4,7),true,(474659/1000000)⟩⟩, .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(109339/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[312, 320, 17, 348, 57, 22, 18],⟨areaIndex (1,7,8),true,(33651/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[313, 321, 18, 349, 13, 46],⟨areaIndex (2,3,8),true,(27793/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[314, 322, 19, 350, 12, 330, 5],⟨areaIndex (2,8,9),true,(82177/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[315, 323, 20, 351, 19, 51, 18],⟨areaIndex (7,8,9),true,(27833/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[315, 23, 26, 37, 341, 32, 325],⟨areaIndex (4,5,7),true,(52909/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[315, 36, 336, 38, 364, 17, 35],⟨areaIndex (0,3,7),true,(33293/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[316, 37, 337, 39, 61, 17, 32],⟨areaIndex (0,7,8),true,(57819/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[317, 38, 338, 40, 307, 5, 323],⟨areaIndex (3,7,8),true,(105511/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(105511/1000000)⟩, ⟨areaIndex (0,7,8),true,(57819/250000)⟩, ⟨areaIndex (0,3,7),true,(33293/125000)⟩,
   ⟨areaIndex (4,5,7),true,(52909/500000)⟩, ⟨areaIndex (7,8,9),true,(27833/200000)⟩, ⟨areaIndex (2,8,9),true,(82177/500000)⟩,
   ⟨areaIndex (2,3,8),true,(27793/200000)⟩, ⟨areaIndex (1,7,8),true,(33651/200000)⟩, ⟨areaIndex (1,2,5),true,(109339/250000)⟩,
   ⟨areaIndex (3,4,7),true,(474659/1000000)⟩, ⟨areaIndex (2,5,8),true,(443889/1000000)⟩, ⟨areaIndex (2,4,9),true,(238243/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[318, 39, 339, 41, 61, 10, 21],⟨areaIndex (5,7,8),true,(127927/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[316, 10, 336, 28, 369, 368, 367],⟨areaIndex (0,1,7),true,(105453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[317, 11, 337, 29, 54, 38],⟨areaIndex (2,5,7),true,(96691/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[318, 331, 15, 9, 371, 370, 369],⟨areaIndex (0,1,8),true,(36633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[319, 332, 16, 10, 39, 53, 359],⟨areaIndex (0,5,8),true,(87273/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[320, 333, 17, 11, 13, 352, 350],⟨areaIndex (1,5,8),true,(221871/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[60, 38, 337, 341, 39, 25],⟨areaIndex (0,2,7),true,(119941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[61, 39, 338, 342, 49, 22],⟨areaIndex (1,2,7),true,(3703/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[62, 40, 339, 343, 19, 13],⟨areaIndex (2,7,9),true,(98283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[63, 41, 340, 344, 292, 338, 64],⟨areaIndex (3,5,7),false,(651711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[64, 42, 341, 345, 346, 337, 334],⟨areaIndex (3,7,9),true,(60763/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[25, 43, 11, 339, 340, 1],⟨areaIndex (3,5,8),false,(119223/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),false,(119223/500000)⟩, ⟨areaIndex (3,7,9),true,(60763/500000)⟩, ⟨areaIndex (3,5,7),false,(651711/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(98283/1000000)⟩, ⟨areaIndex (1,2,7),true,(3703/31250)⟩, ⟨areaIndex (0,2,7),true,(119941/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(221871/500000)⟩, ⟨areaIndex (0,5,8),true,(87273/250000)⟩, ⟨areaIndex (0,1,8),true,(36633/250000)⟩,
   ⟨areaIndex (2,5,7),true,(96691/1000000)⟩, ⟨areaIndex (0,1,7),true,(105453/1000000)⟩, ⟨areaIndex (5,7,8),true,(127927/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 11, 12, 338, 327, 48, 25],⟨areaIndex (2,4,8),false,(302059/500000)⟩⟩, .regular ⟨.polynomial 29,[344, 13],⟨areaIndex (2,3,4),true,(705361/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[345, 14],⟨areaIndex (2,3,5),true,(705361/1000000)⟩⟩, .regular ⟨.polynomial 31,[8, 17, 42],⟨areaIndex (0,2,3),true,(827/1600)⟩⟩,
   .regular ⟨.polynomial 32,[9, 17, 347],⟨areaIndex (0,2,8),true,(444217/1000000)⟩⟩, .regular ⟨.polynomial 34,[373, 12, 343],⟨areaIndex (0,3,5),true,(133773/250000)⟩⟩,
   .regular ⟨.polynomial 35,[10, 48, 45],⟨areaIndex (1,2,3),true,(54763/125000)⟩⟩, .regular ⟨.polynomial 36,[11, 26, 350],⟨areaIndex (1,2,8),true,(379751/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[355, 11, 43],⟨areaIndex (2,4,9),true,(29841/62500)⟩⟩, .regular ⟨.polynomial 38,[18, 352, 20],⟨areaIndex (2,5,8),true,(89109/200000)⟩⟩,
   .regular ⟨.polynomial 67,[350, 22, 54],⟨areaIndex (3,4,7),true,(94993/200000)⟩⟩, .regular ⟨.polynomial 39,[56, 354, 6, 358, 10],⟨areaIndex (0,2,7),true,(60897/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(60897/500000)⟩, ⟨areaIndex (3,4,7),true,(94993/200000)⟩, ⟨areaIndex (2,5,8),true,(89109/200000)⟩,
   ⟨areaIndex (2,4,9),true,(29841/62500)⟩, ⟨areaIndex (1,2,8),true,(379751/1000000)⟩, ⟨areaIndex (1,2,3),true,(54763/125000)⟩,
   ⟨areaIndex (0,3,5),true,(133773/250000)⟩, ⟨areaIndex (0,2,8),true,(444217/1000000)⟩, ⟨areaIndex (0,2,3),true,(827/1600)⟩,
   ⟨areaIndex (2,3,5),true,(705361/1000000)⟩, ⟨areaIndex (2,3,4),true,(705361/1000000)⟩, ⟨areaIndex (2,4,8),false,(302059/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 40,[5, 60, 32, 10, 307],⟨areaIndex (1,2,4),true,(401477/1000000)⟩⟩, .regular ⟨.polynomial 41,[0, 356, 5, 360, 12],⟨areaIndex (1,2,7),true,(15033/125000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 361, 53, 62, 341],⟨areaIndex (2,5,7),true,(3869/40000)⟩⟩, .regular ⟨.polynomial 58,[362, 32, 6, 358, 14],⟨areaIndex (2,7,9),true,(49401/500000)⟩⟩,
   .regular ⟨.polynomial 5,[12, 355, 45, 364, 343],⟨areaIndex (0,3,9),true,(228109/1000000)⟩⟩, .regular ⟨.polynomial 44,[377, 18, 59, 356, 43],⟨areaIndex (1,3,9),true,(28179/125000)⟩⟩,
   .regular ⟨.polynomial 64,[5, 353, 375, 42, 312],⟨areaIndex (2,4,5),true,(128327/1000000)⟩⟩, .regular ⟨.polynomial 49,[396, 16, 13, 39, 347],⟨areaIndex (0,2,5),true,(302689/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[359, 15, 11, 388, 368, 57, 347],⟨areaIndex (0,8,9),true,(236151/1000000)⟩⟩, .regular ⟨.polynomial 65,[17, 378, 19, 398, 50, 41, 349],⟨areaIndex (0,2,4),true,(357827/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[369, 56, 365, 376, 46, 373, 352],⟨areaIndex (4,7,8),true,(69491/250000)⟩⟩, .regular ⟨.polynomial 13,[8, 57, 366, 375, 13, 374, 353],⟨areaIndex (5,7,8),true,(256463/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(256463/1000000)⟩, ⟨areaIndex (4,7,8),true,(69491/250000)⟩, ⟨areaIndex (0,2,4),true,(357827/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(236151/1000000)⟩, ⟨areaIndex (0,2,5),true,(302689/1000000)⟩, ⟨areaIndex (2,4,5),true,(128327/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(28179/125000)⟩, ⟨areaIndex (0,3,9),true,(228109/1000000)⟩, ⟨areaIndex (2,7,9),true,(49401/500000)⟩,
   ⟨areaIndex (2,5,7),true,(3869/40000)⟩, ⟨areaIndex (1,2,7),true,(15033/125000)⟩, ⟨areaIndex (1,2,4),true,(401477/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 51,[25, 11, 375, 22, 6, 371, 350],⟨areaIndex (1,3,7),true,(190451/1000000)⟩⟩, .regular ⟨.polynomial 59,[41, 12, 59, 372, 376, 49, 351],⟨areaIndex (1,7,8),true,(85173/500000)⟩⟩,
   .regular ⟨.polynomial 52,[367, 12, 383, 65, 385, 373, 355],⟨areaIndex (2,5,7),true,(3873/40000)⟩⟩, .regular ⟨.polynomial 15,[387, 370, 367, 13, 347, 374, 321],⟨areaIndex (2,3,7),true,(16367/125000)⟩⟩,
   .regular ⟨.polynomial 60,[21, 43, 387, 375, 48, 17, 323],⟨areaIndex (1,4,7),true,(173871/500000)⟩⟩, .regular ⟨.polynomial 61,[25, 364, 23, 53, 9, 369, 324],⟨areaIndex (0,4,8),true,(356863/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[410, 31, 26, 381, 409, 14, 361],⟨areaIndex (0,7,9),true,(30229/250000)⟩⟩, .regular ⟨.polynomial 18,[29, 382, 391, 15, 18, 32, 362],⟨areaIndex (4,7,9),true,(36157/125000)⟩⟩,
   .regular ⟨.polynomial 62,[392, 48, 3, 368, 7, 366, 58],⟨areaIndex (1,8,9),true,(6041/25000)⟩⟩, .regular ⟨.polynomial 54,[374, 50, 14, 369, 30, 367, 360],⟨areaIndex (5,8,9),true,(54619/500000)⟩⟩,
   .regular ⟨.polynomial 55,[22, 48, 6],⟨areaIndex (0,2,3),true,(259537/500000)⟩⟩, .regular ⟨.polynomial 19,[23, 48, 378],⟨areaIndex (0,2,8),true,(44607/100000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(44607/100000)⟩, ⟨areaIndex (0,2,3),true,(259537/500000)⟩, ⟨areaIndex (5,8,9),true,(54619/500000)⟩,
   ⟨areaIndex (1,8,9),true,(6041/25000)⟩, ⟨areaIndex (4,7,9),true,(36157/125000)⟩, ⟨areaIndex (0,7,9),true,(30229/250000)⟩,
   ⟨areaIndex (0,4,8),true,(356863/1000000)⟩, ⟨areaIndex (1,4,7),true,(173871/500000)⟩, ⟨areaIndex (2,3,7),true,(16367/125000)⟩,
   ⟨areaIndex (2,5,7),true,(3873/40000)⟩, ⟨areaIndex (1,7,8),true,(85173/500000)⟩, ⟨areaIndex (1,3,7),true,(190451/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[24, 5, 20],⟨areaIndex (0,2,9),true,(42689/125000)⟩⟩, .regular ⟨.polynomial 56,[405, 7, 377],⟨areaIndex (0,3,4),true,(542863/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 13, 10],⟨areaIndex (1,2,3),true,(441651/1000000)⟩⟩, .regular ⟨.polynomial 57,[25, 13, 382],⟨areaIndex (1,2,8),true,(38361/100000)⟩⟩,
   .regular ⟨.polynomial 23,[367, 12, 387],⟨areaIndex (3,4,7),false,(156437/250000)⟩⟩, .regular ⟨.polynomial 24,[40, 384, 18],⟨areaIndex (2,4,7),false,(116577/500000)⟩⟩,
   .regular ⟨.polynomial 24,[389, 385, 19],⟨areaIndex (2,4,8),true,(115991/250000)⟩⟩, .regular ⟨.polynomial 25,[390, 27, 11],⟨areaIndex (2,4,9),true,(240529/500000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 387, 20],⟨areaIndex (2,5,8),true,(27893/62500)⟩⟩, .regular ⟨.polynomial 66,[4, 57, 22],⟨areaIndex (3,4,8),false,(242273/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[7],⟨areaIndex (1,2,5),true,(441651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[379, 387, 17, 415, 57, 22, 18],⟨areaIndex (1,7,8),true,(17049/100000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(17049/100000)⟩, ⟨areaIndex (1,2,5),true,(441651/1000000)⟩, ⟨areaIndex (3,4,8),false,(242273/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(27893/62500)⟩, ⟨areaIndex (2,4,9),true,(240529/500000)⟩, ⟨areaIndex (2,4,8),true,(115991/250000)⟩,
   ⟨areaIndex (2,4,7),false,(116577/500000)⟩, ⟨areaIndex (3,4,7),false,(156437/250000)⟩, ⟨areaIndex (1,2,8),true,(38361/100000)⟩,
   ⟨areaIndex (1,2,3),true,(441651/1000000)⟩, ⟨areaIndex (0,3,4),true,(542863/1000000)⟩, ⟨areaIndex (0,2,9),true,(42689/125000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[380, 388, 18, 416, 13, 46],⟨areaIndex (2,3,8),true,(140091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[381, 389, 19, 417, 12, 397, 5],⟨areaIndex (2,8,9),true,(20729/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[382, 390, 20, 418, 19, 51, 18],⟨areaIndex (7,8,9),true,(35111/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[382, 23, 26, 37, 408, 32, 392],⟨areaIndex (4,5,7),true,(6643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[382, 36, 403, 38, 431, 17, 35],⟨areaIndex (0,3,7),true,(16873/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[383, 37, 404, 39, 61, 17, 32],⟨areaIndex (0,7,8),true,(235917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[384, 38, 405, 40, 374, 5, 390],⟨areaIndex (3,7,8),true,(52897/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[385, 39, 406, 41, 61, 10, 21],⟨areaIndex (5,7,8),true,(258221/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[383, 396, 13, 7, 436, 435, 434],⟨areaIndex (0,1,8),true,(73359/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[384, 397, 14, 8, 37, 51, 424],⟨areaIndex (0,5,8),true,(44669/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[385, 398, 15, 9, 11, 417, 415],⟨areaIndex (1,5,8),true,(222597/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[58, 36, 402, 406, 37, 23],⟨areaIndex (0,2,7),true,(61877/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(61877/500000)⟩, ⟨areaIndex (1,5,8),true,(222597/500000)⟩, ⟨areaIndex (0,5,8),true,(44669/125000)⟩,
   ⟨areaIndex (0,1,8),true,(73359/500000)⟩, ⟨areaIndex (5,7,8),true,(258221/1000000)⟩, ⟨areaIndex (3,7,8),true,(52897/500000)⟩,
   ⟨areaIndex (0,7,8),true,(235917/1000000)⟩, ⟨areaIndex (0,3,7),true,(16873/62500)⟩, ⟨areaIndex (4,5,7),true,(6643/62500)⟩,
   ⟨areaIndex (7,8,9),true,(35111/250000)⟩, ⟨areaIndex (2,8,9),true,(20729/125000)⟩, ⟨areaIndex (2,3,8),true,(140091/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[59, 37, 403, 407, 47, 20],⟨areaIndex (1,2,7),true,(60429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[60, 38, 404, 408, 17, 11],⟨areaIndex (2,7,9),true,(1556/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[61, 39, 405, 409, 389, 16],⟨areaIndex (3,4,7),false,(312687/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[62, 40, 406, 410, 358, 404, 63],⟨areaIndex (3,5,7),false,(325069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[63, 41, 407, 411, 412, 403, 400],⟨areaIndex (3,7,9),true,(121633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[2, 42, 10, 405, 406, 1],⟨areaIndex (3,5,8),false,(235451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 10, 11, 404, 393, 47, 24],⟨areaIndex (2,4,8),false,(120469/200000)⟩⟩, .regular ⟨.polynomial 29,[410, 12],⟨areaIndex (2,3,4),true,(176411/250000)⟩⟩,
   .regular ⟨.polynomial 30,[411, 13],⟨areaIndex (2,3,5),true,(176411/250000)⟩⟩, .regular ⟨.polynomial 31,[9, 16, 41],⟨areaIndex (0,2,3),true,(262329/500000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 16, 413],⟨areaIndex (0,2,8),true,(452671/1000000)⟩⟩, .regular ⟨.polynomial 34,[439, 13, 409],⟨areaIndex (0,3,5),true,(67919/125000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(67919/125000)⟩, ⟨areaIndex (0,2,8),true,(452671/1000000)⟩, ⟨areaIndex (0,2,3),true,(262329/500000)⟩,
   ⟨areaIndex (2,3,5),true,(176411/250000)⟩, ⟨areaIndex (2,3,4),true,(176411/250000)⟩, ⟨areaIndex (2,4,8),false,(120469/200000)⟩,
   ⟨areaIndex (3,5,8),false,(235451/1000000)⟩, ⟨areaIndex (3,7,9),true,(121633/1000000)⟩, ⟨areaIndex (3,5,7),false,(325069/500000)⟩,
   ⟨areaIndex (3,4,7),false,(312687/500000)⟩, ⟨areaIndex (2,7,9),true,(1556/15625)⟩, ⟨areaIndex (1,2,7),true,(60429/500000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 35,[11, 47, 44],⟨areaIndex (1,2,3),true,(88449/200000)⟩⟩, .regular ⟨.polynomial 36,[12, 25, 416],⟨areaIndex (1,2,8),true,(96087/250000)⟩⟩,
   .regular ⟨.polynomial 63,[421, 12, 42],⟨areaIndex (2,4,9),true,(6023/12500)⟩⟩, .regular ⟨.polynomial 67,[415, 20, 52],⟨areaIndex (3,4,7),true,(238379/500000)⟩⟩,
   .regular ⟨.polynomial 39,[54, 419, 5, 423, 9],⟨areaIndex (0,2,7),true,(62569/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 58, 30, 9, 372],⟨areaIndex (1,2,4),true,(203087/500000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 421, 4, 425, 11],⟨areaIndex (1,2,7),true,(122053/1000000)⟩⟩, .regular ⟨.polynomial 58,[426, 29, 4, 422, 12],⟨areaIndex (2,7,9),true,(49999/500000)⟩⟩,
   .regular ⟨.polynomial 5,[10, 419, 42, 428, 407],⟨areaIndex (0,3,9),true,(231693/1000000)⟩⟩, .regular ⟨.polynomial 44,[441, 16, 56, 420, 18],⟨areaIndex (1,3,9),true,(45291/200000)⟩⟩,
   .regular ⟨.polynomial 64,[4, 417, 439, 39, 376],⟨areaIndex (2,4,5),true,(129211/1000000)⟩⟩, .regular ⟨.polynomial 49,[460, 14, 11, 36, 411],⟨areaIndex (0,2,5),true,(154361/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(154361/500000)⟩, ⟨areaIndex (2,4,5),true,(129211/1000000)⟩, ⟨areaIndex (1,3,9),true,(45291/200000)⟩,
   ⟨areaIndex (0,3,9),true,(231693/1000000)⟩, ⟨areaIndex (2,7,9),true,(49999/500000)⟩, ⟨areaIndex (1,2,7),true,(122053/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(203087/500000)⟩, ⟨areaIndex (0,2,7),true,(62569/500000)⟩, ⟨areaIndex (3,4,7),true,(238379/500000)⟩,
   ⟨areaIndex (2,4,9),true,(6023/12500)⟩, ⟨areaIndex (1,2,8),true,(96087/250000)⟩, ⟨areaIndex (1,2,3),true,(88449/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 8,[423, 13, 9, 452, 432, 54, 411],⟨areaIndex (0,8,9),true,(48087/200000)⟩⟩, .regular ⟨.polynomial 65,[15, 442, 17, 462, 47, 38, 413],⟨areaIndex (0,2,4),true,(365201/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[433, 53, 429, 440, 43, 437, 416],⟨areaIndex (4,7,8),true,(34869/125000)⟩⟩, .regular ⟨.polynomial 51,[22, 9, 438, 19, 5, 434, 413],⟨areaIndex (1,3,7),true,(95743/500000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 10, 55, 435, 439, 45, 414],⟨areaIndex (1,7,8),true,(86299/500000)⟩⟩, .regular ⟨.polynomial 52,[430, 10, 446, 61, 448, 436, 418],⟨areaIndex (2,5,7),true,(97053/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[450, 433, 430, 11, 410, 437, 384],⟨areaIndex (2,3,7),true,(65591/500000)⟩⟩, .regular ⟨.polynomial 60,[18, 39, 450, 438, 44, 15, 386],⟨areaIndex (1,4,7),true,(43947/125000)⟩⟩,
   .regular ⟨.polynomial 61,[22, 427, 20, 49, 8, 432, 387],⟨areaIndex (0,4,8),true,(72679/200000)⟩⟩, .regular ⟨.polynomial 17,[473, 28, 23, 444, 472, 13, 424],⟨areaIndex (0,7,9),true,(30601/250000)⟩⟩,
   .regular ⟨.polynomial 18,[26, 445, 454, 14, 16, 29, 425],⟨areaIndex (4,7,9),true,(145801/500000)⟩⟩, .regular ⟨.polynomial 62,[455, 44, 3, 431, 7, 429, 32],⟨areaIndex (1,8,9),true,(24413/100000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(24413/100000)⟩, ⟨areaIndex (4,7,9),true,(145801/500000)⟩, ⟨areaIndex (0,7,9),true,(30601/250000)⟩,
   ⟨areaIndex (0,4,8),true,(72679/200000)⟩, ⟨areaIndex (1,4,7),true,(43947/125000)⟩, ⟨areaIndex (2,3,7),true,(65591/500000)⟩,
   ⟨areaIndex (2,5,7),true,(97053/1000000)⟩, ⟨areaIndex (1,7,8),true,(86299/500000)⟩, ⟨areaIndex (1,3,7),true,(95743/500000)⟩,
   ⟨areaIndex (4,7,8),true,(34869/125000)⟩, ⟨areaIndex (0,2,4),true,(365201/1000000)⟩, ⟨areaIndex (0,8,9),true,(48087/200000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 54,[437, 46, 13, 432, 27, 430, 423],⟨areaIndex (5,8,9),true,(109527/1000000)⟩⟩, .regular ⟨.polynomial 55,[20, 44, 6],⟨areaIndex (0,2,3),true,(32893/62500)⟩⟩,
   .regular ⟨.polynomial 19,[21, 44, 441],⟨areaIndex (0,2,8),true,(90811/200000)⟩⟩, .regular ⟨.polynomial 20,[22, 5, 19],⟨areaIndex (0,2,9),true,(17377/50000)⟩⟩,
   .regular ⟨.polynomial 56,[468, 7, 440],⟨areaIndex (0,3,4),true,(109879/200000)⟩⟩, .regular ⟨.polynomial 22,[22, 13, 10],⟨areaIndex (1,2,3),true,(444721/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[23, 13, 445],⟨areaIndex (1,2,8),true,(387651/1000000)⟩⟩, .regular ⟨.polynomial 24,[36, 446, 16],⟨areaIndex (2,4,7),false,(230393/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[451, 447, 17],⟨areaIndex (2,4,8),true,(58119/125000)⟩⟩, .regular ⟨.polynomial 25,[452, 25, 10],⟨areaIndex (2,4,9),true,(2423/5000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 449, 50],⟨areaIndex (2,5,8),true,(224137/500000)⟩⟩, .regular ⟨.polynomial 66,[44, 52, 20],⟨areaIndex (3,4,8),false,(60157/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(60157/250000)⟩, ⟨areaIndex (2,5,8),true,(224137/500000)⟩, ⟨areaIndex (2,4,9),true,(2423/5000)⟩,
   ⟨areaIndex (2,4,8),true,(58119/125000)⟩, ⟨areaIndex (2,4,7),false,(230393/1000000)⟩, ⟨areaIndex (1,2,8),true,(387651/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(444721/1000000)⟩, ⟨areaIndex (0,3,4),true,(109879/200000)⟩, ⟨areaIndex (0,2,9),true,(17377/50000)⟩,
   ⟨areaIndex (0,2,8),true,(90811/200000)⟩, ⟨areaIndex (0,2,3),true,(32893/62500)⟩, ⟨areaIndex (5,8,9),true,(109527/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(444721/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[441, 449, 16, 477, 11, 41],⟨areaIndex (2,3,8),true,(140949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[442, 450, 17, 478, 10, 458, 4],⟨areaIndex (2,8,9),true,(166927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[443, 451, 18, 479, 17, 46, 16],⟨areaIndex (7,8,9),true,(141167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[443, 21, 24, 33, 469, 29, 453],⟨areaIndex (4,5,7),true,(106613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[443, 33, 464, 34, 492, 15, 32],⟨areaIndex (0,3,7),true,(136351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[444, 34, 465, 35, 57, 15, 29],⟨areaIndex (0,7,8),true,(239309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[445, 35, 466, 36, 435, 5, 451],⟨areaIndex (3,7,8),true,(10601/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[446, 36, 467, 37, 57, 9, 19],⟨areaIndex (5,7,8),true,(26007/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[444, 457, 12, 7, 497, 496, 495],⟨areaIndex (0,1,8),true,(146841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[445, 458, 13, 8, 34, 46, 485],⟨areaIndex (0,5,8),true,(181523/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[446, 459, 14, 9, 10, 478, 476],⟨areaIndex (1,5,8),true,(111543/250000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(111543/250000)⟩, ⟨areaIndex (0,5,8),true,(181523/500000)⟩, ⟨areaIndex (0,1,8),true,(146841/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(26007/100000)⟩, ⟨areaIndex (3,7,8),true,(10601/100000)⟩, ⟨areaIndex (0,7,8),true,(239309/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(136351/500000)⟩, ⟨areaIndex (4,5,7),true,(106613/1000000)⟩, ⟨areaIndex (7,8,9),true,(141167/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(166927/1000000)⟩, ⟨areaIndex (2,3,8),true,(140949/1000000)⟩, ⟨areaIndex (1,2,5),true,(444721/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[53, 33, 463, 467, 34, 21],⟨areaIndex (0,2,7),true,(12649/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[54, 34, 464, 468, 43, 18],⟨areaIndex (1,2,7),true,(122563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[55, 35, 465, 469, 16, 11],⟨areaIndex (2,7,9),true,(100593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[56, 36, 466, 470, 450, 15],⟨areaIndex (3,4,7),false,(31223/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[57, 37, 467, 471, 419, 465, 58],⟨areaIndex (3,5,7),false,(648919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[58, 38, 468, 472, 473, 464, 461],⟨areaIndex (3,7,9),true,(121717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[2, 39, 10, 466, 467, 1],⟨areaIndex (3,5,8),false,(233091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 10, 11, 465, 454, 44, 23],⟨areaIndex (2,4,8),false,(300507/500000)⟩⟩,
   .regular ⟨.polynomial 29,[471, 12],⟨areaIndex (2,3,4),true,(35293/50000)⟩⟩, .regular ⟨.polynomial 30,[472, 13],⟨areaIndex (2,3,5),true,(35293/50000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 16, 39],⟨areaIndex (0,2,3),true,(265187/500000)⟩⟩, .regular ⟨.polynomial 32,[10, 16, 474],⟨areaIndex (0,2,8),true,(458799/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(458799/1000000)⟩, ⟨areaIndex (0,2,3),true,(265187/500000)⟩, ⟨areaIndex (2,3,5),true,(35293/50000)⟩,
   ⟨areaIndex (2,3,4),true,(35293/50000)⟩, ⟨areaIndex (2,4,8),false,(300507/500000)⟩, ⟨areaIndex (3,5,8),false,(233091/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121717/1000000)⟩, ⟨areaIndex (3,5,7),false,(648919/1000000)⟩, ⟨areaIndex (3,4,7),false,(31223/50000)⟩,
   ⟨areaIndex (2,7,9),true,(100593/1000000)⟩, ⟨areaIndex (1,2,7),true,(122563/1000000)⟩, ⟨areaIndex (0,2,7),true,(12649/100000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 34,[500, 13, 470],⟨areaIndex (0,3,5),true,(274523/500000)⟩⟩, .regular ⟨.polynomial 35,[11, 45, 42],⟨areaIndex (1,2,3),true,(445231/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 45, 477],⟨areaIndex (1,2,8),true,(388161/1000000)⟩⟩, .regular ⟨.polynomial 63,[482, 12, 40],⟨areaIndex (2,4,9),true,(97039/200000)⟩⟩,
   .regular ⟨.polynomial 67,[476, 20, 49],⟨areaIndex (3,4,7),true,(238981/500000)⟩⟩, .regular ⟨.polynomial 39,[51, 480, 5, 484, 9],⟨areaIndex (0,2,7),true,(7969/62500)⟩⟩,
   .regular ⟨.polynomial 40,[4, 55, 29, 9, 433],⟨areaIndex (1,2,4),true,(16381/40000)⟩⟩, .regular ⟨.polynomial 41,[0, 482, 4, 486, 11],⟨areaIndex (1,2,7),true,(15429/125000)⟩⟩,
   .regular ⟨.polynomial 58,[487, 29, 4, 483, 12],⟨areaIndex (2,7,9),true,(25227/250000)⟩⟩, .regular ⟨.polynomial 5,[10, 480, 40, 489, 468],⟨areaIndex (0,3,9),true,(58571/250000)⟩⟩,
   .regular ⟨.polynomial 44,[502, 16, 54, 481, 18],⟨areaIndex (1,3,9),true,(227347/1000000)⟩⟩, .regular ⟨.polynomial 64,[4, 478, 500, 38, 437],⟨areaIndex (2,4,5),true,(32457/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(32457/250000)⟩, ⟨areaIndex (1,3,9),true,(227347/1000000)⟩, ⟨areaIndex (0,3,9),true,(58571/250000)⟩,
   ⟨areaIndex (2,7,9),true,(25227/250000)⟩, ⟨areaIndex (1,2,7),true,(15429/125000)⟩, ⟨areaIndex (1,2,4),true,(16381/40000)⟩,
   ⟨areaIndex (0,2,7),true,(7969/62500)⟩, ⟨areaIndex (3,4,7),true,(238981/500000)⟩, ⟨areaIndex (2,4,9),true,(97039/200000)⟩,
   ⟨areaIndex (1,2,8),true,(388161/1000000)⟩, ⟨areaIndex (1,2,3),true,(445231/1000000)⟩, ⟨areaIndex (0,3,5),true,(274523/500000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 49,[521, 14, 11, 35, 472],⟨areaIndex (0,2,5),true,(156493/500000)⟩⟩, .regular ⟨.polynomial 8,[484, 13, 9, 513, 493, 52, 472],⟨areaIndex (0,8,9),true,(24353/100000)⟩⟩,
   .regular ⟨.polynomial 65,[15, 503, 17, 523, 45, 37, 474],⟨areaIndex (0,2,4),true,(370457/1000000)⟩⟩, .regular ⟨.polynomial 12,[494, 51, 490, 501, 42, 498, 477],⟨areaIndex (4,7,8),true,(279701/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[22, 9, 499, 19, 5, 495, 474],⟨areaIndex (1,3,7),true,(192253/1000000)⟩⟩, .regular ⟨.polynomial 59,[37, 10, 53, 496, 500, 44, 475],⟨areaIndex (1,7,8),true,(43533/250000)⟩⟩,
   .regular ⟨.polynomial 52,[491, 10, 507, 59, 509, 497, 479],⟨areaIndex (2,5,7),true,(48613/500000)⟩⟩, .regular ⟨.polynomial 15,[511, 494, 491, 11, 471, 498, 445],⟨areaIndex (2,3,7),true,(131371/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 39, 511, 499, 43, 15, 447],⟨areaIndex (1,4,7),true,(35429/100000)⟩⟩, .regular ⟨.polynomial 61,[22, 488, 20, 48, 8, 493, 448],⟨areaIndex (0,4,8),true,(36793/100000)⟩⟩,
   .regular ⟨.polynomial 17,[534, 28, 23, 505, 533, 13, 485],⟨areaIndex (0,7,9),true,(61753/500000)⟩⟩, .regular ⟨.polynomial 18,[26, 506, 515, 14, 16, 29, 486],⟨areaIndex (4,7,9),true,(73337/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(73337/250000)⟩, ⟨areaIndex (0,7,9),true,(61753/500000)⟩, ⟨areaIndex (0,4,8),true,(36793/100000)⟩,
   ⟨areaIndex (1,4,7),true,(35429/100000)⟩, ⟨areaIndex (2,3,7),true,(131371/1000000)⟩, ⟨areaIndex (2,5,7),true,(48613/500000)⟩,
   ⟨areaIndex (1,7,8),true,(43533/250000)⟩, ⟨areaIndex (1,3,7),true,(192253/1000000)⟩, ⟨areaIndex (4,7,8),true,(279701/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(370457/1000000)⟩, ⟨areaIndex (0,8,9),true,(24353/100000)⟩, ⟨areaIndex (0,2,5),true,(156493/500000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 62,[516, 44, 3, 492, 7, 490, 32],⟨areaIndex (1,8,9),true,(30731/125000)⟩⟩, .regular ⟨.polynomial 54,[498, 46, 13, 493, 27, 491, 484],⟨areaIndex (5,8,9),true,(54869/500000)⟩⟩,
   .regular ⟨.polynomial 55,[20, 44, 6],⟨areaIndex (0,2,3),true,(531577/1000000)⟩⟩, .regular ⟨.polynomial 19,[21, 44, 502],⟨areaIndex (0,2,8),true,(459813/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[22, 5, 19],⟨areaIndex (0,2,9),true,(175959/500000)⟩⟩, .regular ⟨.polynomial 56,[529, 7, 501],⟨areaIndex (0,3,4),true,(55393/100000)⟩⟩,
   .regular ⟨.polynomial 22,[22, 13, 10],⟨areaIndex (1,2,3),true,(27941/62500)⟩⟩, .regular ⟨.polynomial 57,[23, 13, 506],⟨areaIndex (1,2,8),true,(97641/250000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 507, 16],⟨areaIndex (2,4,7),false,(228313/1000000)⟩⟩, .regular ⟨.polynomial 24,[512, 508, 17],⟨areaIndex (2,4,8),true,(465701/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[513, 25, 10],⟨areaIndex (2,4,9),true,(60907/125000)⟩⟩, .regular ⟨.polynomial 26,[16, 510, 50],⟨areaIndex (2,5,8),true,(56287/125000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(56287/125000)⟩, ⟨areaIndex (2,4,9),true,(60907/125000)⟩, ⟨areaIndex (2,4,8),true,(465701/1000000)⟩,
   ⟨areaIndex (2,4,7),false,(228313/1000000)⟩, ⟨areaIndex (1,2,8),true,(97641/250000)⟩, ⟨areaIndex (1,2,3),true,(27941/62500)⟩,
   ⟨areaIndex (0,3,4),true,(55393/100000)⟩, ⟨areaIndex (0,2,9),true,(175959/500000)⟩, ⟨areaIndex (0,2,8),true,(459813/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(531577/1000000)⟩, ⟨areaIndex (5,8,9),true,(54869/500000)⟩, ⟨areaIndex (1,8,9),true,(30731/125000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 66,[44, 52, 20],⟨areaIndex (3,4,8),false,(238749/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(27941/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[502, 510, 16, 538, 11, 41],⟨areaIndex (2,3,8),true,(141579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[503, 511, 17, 539, 10, 519, 4],⟨areaIndex (2,8,9),true,(167731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[504, 512, 18, 540, 17, 46, 16],⟨areaIndex (7,8,9),true,(70779/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,5, false⟩,[504, 21, 24, 33, 530, 29, 514],⟨areaIndex (4,5,7),true,(21369/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[504, 33, 525, 34, 553, 15, 32],⟨areaIndex (0,3,7),true,(137361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,8, true⟩,[505, 34, 526, 35, 57, 15, 29],⟨areaIndex (0,7,8),true,(3778/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[506, 35, 527, 36, 496, 5, 512],⟨areaIndex (3,7,8),true,(106171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[507, 36, 528, 37, 57, 9, 19],⟨areaIndex (5,7,8),true,(65389/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[505, 518, 12, 7, 33, 45, 545],⟨areaIndex (0,5,8),true,(367031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[506, 519, 13, 8, 9, 538, 536],⟨areaIndex (1,5,8),true,(89383/200000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(89383/200000)⟩, ⟨areaIndex (0,5,8),true,(367031/1000000)⟩, ⟨areaIndex (5,7,8),true,(65389/250000)⟩,
   ⟨areaIndex (3,7,8),true,(106171/1000000)⟩, ⟨areaIndex (0,7,8),true,(3778/15625)⟩, ⟨areaIndex (0,3,7),true,(137361/500000)⟩,
   ⟨areaIndex (4,5,7),true,(21369/200000)⟩, ⟨areaIndex (7,8,9),true,(70779/500000)⟩, ⟨areaIndex (2,8,9),true,(167731/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(141579/1000000)⟩, ⟨areaIndex (1,2,5),true,(27941/62500)⟩, ⟨areaIndex (3,4,8),false,(238749/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[52, 32, 523, 527, 33, 20],⟨areaIndex (0,2,7),true,(64237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[53, 33, 524, 528, 42, 17],⟨areaIndex (1,2,7),true,(30951/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[54, 34, 525, 529, 15, 10],⟨areaIndex (2,7,9),true,(101351/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[55, 35, 526, 530, 510, 14],⟨areaIndex (3,4,7),false,(62367/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[56, 36, 527, 531, 479, 525, 57],⟨areaIndex (3,5,7),false,(323991/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[57, 37, 528, 532, 533, 524, 521],⟨areaIndex (3,7,9),true,(121781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,3,5, true⟩,[2, 38, 9, 526, 527, 1],⟨areaIndex (3,5,8),false,(57809/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[2, 9, 10, 525, 514, 43, 22],⟨areaIndex (2,4,8),false,(150003/250000)⟩⟩,
   .regular ⟨.polynomial 29,[531, 11],⟨areaIndex (2,3,4),true,(706021/1000000)⟩⟩, .regular ⟨.polynomial 30,[532, 12],⟨areaIndex (2,3,5),true,(706021/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[9, 15, 38],⟨areaIndex (0,2,3),true,(534567/1000000)⟩⟩, .regular ⟨.polynomial 32,[10, 15, 534],⟨areaIndex (0,2,8),true,(231633/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(231633/500000)⟩, ⟨areaIndex (0,2,3),true,(534567/1000000)⟩, ⟨areaIndex (2,3,5),true,(706021/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(706021/1000000)⟩, ⟨areaIndex (2,4,8),false,(150003/250000)⟩, ⟨areaIndex (3,5,8),false,(57809/250000)⟩,
   ⟨areaIndex (3,7,9),true,(121781/1000000)⟩, ⟨areaIndex (3,5,7),false,(323991/500000)⟩, ⟨areaIndex (3,4,7),false,(62367/100000)⟩,
   ⟨areaIndex (2,7,9),true,(101351/1000000)⟩, ⟨areaIndex (1,2,7),true,(30951/250000)⟩, ⟨areaIndex (0,2,7),true,(64237/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 34,[560, 13, 530],⟨areaIndex (0,3,5),true,(553031/1000000)⟩⟩, .regular ⟨.polynomial 35,[11, 44, 41],⟨areaIndex (1,2,3),true,(111857/250000)⟩⟩,
   .regular ⟨.polynomial 36,[12, 44, 537],⟨areaIndex (1,2,8),true,(48867/125000)⟩⟩, .regular ⟨.polynomial 68,[7, 542, 538],⟨areaIndex (4,7,8),false,(103503/250000)⟩⟩,
   .regular ⟨.polynomial 63,[543, 13, 40],⟨areaIndex (2,4,9),true,(487699/1000000)⟩⟩, .regular ⟨.polynomial 67,[537, 20, 49],⟨areaIndex (3,4,7),true,(59859/125000)⟩⟩,
   .regular ⟨.polynomial 39,[51, 541, 6, 545, 10],⟨areaIndex (0,2,7),true,(16153/125000)⟩⟩, .regular ⟨.polynomial 40,[5, 55, 29, 10, 494],⟨areaIndex (1,2,4),true,(412039/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 543, 5, 547, 12],⟨areaIndex (1,2,7),true,(62229/500000)⟩⟩, .regular ⟨.polynomial 58,[548, 29, 4, 544, 13],⟨areaIndex (2,7,9),true,(101589/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[11, 541, 40, 550, 529],⟨areaIndex (0,3,9),true,(118079/500000)⟩⟩, .regular ⟨.polynomial 44,[563, 17, 54, 542, 19],⟨areaIndex (1,3,9),true,(228053/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(228053/1000000)⟩, ⟨areaIndex (0,3,9),true,(118079/500000)⟩, ⟨areaIndex (2,7,9),true,(101589/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(62229/500000)⟩, ⟨areaIndex (1,2,4),true,(412039/1000000)⟩, ⟨areaIndex (0,2,7),true,(16153/125000)⟩,
   ⟨areaIndex (3,4,7),true,(59859/125000)⟩, ⟨areaIndex (2,4,9),true,(487699/1000000)⟩, ⟨areaIndex (4,7,8),false,(103503/250000)⟩,
   ⟨areaIndex (1,2,8),true,(48867/125000)⟩, ⟨areaIndex (1,2,3),true,(111857/250000)⟩, ⟨areaIndex (0,3,5),true,(553031/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 64,[4, 539, 561, 38, 498],⟨areaIndex (2,4,5),true,(130293/1000000)⟩⟩, .regular ⟨.polynomial 49,[582, 15, 12, 35, 533],⟨areaIndex (0,2,5),true,(4939/15625)⟩⟩,
   .regular ⟨.polynomial 69,[553, 29, 549, 8, 10],⟨areaIndex (2,3,7),true,(65709/500000)⟩⟩, .regular ⟨.polynomial 65,[16, 564, 18, 584, 45, 37, 535],⟨areaIndex (0,2,4),true,(37427/100000)⟩⟩,
   .regular ⟨.polynomial 12,[555, 51, 551, 562, 42, 559, 538],⟨areaIndex (4,7,8),true,(35029/125000)⟩⟩, .regular ⟨.polynomial 51,[23, 9, 560, 20, 5, 556, 535],⟨areaIndex (1,3,7),true,(96417/500000)⟩⟩,
   .regular ⟨.polynomial 59,[37, 10, 53, 557, 561, 44, 536],⟨areaIndex (1,7,8),true,(175181/1000000)⟩⟩, .regular ⟨.polynomial 52,[552, 10, 568, 4, 570, 558, 540],⟨areaIndex (2,5,7),true,(97361/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[572, 555, 552, 11, 532, 559, 506],⟨areaIndex (2,3,7),true,(16439/125000)⟩⟩, .regular ⟨.polynomial 60,[19, 39, 572, 560, 43, 15, 508],⟨areaIndex (1,4,7),true,(178171/500000)⟩⟩,
   .regular ⟨.polynomial 61,[23, 549, 21, 48, 8, 554, 509],⟨areaIndex (0,4,8),true,(185589/500000)⟩⟩, .regular ⟨.polynomial 17,[595, 29, 24, 566, 594, 13, 546],⟨areaIndex (0,7,9),true,(62159/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (0,7,9),true,(62159/500000)⟩, ⟨areaIndex (0,4,8),true,(185589/500000)⟩, ⟨areaIndex (1,4,7),true,(178171/500000)⟩,
   ⟨areaIndex (2,3,7),true,(16439/125000)⟩, ⟨areaIndex (2,5,7),true,(97361/1000000)⟩, ⟨areaIndex (1,7,8),true,(175181/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(96417/500000)⟩, ⟨areaIndex (4,7,8),true,(35029/125000)⟩, ⟨areaIndex (0,2,4),true,(37427/100000)⟩,
   ⟨areaIndex (2,3,7),true,(65709/500000)⟩, ⟨areaIndex (0,2,5),true,(4939/15625)⟩, ⟨areaIndex (2,4,5),true,(130293/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 18,[27, 567, 576, 14, 16, 30, 547],⟨areaIndex (4,7,9),true,(294657/1000000)⟩⟩, .regular ⟨.polynomial 62,[577, 44, 3, 553, 7, 551, 33],⟨areaIndex (1,8,9),true,(7719/31250)⟩⟩,
   .regular ⟨.polynomial 54,[559, 46, 13, 554, 28, 552, 545],⟨areaIndex (5,8,9),true,(21979/200000)⟩⟩, .regular ⟨.polynomial 55,[20, 44, 6],⟨areaIndex (0,2,3),true,(267729/500000)⟩⟩,
   .regular ⟨.polynomial 19,[21, 44, 563],⟨areaIndex (0,2,8),true,(29001/62500)⟩⟩, .regular ⟨.polynomial 20,[22, 5, 19],⟨areaIndex (0,2,9),true,(355131/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[21, 12, 9],⟨areaIndex (1,2,3),true,(112201/250000)⟩⟩, .regular ⟨.polynomial 57,[22, 12, 566],⟨areaIndex (1,2,8),true,(392639/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[36, 567, 15],⟨areaIndex (2,4,7),false,(11339/50000)⟩⟩, .regular ⟨.polynomial 24,[572, 568, 16],⟨areaIndex (2,4,8),true,(58279/125000)⟩⟩,
   .regular ⟨.polynomial 25,[573, 24, 9],⟨areaIndex (2,4,9),true,(244623/500000)⟩⟩, .regular ⟨.polynomial 26,[15, 570, 49],⟨areaIndex (2,5,8),true,(451917/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(451917/1000000)⟩, ⟨areaIndex (2,4,9),true,(244623/500000)⟩, ⟨areaIndex (2,4,8),true,(58279/125000)⟩,
   ⟨areaIndex (2,4,7),false,(11339/50000)⟩, ⟨areaIndex (1,2,8),true,(392639/1000000)⟩, ⟨areaIndex (1,2,3),true,(112201/250000)⟩,
   ⟨areaIndex (0,2,9),true,(355131/1000000)⟩, ⟨areaIndex (0,2,8),true,(29001/62500)⟩, ⟨areaIndex (0,2,3),true,(267729/500000)⟩,
   ⟨areaIndex (5,8,9),true,(21979/200000)⟩, ⟨areaIndex (1,8,9),true,(7719/31250)⟩, ⟨areaIndex (4,7,9),true,(294657/1000000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 66,[44, 51, 19],⟨areaIndex (3,4,8),false,(237267/1000000)⟩⟩, .regular ⟨.polynomial 27,[6],⟨areaIndex (1,2,5),true,(112201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, false⟩,[562, 570, 15, 598, 10, 41],⟨areaIndex (2,3,8),true,(142041/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,9, false⟩,[563, 571, 16, 599, 9, 579, 4],⟨areaIndex (2,8,9),true,(168327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[564, 572, 17, 600, 16, 46, 15],⟨areaIndex (7,8,9),true,(2837/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,0,3, true⟩,[563, 31, 584, 32, 612, 13, 30],⟨areaIndex (0,3,7),true,(17263/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[564, 32, 585, 33, 554, 3, 570],⟨areaIndex (3,7,8),true,(6643/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,5,8, true⟩,[565, 33, 586, 34, 55, 7, 16],⟨areaIndex (5,7,8),true,(32837/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,5, true⟩,[563, 576, 10, 5, 30, 43, 603],⟨areaIndex (0,5,8),true,(369843/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,0,2, false⟩,[49, 28, 580, 584, 29, 16],⟨areaIndex (0,2,7),true,(129931/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[50, 29, 581, 585, 38, 14],⟨areaIndex (1,2,7),true,(62361/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,2,9, false⟩,[51, 30, 582, 586, 12, 7],⟨areaIndex (2,7,9),true,(101921/1000000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(101921/1000000)⟩, ⟨areaIndex (1,2,7),true,(62361/500000)⟩, ⟨areaIndex (0,2,7),true,(129931/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(369843/1000000)⟩, ⟨areaIndex (5,7,8),true,(32837/125000)⟩, ⟨areaIndex (3,7,8),true,(6643/62500)⟩,
   ⟨areaIndex (0,3,7),true,(17263/62500)⟩, ⟨areaIndex (7,8,9),true,(2837/20000)⟩, ⟨areaIndex (2,8,9),true,(168327/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(142041/1000000)⟩, ⟨areaIndex (1,2,5),true,(112201/250000)⟩, ⟨areaIndex (3,4,8),false,(237267/1000000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,3,4, true⟩,[52, 31, 583, 587, 567, 11],⟨areaIndex (3,4,7),false,(623063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,4), 7,3,5, true⟩,[53, 32, 584, 588, 536, 582, 54],⟨areaIndex (3,5,7),false,(323631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,4), 7,3,9, true⟩,[54, 33, 585, 589, 590, 581, 578],⟨areaIndex (3,7,9),true,(121829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,4, false⟩,[1, 7, 8, 581, 570, 38, 18],⟨areaIndex (2,4,8),false,(599261/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[587, 9],⟨areaIndex (2,3,4),true,(353069/500000)⟩⟩, .regular ⟨.polynomial 30,[588, 10],⟨areaIndex (2,3,5),true,(353069/500000)⟩⟩,
   .regular ⟨.polynomial 31,[8, 12, 33],⟨areaIndex (0,2,3),true,(537651/1000000)⟩⟩, .regular ⟨.polynomial 34,[615, 10, 585],⟨areaIndex (0,3,5),true,(555843/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 38, 35],⟨areaIndex (1,2,3),true,(112267/250000)⟩⟩, .regular ⟨.polynomial 36,[10, 38, 592],⟨areaIndex (1,2,8),true,(392903/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[597, 10, 33],⟨areaIndex (2,4,9),true,(244789/500000)⟩⟩, .regular ⟨.polynomial 40,[2, 46, 21, 6, 546],⟨areaIndex (1,2,4),true,(206961/500000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(206961/500000)⟩, ⟨areaIndex (2,4,9),true,(244789/500000)⟩, ⟨areaIndex (1,2,8),true,(392903/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(112267/250000)⟩, ⟨areaIndex (0,3,5),true,(555843/1000000)⟩, ⟨areaIndex (0,2,3),true,(537651/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(353069/500000)⟩, ⟨areaIndex (2,3,4),true,(353069/500000)⟩, ⟨areaIndex (2,4,8),false,(599261/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(121829/1000000)⟩, ⟨areaIndex (3,5,7),false,(323631/500000)⟩, ⟨areaIndex (3,4,7),false,(623063/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 41,[0, 595, 2, 599, 8],⟨areaIndex (1,2,7),true,(31303/250000)⟩⟩, .regular ⟨.polynomial 58,[600, 21, 2, 596, 9],⟨areaIndex (2,7,9),true,(102101/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[614, 11, 44, 593, 13],⟨areaIndex (1,3,9),true,(228591/1000000)⟩⟩, .regular ⟨.polynomial 49,[632, 9, 7, 25, 583],⟨areaIndex (0,2,5),true,(318359/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[603, 38, 599, 610, 30, 607, 586],⟨areaIndex (4,7,8),true,(56119/200000)⟩⟩, .regular ⟨.polynomial 51,[14, 5, 608, 12, 2, 604, 583],⟨areaIndex (1,3,7),true,(19327/100000)⟩⟩,
   .regular ⟨.polynomial 59,[25, 6, 40, 605, 609, 32, 584],⟨areaIndex (1,7,8),true,(175947/1000000)⟩⟩, .regular ⟨.polynomial 61,[12, 594, 11, 33, 3, 599, 554],⟨areaIndex (0,4,8),true,(74699/200000)⟩⟩,
   .regular ⟨.polynomial 56,[628, 0, 600],⟨areaIndex (0,3,4),true,(111899/200000)⟩⟩, .regular ⟨.polynomial 57,[8, 2, 604],⟨areaIndex (1,2,8),true,(394159/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[9, 613, 8],⟨areaIndex (1,2,9),true,(320313/1000000)⟩⟩, .regular ⟨.polynomial 24,[610, 606, 6],⟨areaIndex (2,4,8),true,(93319/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(93319/200000)⟩, ⟨areaIndex (1,2,9),true,(320313/1000000)⟩, ⟨areaIndex (1,2,8),true,(394159/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(111899/200000)⟩, ⟨areaIndex (0,4,8),true,(74699/200000)⟩, ⟨areaIndex (1,7,8),true,(175947/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(19327/100000)⟩, ⟨areaIndex (4,7,8),true,(56119/200000)⟩, ⟨areaIndex (0,2,5),true,(318359/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(228591/1000000)⟩, ⟨areaIndex (2,7,9),true,(102101/1000000)⟩, ⟨areaIndex (1,2,7),true,(31303/250000)⟩] ++ state47

theorem steps48_checked : replay facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,4), 7,1,2, false⟩,[20, 7, 607, 611, 12, 2],⟨areaIndex (1,2,7),true,(125407/1000000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(125407/1000000)⟩] ++ state48

theorem steps49_checked : replay facts clauses state48 steps49 = some state49 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(111899/200000)⟩,
   ⟨areaIndex (0,3,5),true,(555843/1000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(125407/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(394159/1000000)⟩, ⟨areaIndex (1,2,9),true,(320313/1000000)⟩, ⟨areaIndex (1,3,7),true,(19327/100000)⟩,
   ⟨areaIndex (1,3,9),true,(228591/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(353069/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93319/200000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state49.contains) = true := by decide +kernel
  intro e he
  exact hb50 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmmpppmStage1
