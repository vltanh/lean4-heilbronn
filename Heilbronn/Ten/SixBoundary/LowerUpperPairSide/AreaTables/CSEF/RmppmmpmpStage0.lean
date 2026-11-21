module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((62761/500000),(263277/500000)), ((16199/125000),(293723/1000000)), ((93/250),(870407/1000000)), ((85477/200000),(843117/1000000)), ((16199/125000),(293723/1000000)), ((221063/500000),(843117/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((359631/1000000),(1983/2500)), ((49569/250000),(638023/1000000)), ((60259/200000),(782323/1000000)), ((65447/125000),(866677/1000000)), ((685677/1000000),(1)), ((12553/100000),(282079/500000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,9),false,(134781080141/200000000000)⟩, ⟨areaIndex (3,4,5),false,(562203770743/1000000000000)⟩, ⟨areaIndex (2,8,9),false,(58416194739/100000000000)⟩,
   ⟨areaIndex (2,5,9),false,(184836063/250000000)⟩, ⟨areaIndex (2,4,9),false,(47797275779/62500000000)⟩, ⟨areaIndex (2,3,8),false,(120777148697/200000000000)⟩,
   ⟨areaIndex (2,3,5),false,(843117/1000000)⟩, ⟨areaIndex (2,3,4),false,(104047288217/125000000000)⟩, ⟨areaIndex (1,5,9),false,(100870768159/125000000000)⟩,
   ⟨areaIndex (1,4,9),false,(108801/125000)⟩, ⟨areaIndex (1,4,5),false,(293723/1000000)⟩, ⟨areaIndex (1,3,8),false,(680979307561/1000000000000)⟩,
   ⟨areaIndex (1,3,5),false,(843117/1000000)⟩, ⟨areaIndex (1,3,4),false,(108801/125000)⟩, ⟨areaIndex (0,5,9),false,(143519/200000)⟩,
   ⟨areaIndex (0,4,9),false,(13663702551/15625000000)⟩, ⟨areaIndex (0,1,4),false,(293723/1000000)⟩, ⟨areaIndex (0,1,3),false,(619535834049/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(20952711783/125000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(195977/500000)⟩, ⟨areaIndex (1,4,5),true,(16199/125000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(437796229257/1000000000000)⟩, ⟨areaIndex (1,3,4),true,(706277/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,7),true,(137524849339/1000000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(380464165951/1000000000000)⟩,
   ⟨areaIndex (0,2,4),true,(15272443623/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16199/125000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (134781080141/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (562203770743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (58416194739/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (184836063/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (47797275779/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (120777148697/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (843117/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104047288217/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (100870768159/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (108801/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (293723/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (680979307561/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (843117/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (108801/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (143519/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (13663702551/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (293723/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (619535834049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (20952711783/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (195977/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16199/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (437796229257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (706277/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (137524849339/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (380464165951/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (15272443623/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (16199/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨4,1,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 3 2 4 7 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 5 2 3 4 7

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 4 0 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 7 0 1 3 4

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 7 1 3 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 8 1 3 4 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 8 0 1 4 5

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 7 8 1 2 3 4

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 7 9 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .affine (0,5,7,9)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,3,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (1,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (1,5,7,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,3,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (3,4,8,9)

def clause24 : Clause := [(relation24.index facts false).getD []]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,4)]), ((-1),[(2,7,8)]), ((-1),[(4,7,8)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation30 : Relation := .fan (0,1,3) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,5,9) 7

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (2,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,9) 7

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (2,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (3,4,9) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨4,1,3,7,8⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 0 7 2 3 4 5

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .six 1 7 2 3 4 9

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .six 3 7 0 1 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (2,4,7,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,3,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (1,3,5,7)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,3,4,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   clause29_holds S hs,
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[7, 36, 27],⟨areaIndex (2,4,8),false,(460379/1000000)⟩⟩, .regular ⟨.polynomial 1,[62, 54, 59, 58, 17],⟨areaIndex (0,2,5),true,(1669/15625)⟩⟩,
   .regular ⟨.polynomial 2,[63, 46, 61, 51, 19],⟨areaIndex (1,2,4),true,(62737/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 38, 48, 40, 7],⟨areaIndex (1,2,3),true,(49827/500000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 32, 46, 41, 17],⟨areaIndex (2,3,7),true,(53047/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 31, 49, 40, 12],⟨areaIndex (1,3,9),true,(112313/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 26, 45, 33, 6],⟨areaIndex (1,4,8),true,(151557/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 27, 40, 34, 7],⟨areaIndex (2,4,8),true,(5371/40000)⟩⟩,
   .regular ⟨.polynomial 8,[66, 37, 61, 51, 18],⟨areaIndex (0,3,5),true,(45391/200000)⟩⟩, .regular ⟨.polynomial 9,[45, 29, 39, 36, 8],⟨areaIndex (3,8,9),true,(1409/12500)⟩⟩,
   .regular ⟨.polynomial 10,[31, 6, 42, 54, 2, 52, 21],⟨areaIndex (2,4,7),true,(64201/500000)⟩⟩, .regular ⟨.polynomial 11,[39, 59, 0, 54, 6, 51, 18],⟨areaIndex (1,5,7),true,(115223/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(115223/1000000)⟩, ⟨areaIndex (2,4,7),true,(64201/500000)⟩, ⟨areaIndex (3,8,9),true,(1409/12500)⟩,
   ⟨areaIndex (0,3,5),true,(45391/200000)⟩, ⟨areaIndex (2,4,8),true,(5371/40000)⟩, ⟨areaIndex (1,4,8),true,(151557/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(112313/1000000)⟩, ⟨areaIndex (2,3,7),true,(53047/500000)⟩, ⟨areaIndex (1,2,3),true,(49827/500000)⟩,
   ⟨areaIndex (1,2,4),true,(62737/500000)⟩, ⟨areaIndex (0,2,5),true,(1669/15625)⟩, ⟨areaIndex (2,4,8),false,(460379/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[31, 69, 62, 46, 63, 1, 16],⟨areaIndex (0,5,7),true,(96943/1000000)⟩⟩, .regular ⟨.polynomial 13,[73, 2, 69, 60, 72, 8, 26],⟨areaIndex (0,2,7),true,(19521/200000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 61, 54, 9, 57, 3, 27],⟨areaIndex (2,5,7),true,(110189/1000000)⟩⟩, .regular ⟨.polynomial 15,[59, 47, 43, 61, 57, 7, 20],⟨areaIndex (1,4,7),true,(172413/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[75, 41, 69, 57, 74, 43, 26],⟨areaIndex (0,3,8),true,(4963/31250)⟩⟩, .regular ⟨.polynomial 17,[13, 38, 61, 49, 14, 41, 24],⟨areaIndex (1,7,8),true,(1626/15625)⟩⟩,
   .regular ⟨.polynomial 18,[55, 37, 47, 49, 52, 41, 24],⟨areaIndex (4,7,9),true,(15727/125000)⟩⟩, .regular ⟨.polynomial 19,[6, 69, 38],⟨areaIndex (0,5,9),true,(282943/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[33, 13, 47],⟨areaIndex (1,3,8),false,(625851/1000000)⟩⟩, .regular ⟨.polynomial 21,[63, 3, 45],⟨areaIndex (1,3,8),true,(18129/62500)⟩⟩,
   .regular ⟨.polynomial 22,[10, 60, 41],⟨areaIndex (1,5,9),true,(301223/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 55, 47],⟨areaIndex (2,3,8),true,(146047/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(146047/500000)⟩, ⟨areaIndex (1,5,9),true,(301223/1000000)⟩, ⟨areaIndex (1,3,8),true,(18129/62500)⟩,
   ⟨areaIndex (1,3,8),false,(625851/1000000)⟩, ⟨areaIndex (0,5,9),true,(282943/1000000)⟩, ⟨areaIndex (4,7,9),true,(15727/125000)⟩,
   ⟨areaIndex (1,7,8),true,(1626/15625)⟩, ⟨areaIndex (0,3,8),true,(4963/31250)⟩, ⟨areaIndex (1,4,7),true,(172413/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(110189/1000000)⟩, ⟨areaIndex (0,2,7),true,(19521/200000)⟩, ⟨areaIndex (0,5,7),true,(96943/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[51, 14, 44],⟨areaIndex (3,4,9),true,(1867/6250)⟩⟩, .regular ⟨.polynomial 25,[21],⟨areaIndex (1,2,5),true,(49827/500000)⟩⟩,
   .regular ⟨.polynomial 26,[55],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 27,[64],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[43, 9, 78, 80, 89, 25, 73],⟨areaIndex (1,2,7),true,(96453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,3,4, false⟩,[43, 48, 79, 16, 85, 58, 4],⟨areaIndex (3,4,7),true,(294813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,3,8, false⟩,[44, 49, 80, 17, 13, 55, 20],⟨areaIndex (3,7,8),true,(104193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,3, false⟩,[44, 1, 15, 73, 27, 68],⟨areaIndex (2,3,7),true,(1686/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,5, true⟩,[45, 59, 25, 10, 90, 23, 85],⟨areaIndex (0,5,8),true,(29081/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[12, 2, 15, 75, 78, 68, 63],⟨areaIndex (2,7,9),true,(120639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[42, 53, 72, 22, 78, 63, 9],⟨areaIndex (3,4,7),true,(331057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[43, 54, 73, 23, 13, 60, 25],⟨areaIndex (3,7,8),true,(59263/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(59263/500000)⟩, ⟨areaIndex (3,4,7),true,(331057/1000000)⟩, ⟨areaIndex (2,7,9),true,(120639/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(29081/250000)⟩, ⟨areaIndex (2,3,7),true,(1686/15625)⟩, ⟨areaIndex (3,7,8),true,(104193/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(294813/1000000)⟩, ⟨areaIndex (1,2,7),true,(96453/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(721/1000)⟩, ⟨areaIndex (1,2,5),true,(49827/500000)⟩, ⟨areaIndex (3,4,9),true,(1867/6250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[44, 55, 74, 24, 29, 58, 56],⟨areaIndex (4,7,8),true,(24937/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[44, 2, 26, 5, 44],⟨areaIndex (3,4,7),false,(596073/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[45, 65, 30, 14, 99, 98, 97],⟨areaIndex (0,1,8),true,(27169/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[46, 66, 31, 15, 13, 82, 79],⟨areaIndex (1,5,8),true,(164707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[47, 67, 32, 16, 47],⟨areaIndex (2,4,8),false,(89457/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[48, 68, 33, 17, 76, 16],⟨areaIndex (3,8,9),true,(7201/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[47, 6, 74, 10, 103, 102, 3],⟨areaIndex (0,1,7),true,(1293/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[48, 7, 75, 11, 40, 87, 36],⟨areaIndex (1,4,7),true,(219579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[49, 8, 76, 12, 18, 87, 4],⟨areaIndex (1,5,7),true,(20419/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[50, 9, 77, 13, 82, 37],⟨areaIndex (2,4,7),true,(13087/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[49, 65, 12, 31, 83, 75, 21],⟨areaIndex (3,4,7),true,(16707/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[50, 66, 13, 32, 23, 72, 5],⟨areaIndex (3,7,8),true,(60677/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(60677/500000)⟩, ⟨areaIndex (3,4,7),true,(16707/50000)⟩, ⟨areaIndex (2,4,7),true,(13087/100000)⟩,
   ⟨areaIndex (1,5,7),true,(20419/125000)⟩, ⟨areaIndex (1,4,7),true,(219579/1000000)⟩, ⟨areaIndex (0,1,7),true,(1293/10000)⟩,
   ⟨areaIndex (3,8,9),true,(7201/62500)⟩, ⟨areaIndex (2,4,8),false,(89457/200000)⟩, ⟨areaIndex (1,5,8),true,(164707/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(27169/200000)⟩, ⟨areaIndex (3,4,7),false,(596073/1000000)⟩, ⟨areaIndex (4,7,8),true,(24937/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[50, 66, 14, 80, 46, 15, 28],⟨areaIndex (0,5,7),true,(136819/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[50, 71, 74, 76, 72, 30, 68],⟨areaIndex (7,8,9),true,(24607/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[12, 13, 2, 77, 110, 109, 7],⟨areaIndex (0,1,8),true,(15441/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,3, true⟩,[51, 71, 9, 78, 64, 45],⟨areaIndex (1,3,8),false,(307337/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[52, 72, 10, 79, 95, 92, 29],⟨areaIndex (1,5,8),true,(19581/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,3, true⟩,[53, 73, 11, 80, 60, 88],⟨areaIndex (2,3,8),false,(294903/500000)⟩⟩,
   .regular ⟨.polynomial 28,[36, 17],⟨areaIndex (1,3,4),true,(355331/500000)⟩⟩, .regular ⟨.polynomial 29,[87, 18],⟨areaIndex (2,3,4),true,(349799/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 111, 98],⟨areaIndex (0,1,3),true,(3153/10000)⟩⟩, .regular ⟨.polynomial 31,[8, 107, 76],⟨areaIndex (0,5,9),true,(322819/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[71, 100, 14],⟨areaIndex (3,4,7),false,(557829/1000000)⟩⟩, .regular ⟨.polynomial 33,[27, 91, 11],⟨areaIndex (2,3,8),true,(161129/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(161129/500000)⟩, ⟨areaIndex (3,4,7),false,(557829/1000000)⟩, ⟨areaIndex (0,5,9),true,(322819/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(3153/10000)⟩, ⟨areaIndex (2,3,4),true,(349799/500000)⟩, ⟨areaIndex (1,3,4),true,(355331/500000)⟩,
   ⟨areaIndex (2,3,8),false,(294903/500000)⟩, ⟨areaIndex (1,5,8),true,(19581/100000)⟩, ⟨areaIndex (1,3,8),false,(307337/500000)⟩,
   ⟨areaIndex (0,1,8),true,(15441/100000)⟩, ⟨areaIndex (7,8,9),true,(24607/250000)⟩, ⟨areaIndex (0,5,7),true,(136819/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[14, 26, 41],⟨areaIndex (2,4,9),true,(15093/40000)⟩⟩, .regular ⟨.polynomial 35,[93, 27, 11],⟨areaIndex (2,8,9),true,(312067/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[89, 20, 82],⟨areaIndex (3,4,9),true,(9413/31250)⟩⟩, .regular ⟨.polynomial 2,[124, 8, 122, 59, 80],⟨areaIndex (1,2,4),true,(31881/250000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 99, 109, 8, 68],⟨areaIndex (1,2,3),true,(12573/125000)⟩⟩, .regular ⟨.polynomial 4,[0, 18, 107, 9, 78],⟨areaIndex (2,3,7),true,(56681/500000)⟩⟩,
   .regular ⟨.polynomial 37,[123, 95, 119, 10, 38],⟨areaIndex (0,3,4),true,(21771/50000)⟩⟩, .regular ⟨.polynomial 38,[12, 30, 23, 94, 8],⟨areaIndex (1,4,8),true,(40921/250000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 88, 7, 95, 68],⟨areaIndex (2,4,8),true,(148617/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 89, 7, 96, 28],⟨areaIndex (3,8,9),true,(131889/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 21, 99, 56, 104, 125, 43],⟨areaIndex (0,4,7),true,(48037/250000)⟩⟩, .regular ⟨.polynomial 10,[34, 6, 103, 16, 2, 113, 19],⟨areaIndex (2,4,7),true,(146331/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(146331/1000000)⟩, ⟨areaIndex (0,4,7),true,(48037/250000)⟩, ⟨areaIndex (3,8,9),true,(131889/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(148617/1000000)⟩, ⟨areaIndex (1,4,8),true,(40921/250000)⟩, ⟨areaIndex (0,3,4),true,(21771/50000)⟩,
   ⟨areaIndex (2,3,7),true,(56681/500000)⟩, ⟨areaIndex (1,2,3),true,(12573/125000)⟩, ⟨areaIndex (1,2,4),true,(31881/250000)⟩,
   ⟨areaIndex (3,4,9),true,(9413/31250)⟩, ⟨areaIndex (2,8,9),true,(312067/1000000)⟩, ⟨areaIndex (2,4,9),true,(15093/40000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 40,[9, 43, 11, 114, 107, 28, 79],⟨areaIndex (1,7,9),true,(50797/500000)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 44, 132, 7, 86],⟨areaIndex (0,2,7),true,(14767/125000)⟩⟩,
   .regular ⟨.polynomial 14,[103, 45, 114, 8, 117, 2, 87],⟨areaIndex (2,5,7),true,(30349/250000)⟩⟩, .regular ⟨.polynomial 41,[115, 130, 128, 117, 133, 28, 91],⟨areaIndex (3,5,7),true,(7051/40000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 39, 21, 108, 12, 28, 83],⟨areaIndex (1,7,8),true,(55023/500000)⟩⟩, .regular ⟨.polynomial 18,[21, 96, 106, 43, 111, 100, 50],⟨areaIndex (4,7,9),true,(158543/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[120, 1, 30],⟨areaIndex (1,3,8),true,(811/2500)⟩⟩, .regular ⟨.polynomial 22,[34, 6, 98],⟨areaIndex (1,5,9),true,(178973/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 112, 32],⟨areaIndex (2,3,8),true,(81929/250000)⟩⟩, .regular ⟨.polynomial 42,[9, 47, 3],⟨areaIndex (2,4,9),true,(425513/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[109, 12, 102],⟨areaIndex (3,4,9),true,(317889/1000000)⟩⟩, .regular ⟨.polynomial 25,[18],⟨areaIndex (1,2,5),true,(12573/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(12573/125000)⟩, ⟨areaIndex (3,4,9),true,(317889/1000000)⟩, ⟨areaIndex (2,4,9),true,(425513/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(81929/250000)⟩, ⟨areaIndex (1,5,9),true,(178973/500000)⟩, ⟨areaIndex (1,3,8),true,(811/2500)⟩,
   ⟨areaIndex (4,7,9),true,(158543/1000000)⟩, ⟨areaIndex (1,7,8),true,(55023/500000)⟩, ⟨areaIndex (3,5,7),true,(7051/40000)⟩,
   ⟨areaIndex (2,5,7),true,(30349/250000)⟩, ⟨areaIndex (0,2,7),true,(14767/125000)⟩, ⟨areaIndex (1,7,9),true,(50797/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[28],⟨areaIndex (2,4,5),false,(150201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[100, 7, 135, 14, 146, 21, 130],⟨areaIndex (1,2,7),true,(96671/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[99, 39, 42, 128, 131, 121, 4],⟨areaIndex (2,7,9),true,(128527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[96, 9, 14, 43, 145, 140, 29],⟨areaIndex (0,5,7),true,(2359/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[96, 107, 15, 43, 9, 113, 18],⟨areaIndex (3,7,8),true,(6377/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[97, 108, 16, 44, 21, 111, 109],⟨areaIndex (4,7,8),true,(50573/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[97, 117, 21, 9, 25, 103],⟨areaIndex (1,3,8),false,(303257/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[98, 118, 22, 10, 98],⟨areaIndex (2,4,8),false,(411663/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,3,9, true⟩,[99, 119, 23, 11, 127, 9],⟨areaIndex (3,8,9),true,(67773/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[39, 4, 125, 27, 154, 36, 42],⟨areaIndex (0,1,7),true,(27971/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[40, 5, 126, 28, 30, 39, 26],⟨areaIndex (1,4,7),true,(113211/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[41, 6, 127, 29, 11, 138, 42],⟨areaIndex (1,5,7),true,(172057/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(172057/1000000)⟩, ⟨areaIndex (1,4,7),true,(113211/500000)⟩, ⟨areaIndex (0,1,7),true,(27971/200000)⟩,
   ⟨areaIndex (3,8,9),true,(67773/500000)⟩, ⟨areaIndex (2,4,8),false,(411663/1000000)⟩, ⟨areaIndex (1,3,8),false,(303257/500000)⟩,
   ⟨areaIndex (4,7,8),true,(50573/500000)⟩, ⟨areaIndex (3,7,8),true,(6377/50000)⟩, ⟨areaIndex (0,5,7),true,(2359/15625)⟩,
   ⟨areaIndex (2,7,9),true,(128527/1000000)⟩, ⟨areaIndex (1,2,7),true,(96671/1000000)⟩, ⟨areaIndex (2,4,5),false,(150201/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[99, 115, 9, 21, 40, 125, 13],⟨areaIndex (3,4,7),true,(338291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[100, 116, 10, 22, 16, 122, 4],⟨areaIndex (3,7,8),true,(12951/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[99, 120, 123, 125, 121, 20, 117],⟨areaIndex (7,8,9),true,(51921/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[40, 9, 1, 126, 42, 158, 5],⟨areaIndex (0,1,8),true,(6599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[100, 120, 7, 127, 143, 140, 20],⟨areaIndex (1,5,8),true,(203637/1000000)⟩⟩, .regular ⟨.polynomial 28,[24, 11],⟨areaIndex (1,3,4),true,(359021/500000)⟩⟩,
   .regular ⟨.polynomial 29,[134, 12],⟨areaIndex (2,3,4),true,(175249/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 158, 145],⟨areaIndex (0,1,3),true,(65171/200000)⟩⟩,
   .regular ⟨.polynomial 31,[16, 154, 123],⟨areaIndex (0,5,9),true,(21061/62500)⟩⟩, .regular ⟨.polynomial 32,[118, 147, 10],⟨areaIndex (3,4,7),false,(275493/500000)⟩⟩,
   .regular ⟨.polynomial 43,[148, 10, 30],⟨areaIndex (1,3,5),true,(110333/250000)⟩⟩, .regular ⟨.polynomial 33,[41, 139, 9],⟨areaIndex (2,3,8),true,(5248/15625)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(5248/15625)⟩, ⟨areaIndex (1,3,5),true,(110333/250000)⟩, ⟨areaIndex (3,4,7),false,(275493/500000)⟩,
   ⟨areaIndex (0,5,9),true,(21061/62500)⟩, ⟨areaIndex (0,1,3),true,(65171/200000)⟩, ⟨areaIndex (2,3,4),true,(175249/250000)⟩,
   ⟨areaIndex (1,3,4),true,(359021/500000)⟩, ⟨areaIndex (1,5,8),true,(203637/1000000)⟩, ⟨areaIndex (0,1,8),true,(6599/40000)⟩,
   ⟨areaIndex (7,8,9),true,(51921/500000)⟩, ⟨areaIndex (3,7,8),true,(12951/100000)⟩, ⟨areaIndex (3,4,7),true,(338291/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[36, 21, 30],⟨areaIndex (2,4,9),true,(433401/1000000)⟩⟩, .regular ⟨.polynomial 35,[141, 22, 10],⟨areaIndex (2,8,9),true,(325369/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[137, 17, 130],⟨areaIndex (3,4,9),true,(160773/500000)⟩⟩, .regular ⟨.polynomial 2,[172, 9, 170, 46, 128],⟨areaIndex (1,2,4),true,(64413/500000)⟩⟩,
   .regular ⟨.polynomial 3,[0, 147, 157, 9, 116],⟨areaIndex (1,2,3),true,(6307/62500)⟩⟩, .regular ⟨.polynomial 4,[0, 16, 155, 10, 126],⟨areaIndex (2,3,7),true,(114119/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[171, 143, 167, 11, 29],⟨areaIndex (0,3,4),true,(443967/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 25, 20, 142, 9],⟨areaIndex (1,4,8),true,(17003/100000)⟩⟩,
   .regular ⟨.polynomial 7,[13, 136, 7, 143, 116],⟨areaIndex (2,4,8),true,(39137/250000)⟩⟩, .regular ⟨.polynomial 9,[9, 137, 7, 144, 25],⟨areaIndex (3,8,9),true,(74691/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 30, 147, 44, 152, 173, 91],⟨areaIndex (0,4,7),true,(107061/500000)⟩⟩, .regular ⟨.polynomial 10,[29, 6, 151, 17, 2, 161, 28],⟨areaIndex (2,4,7),true,(75467/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(75467/500000)⟩, ⟨areaIndex (0,4,7),true,(107061/500000)⟩, ⟨areaIndex (3,8,9),true,(74691/500000)⟩,
   ⟨areaIndex (2,4,8),true,(39137/250000)⟩, ⟨areaIndex (1,4,8),true,(17003/100000)⟩, ⟨areaIndex (0,3,4),true,(443967/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(114119/1000000)⟩, ⟨areaIndex (1,2,3),true,(6307/62500)⟩, ⟨areaIndex (1,2,4),true,(64413/500000)⟩,
   ⟨areaIndex (3,4,9),true,(160773/500000)⟩, ⟨areaIndex (2,8,9),true,(325369/1000000)⟩, ⟨areaIndex (2,4,9),true,(433401/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 40,[9, 34, 11, 162, 155, 25, 127],⟨areaIndex (1,7,9),true,(13883/125000)⟩⟩, .regular ⟨.polynomial 13,[17, 1, 6, 35, 180, 7, 134],⟨areaIndex (0,2,7),true,(30701/250000)⟩⟩,
   .regular ⟨.polynomial 14,[151, 36, 162, 8, 15, 2, 135],⟨areaIndex (2,5,7),true,(124507/1000000)⟩⟩, .regular ⟨.polynomial 41,[163, 178, 176, 165, 181, 26, 139],⟨areaIndex (3,5,7),true,(177589/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[11, 34, 22, 156, 12, 26, 131],⟨areaIndex (1,7,8),true,(112531/1000000)⟩⟩, .regular ⟨.polynomial 18,[22, 144, 154, 38, 159, 148, 98],⟨areaIndex (4,7,9),true,(6471/40000)⟩⟩,
   .regular ⟨.polynomial 44,[168, 30, 2],⟨areaIndex (1,3,5),true,(221323/500000)⟩⟩, .regular ⟨.polynomial 21,[169, 2, 29],⟨areaIndex (1,3,8),true,(335041/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[32, 7, 147],⟨areaIndex (1,5,9),true,(376121/1000000)⟩⟩, .regular ⟨.polynomial 45,[136, 12, 156],⟨areaIndex (2,3,8),false,(582831/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[16, 162, 32],⟨areaIndex (2,3,8),true,(336629/1000000)⟩⟩, .regular ⟨.polynomial 42,[11, 44, 5],⟨areaIndex (2,4,9),true,(110309/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(110309/250000)⟩, ⟨areaIndex (2,3,8),true,(336629/1000000)⟩, ⟨areaIndex (2,3,8),false,(582831/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(376121/1000000)⟩, ⟨areaIndex (1,3,8),true,(335041/1000000)⟩, ⟨areaIndex (1,3,5),true,(221323/500000)⟩,
   ⟨areaIndex (4,7,9),true,(6471/40000)⟩, ⟨areaIndex (1,7,8),true,(112531/1000000)⟩, ⟨areaIndex (3,5,7),true,(177589/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(124507/1000000)⟩, ⟨areaIndex (0,2,7),true,(30701/250000)⟩, ⟨areaIndex (1,7,9),true,(13883/125000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 24,[159, 14, 152],⟨areaIndex (3,4,9),true,(167691/500000)⟩⟩, .regular ⟨.polynomial 25,[20],⟨areaIndex (1,2,5),true,(6307/62500)⟩⟩,
   .regular ⟨.polynomial 27,[31],⟨areaIndex (2,4,5),false,(74751/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[150, 9, 185, 16, 196, 23, 180],⟨areaIndex (1,2,7),true,(9681/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[149, 39, 41, 178, 181, 171, 4],⟨areaIndex (2,7,9),true,(130207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[146, 11, 16, 42, 195, 190, 32],⟨areaIndex (0,5,7),true,(78233/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[146, 157, 17, 42, 36, 167, 5],⟨areaIndex (3,4,7),true,(341619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[147, 158, 18, 43, 11, 164, 21],⟨areaIndex (3,7,8),true,(26583/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[148, 159, 19, 44, 24, 162, 160],⟨areaIndex (4,7,8),true,(101877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[148, 168, 24, 10, 28, 154],⟨areaIndex (1,3,8),false,(74773/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[149, 169, 25, 11, 149],⟨areaIndex (2,4,8),false,(1611/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 175, 29, 204, 39, 43],⟨areaIndex (0,1,7),true,(18031/125000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(18031/125000)⟩, ⟨areaIndex (2,4,8),false,(1611/4000)⟩, ⟨areaIndex (1,3,8),false,(74773/125000)⟩,
   ⟨areaIndex (4,7,8),true,(101877/1000000)⟩, ⟨areaIndex (3,7,8),true,(26583/200000)⟩, ⟨areaIndex (3,4,7),true,(341619/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(78233/500000)⟩, ⟨areaIndex (2,7,9),true,(130207/1000000)⟩, ⟨areaIndex (1,2,7),true,(9681/100000)⟩,
   ⟨areaIndex (2,4,5),false,(74751/250000)⟩, ⟨areaIndex (1,2,5),true,(6307/62500)⟩, ⟨areaIndex (3,4,9),true,(167691/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 176, 30, 32, 42, 28],⟨areaIndex (1,4,7),true,(3608/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 177, 31, 11, 18, 44],⟨areaIndex (1,5,7),true,(87777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[149, 165, 9, 23, 15, 171, 28],⟨areaIndex (3,7,8),true,(6657/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[148, 169, 172, 174, 170, 21, 166],⟨areaIndex (7,8,9),true,(13047/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[42, 7, 1, 175, 44, 207, 4],⟨areaIndex (0,1,8),true,(84177/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[149, 169, 31, 176, 22, 189, 20],⟨areaIndex (1,5,8),true,(41363/200000)⟩⟩,
   .regular ⟨.polynomial 28,[25, 9],⟨areaIndex (1,3,4),true,(360629/500000)⟩⟩, .regular ⟨.polynomial 29,[183, 10],⟨areaIndex (2,3,4),true,(701727/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 207, 194],⟨areaIndex (0,1,3),true,(41281/125000)⟩⟩, .regular ⟨.polynomial 31,[15, 203, 172],⟨areaIndex (0,5,9),true,(171233/500000)⟩⟩,
   .regular ⟨.polynomial 32,[167, 196, 9],⟨areaIndex (3,4,7),false,(8539/15625)⟩⟩, .regular ⟨.polynomial 33,[41, 187, 8],⟨areaIndex (2,3,8),true,(340259/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(340259/1000000)⟩, ⟨areaIndex (3,4,7),false,(8539/15625)⟩, ⟨areaIndex (0,5,9),true,(171233/500000)⟩,
   ⟨areaIndex (0,1,3),true,(41281/125000)⟩, ⟨areaIndex (2,3,4),true,(701727/1000000)⟩, ⟨areaIndex (1,3,4),true,(360629/500000)⟩,
   ⟨areaIndex (1,5,8),true,(41363/200000)⟩, ⟨areaIndex (0,1,8),true,(84177/500000)⟩, ⟨areaIndex (7,8,9),true,(13047/125000)⟩,
   ⟨areaIndex (3,7,8),true,(6657/50000)⟩, ⟨areaIndex (1,5,7),true,(87777/500000)⟩, ⟨areaIndex (1,4,7),true,(3608/15625)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 34,[36, 19, 30],⟨areaIndex (2,4,9),true,(110729/250000)⟩⟩, .regular ⟨.polynomial 35,[189, 20, 9],⟨areaIndex (2,8,9),true,(327583/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[219, 7, 217, 45, 175],⟨areaIndex (1,2,4),true,(64689/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 199, 217, 8, 171],⟨areaIndex (0,1,4),true,(130319/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 195, 205, 8, 164],⟨areaIndex (1,2,3),true,(25267/250000)⟩⟩, .regular ⟨.polynomial 4,[0, 22, 203, 9, 174],⟨areaIndex (2,3,7),true,(28661/250000)⟩⟩,
   .regular ⟨.polynomial 37,[219, 191, 215, 10, 27],⟨areaIndex (0,3,4),true,(44627/100000)⟩⟩, .regular ⟨.polynomial 38,[12, 22, 18, 190, 8],⟨areaIndex (1,4,8),true,(173751/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 184, 7, 191, 164],⟨areaIndex (2,4,8),true,(78981/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 185, 7, 192, 22],⟨areaIndex (3,8,9),true,(154213/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 28, 195, 44, 200, 221, 139],⟨areaIndex (0,4,7),true,(8857/40000)⟩⟩, .regular ⟨.polynomial 10,[26, 6, 199, 16, 2, 209, 25],⟨areaIndex (2,4,7),true,(30781/200000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(30781/200000)⟩, ⟨areaIndex (0,4,7),true,(8857/40000)⟩, ⟨areaIndex (3,8,9),true,(154213/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(78981/500000)⟩, ⟨areaIndex (1,4,8),true,(173751/1000000)⟩, ⟨areaIndex (0,3,4),true,(44627/100000)⟩,
   ⟨areaIndex (2,3,7),true,(28661/250000)⟩, ⟨areaIndex (1,2,3),true,(25267/250000)⟩, ⟨areaIndex (0,1,4),true,(130319/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(64689/500000)⟩, ⟨areaIndex (2,8,9),true,(327583/1000000)⟩, ⟨areaIndex (2,4,9),true,(110729/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 40,[35, 32, 11, 210, 203, 23, 175],⟨areaIndex (1,7,9),true,(28573/250000)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 33, 9, 7, 182],⟨areaIndex (0,2,7),true,(62597/500000)⟩⟩,
   .regular ⟨.polynomial 41,[210, 225, 223, 212, 228, 31, 186],⟨areaIndex (3,5,7),true,(178643/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 30, 20, 203, 12, 24, 178],⟨areaIndex (1,7,8),true,(7103/62500)⟩⟩,
   .regular ⟨.polynomial 18,[20, 191, 201, 35, 206, 195, 145],⟨areaIndex (4,7,9),true,(4063/25000)⟩⟩, .regular ⟨.polynomial 44,[215, 27, 2],⟨areaIndex (1,3,5),true,(447197/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[216, 2, 27],⟨areaIndex (1,3,8),true,(84947/250000)⟩⟩, .regular ⟨.polynomial 22,[29, 6, 194],⟨areaIndex (1,5,9),true,(191423/500000)⟩⟩,
   .regular ⟨.polynomial 45,[183, 11, 203],⟨areaIndex (2,3,8),false,(581417/1000000)⟩⟩, .regular ⟨.polynomial 23,[15, 209, 30],⟨areaIndex (2,3,8),true,(21299/62500)⟩⟩,
   .regular ⟨.polynomial 42,[10, 41, 5],⟨areaIndex (2,4,9),true,(55829/125000)⟩⟩, .regular ⟨.polynomial 24,[206, 13, 199],⟨areaIndex (3,4,9),true,(340213/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(340213/1000000)⟩, ⟨areaIndex (2,4,9),true,(55829/125000)⟩, ⟨areaIndex (2,3,8),true,(21299/62500)⟩,
   ⟨areaIndex (2,3,8),false,(581417/1000000)⟩, ⟨areaIndex (1,5,9),true,(191423/500000)⟩, ⟨areaIndex (1,3,8),true,(84947/250000)⟩,
   ⟨areaIndex (1,3,5),true,(447197/1000000)⟩, ⟨areaIndex (4,7,9),true,(4063/25000)⟩, ⟨areaIndex (1,7,8),true,(7103/62500)⟩,
   ⟨areaIndex (3,5,7),true,(178643/1000000)⟩, ⟨areaIndex (0,2,7),true,(62597/500000)⟩, ⟨areaIndex (1,7,9),true,(28573/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(25267/250000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(298273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[197, 9, 232, 15, 243, 23, 227],⟨areaIndex (1,2,7),true,(24217/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[196, 44, 38, 225, 228, 218, 4],⟨areaIndex (2,7,9),true,(4087/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[193, 11, 15, 39, 242, 237, 30],⟨areaIndex (0,5,7),true,(159181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[193, 204, 16, 39, 34, 214, 5],⟨areaIndex (3,4,7),true,(68657/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[194, 205, 17, 40, 11, 211, 20],⟨areaIndex (3,7,8),true,(67379/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[195, 206, 18, 41, 23, 209, 207],⟨areaIndex (4,7,8),true,(51153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[195, 215, 23, 10, 27, 201],⟨areaIndex (1,3,8),false,(37293/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[196, 216, 24, 11, 196],⟨areaIndex (2,4,8),false,(79719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 222, 28, 251, 37, 41],⟨areaIndex (0,1,7),true,(145807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 223, 29, 32, 40, 27],⟨areaIndex (1,4,7),true,(232801/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(232801/1000000)⟩, ⟨areaIndex (0,1,7),true,(145807/1000000)⟩, ⟨areaIndex (2,4,8),false,(79719/200000)⟩,
   ⟨areaIndex (1,3,8),false,(37293/62500)⟩, ⟨areaIndex (4,7,8),true,(51153/500000)⟩, ⟨areaIndex (3,7,8),true,(67379/500000)⟩,
   ⟨areaIndex (3,4,7),true,(68657/200000)⟩, ⟨areaIndex (0,5,7),true,(159181/1000000)⟩, ⟨areaIndex (2,7,9),true,(4087/31250)⟩,
   ⟨areaIndex (1,2,7),true,(24217/250000)⟩, ⟨areaIndex (2,4,5),false,(298273/1000000)⟩, ⟨areaIndex (1,2,5),true,(25267/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 224, 30, 11, 18, 42],⟨areaIndex (1,5,7),true,(177283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[194, 215, 218, 220, 216, 20, 212],⟨areaIndex (7,8,9),true,(209/2000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 6, 7, 221, 41, 34, 3],⟨areaIndex (0,1,8),true,(85191/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[195, 215, 29, 222, 21, 235, 19],⟨areaIndex (1,5,8),true,(208371/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 8],⟨areaIndex (1,3,4),true,(180701/250000)⟩⟩, .regular ⟨.polynomial 29,[229, 9],⟨areaIndex (2,3,4),true,(175539/250000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 253, 240],⟨areaIndex (0,1,3),true,(331807/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 249, 218],⟨areaIndex (0,5,9),true,(345181/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[213, 242, 8],⟨areaIndex (3,4,7),false,(544607/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 233, 14],⟨areaIndex (2,3,8),true,(171201/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 29],⟨areaIndex (2,4,9),true,(447209/1000000)⟩⟩, .regular ⟨.polynomial 35,[235, 19, 9],⟨areaIndex (2,8,9),true,(82071/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(82071/250000)⟩, ⟨areaIndex (2,4,9),true,(447209/1000000)⟩, ⟨areaIndex (2,3,8),true,(171201/500000)⟩,
   ⟨areaIndex (3,4,7),false,(544607/1000000)⟩, ⟨areaIndex (0,5,9),true,(345181/1000000)⟩, ⟨areaIndex (0,1,3),true,(331807/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(175539/250000)⟩, ⟨areaIndex (1,3,4),true,(180701/250000)⟩, ⟨areaIndex (1,5,8),true,(208371/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(85191/500000)⟩, ⟨areaIndex (7,8,9),true,(209/2000)⟩, ⟨areaIndex (1,5,7),true,(177283/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 2,[265, 7, 44, 43, 221],⟨areaIndex (1,2,4),true,(129761/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 245, 263, 8, 217],⟨areaIndex (0,1,4),true,(130729/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 241, 251, 8, 210],⟨areaIndex (1,2,3),true,(101167/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 21, 249, 9, 220],⟨areaIndex (2,3,7),true,(57461/500000)⟩⟩,
   .regular ⟨.polynomial 37,[265, 237, 261, 10, 26],⟨areaIndex (0,3,4),true,(223749/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 21, 17, 236, 8],⟨areaIndex (1,4,8),true,(35107/200000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 230, 7, 237, 210],⟨areaIndex (2,4,8),true,(79307/500000)⟩⟩, .regular ⟨.polynomial 9,[9, 231, 7, 238, 21],⟨areaIndex (3,8,9),true,(39121/250000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 241, 42, 246, 267, 185],⟨areaIndex (0,4,7),true,(225087/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 6, 245, 16, 2, 255, 24],⟨areaIndex (2,4,7),true,(154723/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 31, 11, 256, 249, 22, 221],⟨areaIndex (1,7,9),true,(7223/62500)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 32, 9, 7, 228],⟨areaIndex (0,2,7),true,(31511/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(31511/250000)⟩, ⟨areaIndex (1,7,9),true,(7223/62500)⟩, ⟨areaIndex (2,4,7),true,(154723/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(225087/1000000)⟩, ⟨areaIndex (3,8,9),true,(39121/250000)⟩, ⟨areaIndex (2,4,8),true,(79307/500000)⟩,
   ⟨areaIndex (1,4,8),true,(35107/200000)⟩, ⟨areaIndex (0,3,4),true,(223749/500000)⟩, ⟨areaIndex (2,3,7),true,(57461/500000)⟩,
   ⟨areaIndex (1,2,3),true,(101167/1000000)⟩, ⟨areaIndex (0,1,4),true,(130729/1000000)⟩, ⟨areaIndex (1,2,4),true,(129761/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[256, 271, 269, 258, 274, 30, 232],⟨areaIndex (3,5,7),true,(17917/100000)⟩⟩, .regular ⟨.polynomial 17,[10, 29, 20, 249, 12, 30, 224],⟨areaIndex (1,7,8),true,(114199/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 237, 247, 34, 252, 241, 191],⟨areaIndex (4,7,9),true,(81399/500000)⟩⟩, .regular ⟨.polynomial 44,[261, 26, 2],⟨areaIndex (1,3,5),true,(449453/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[262, 2, 33],⟨areaIndex (1,3,8),true,(341957/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 6, 240],⟨areaIndex (1,5,9),true,(385851/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[229, 11, 249],⟨areaIndex (2,3,8),false,(116153/200000)⟩⟩, .regular ⟨.polynomial 23,[15, 255, 36],⟨areaIndex (2,3,8),true,(8567/25000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 40, 5],⟨areaIndex (2,4,9),true,(89661/200000)⟩⟩, .regular ⟨.polynomial 24,[252, 13, 245],⟨areaIndex (3,4,9),true,(85621/250000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(101167/1000000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(74461/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(74461/250000)⟩, ⟨areaIndex (1,2,5),true,(101167/1000000)⟩, ⟨areaIndex (3,4,9),true,(85621/250000)⟩,
   ⟨areaIndex (2,4,9),true,(89661/200000)⟩, ⟨areaIndex (2,3,8),true,(8567/25000)⟩, ⟨areaIndex (2,3,8),false,(116153/200000)⟩,
   ⟨areaIndex (1,5,9),true,(385851/1000000)⟩, ⟨areaIndex (1,3,8),true,(341957/1000000)⟩, ⟨areaIndex (1,3,5),true,(449453/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(81399/500000)⟩, ⟨areaIndex (1,7,8),true,(114199/1000000)⟩, ⟨areaIndex (3,5,7),true,(17917/100000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[243, 9, 278, 15, 289, 23, 273],⟨areaIndex (1,2,7),true,(96909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[242, 43, 37, 271, 274, 264, 4],⟨areaIndex (2,7,9),true,(130963/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[239, 11, 15, 38, 288, 283, 30],⟨areaIndex (0,5,7),true,(2507/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[239, 250, 16, 38, 34, 260, 5],⟨areaIndex (3,4,7),true,(344093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[240, 251, 17, 39, 11, 257, 20],⟨areaIndex (3,7,8),true,(67819/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[241, 252, 18, 40, 23, 255, 253],⟨areaIndex (4,7,8),true,(102511/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[241, 261, 23, 10, 27, 247],⟨areaIndex (1,3,8),false,(148999/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[242, 262, 24, 11, 242],⟨areaIndex (2,4,8),false,(396699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 268, 28, 297, 37, 41],⟨areaIndex (0,1,7),true,(146553/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 269, 29, 32, 40, 27],⟨areaIndex (1,4,7),true,(29223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 270, 30, 11, 18, 42],⟨areaIndex (1,5,7),true,(22269/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[240, 261, 264, 266, 262, 20, 258],⟨areaIndex (7,8,9),true,(52273/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(52273/500000)⟩, ⟨areaIndex (1,5,7),true,(22269/125000)⟩, ⟨areaIndex (1,4,7),true,(29223/125000)⟩,
   ⟨areaIndex (0,1,7),true,(146553/1000000)⟩, ⟨areaIndex (2,4,8),false,(396699/1000000)⟩, ⟨areaIndex (1,3,8),false,(148999/250000)⟩,
   ⟨areaIndex (4,7,8),true,(102511/1000000)⟩, ⟨areaIndex (3,7,8),true,(67819/500000)⟩, ⟨areaIndex (3,4,7),true,(344093/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(2507/15625)⟩, ⟨areaIndex (2,7,9),true,(130963/1000000)⟩, ⟨areaIndex (1,2,7),true,(96909/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 6, 7, 267, 41, 34, 3],⟨areaIndex (0,1,8),true,(171279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[241, 261, 29, 268, 21, 281, 19],⟨areaIndex (1,5,8),true,(209097/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 8],⟨areaIndex (1,3,4),true,(18089/25000)⟩⟩, .regular ⟨.polynomial 29,[275, 9],⟨areaIndex (2,3,4),true,(702361/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 299, 286],⟨areaIndex (0,1,3),true,(332553/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 295, 264],⟨areaIndex (0,5,9),true,(21653/62500)⟩⟩,
   .regular ⟨.polynomial 32,[259, 288, 8],⟨areaIndex (3,4,7),false,(67953/125000)⟩⟩, .regular ⟨.polynomial 33,[39, 279, 14],⟨areaIndex (2,3,8),true,(8589/25000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 29],⟨areaIndex (2,4,9),true,(112121/250000)⟩⟩, .regular ⟨.polynomial 35,[281, 19, 9],⟨areaIndex (2,8,9),true,(328509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[311, 7, 44, 43, 267],⟨areaIndex (1,2,4),true,(64981/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 291, 309, 8, 263],⟨areaIndex (0,1,4),true,(130927/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(130927/1000000)⟩, ⟨areaIndex (1,2,4),true,(64981/500000)⟩, ⟨areaIndex (2,8,9),true,(328509/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(112121/250000)⟩, ⟨areaIndex (2,3,8),true,(8589/25000)⟩, ⟨areaIndex (3,4,7),false,(67953/125000)⟩,
   ⟨areaIndex (0,5,9),true,(21653/62500)⟩, ⟨areaIndex (0,1,3),true,(332553/1000000)⟩, ⟨areaIndex (2,3,4),true,(702361/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(18089/25000)⟩, ⟨areaIndex (1,5,8),true,(209097/1000000)⟩, ⟨areaIndex (0,1,8),true,(171279/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 3,[1, 287, 297, 8, 256],⟨areaIndex (1,2,3),true,(3163/31250)⟩⟩, .regular ⟨.polynomial 4,[0, 21, 295, 9, 266],⟨areaIndex (2,3,7),true,(115057/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[311, 283, 307, 10, 26],⟨areaIndex (0,3,4),true,(224103/500000)⟩⟩, .regular ⟨.polynomial 38,[12, 21, 17, 282, 8],⟨areaIndex (1,4,8),true,(35287/200000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 22, 42, 283, 9],⟨areaIndex (2,4,8),true,(158913/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 277, 7, 284, 21],⟨areaIndex (3,8,9),true,(39389/250000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 287, 42, 292, 313, 231],⟨areaIndex (0,4,7),true,(45339/200000)⟩⟩, .regular ⟨.polynomial 10,[25, 6, 291, 16, 2, 301, 24],⟨areaIndex (2,4,7),true,(155111/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 31, 11, 302, 295, 22, 267],⟨areaIndex (1,7,9),true,(116101/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 32, 9, 7, 274],⟨areaIndex (0,2,7),true,(126471/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[302, 317, 315, 304, 320, 30, 278],⟨areaIndex (3,5,7),true,(89713/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 29, 20, 295, 12, 30, 270],⟨areaIndex (1,7,8),true,(28621/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28621/250000)⟩, ⟨areaIndex (3,5,7),true,(89713/500000)⟩, ⟨areaIndex (0,2,7),true,(126471/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(116101/1000000)⟩, ⟨areaIndex (2,4,7),true,(155111/1000000)⟩, ⟨areaIndex (0,4,7),true,(45339/200000)⟩,
   ⟨areaIndex (3,8,9),true,(39389/250000)⟩, ⟨areaIndex (2,4,8),true,(158913/1000000)⟩, ⟨areaIndex (1,4,8),true,(35287/200000)⟩,
   ⟨areaIndex (0,3,4),true,(224103/500000)⟩, ⟨areaIndex (2,3,7),true,(115057/1000000)⟩, ⟨areaIndex (1,2,3),true,(3163/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 18,[20, 283, 293, 34, 298, 287, 237],⟨areaIndex (4,7,9),true,(81447/500000)⟩⟩, .regular ⟨.polynomial 44,[307, 26, 2],⟨areaIndex (1,3,5),true,(225289/500000)⟩⟩,
   .regular ⟨.polynomial 21,[308, 2, 33],⟨areaIndex (1,3,8),true,(171561/500000)⟩⟩, .regular ⟨.polynomial 22,[28, 6, 286],⟨areaIndex (1,5,9),true,(387253/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[275, 11, 295],⟨areaIndex (2,3,8),false,(290233/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 301, 36],⟨areaIndex (2,3,8),true,(68739/200000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 40, 5],⟨areaIndex (2,4,9),true,(56121/125000)⟩⟩, .regular ⟨.polynomial 24,[298, 13, 291],⟨areaIndex (3,4,9),true,(85889/250000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(3163/31250)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(297639/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[289, 9, 324, 15, 335, 23, 319],⟨areaIndex (1,2,7),true,(9693/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[288, 43, 37, 317, 320, 310, 4],⟨areaIndex (2,7,9),true,(131033/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(131033/1000000)⟩, ⟨areaIndex (1,2,7),true,(9693/100000)⟩, ⟨areaIndex (2,4,5),false,(297639/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(3163/31250)⟩, ⟨areaIndex (3,4,9),true,(85889/250000)⟩, ⟨areaIndex (2,4,9),true,(56121/125000)⟩,
   ⟨areaIndex (2,3,8),true,(68739/200000)⟩, ⟨areaIndex (2,3,8),false,(290233/500000)⟩, ⟨areaIndex (1,5,9),true,(387253/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(171561/500000)⟩, ⟨areaIndex (1,3,5),true,(225289/500000)⟩, ⟨areaIndex (4,7,9),true,(81447/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[285, 11, 15, 38, 334, 329, 30],⟨areaIndex (0,5,7),true,(161073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[285, 296, 16, 38, 34, 306, 5],⟨areaIndex (3,4,7),true,(68897/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[286, 297, 17, 39, 11, 303, 20],⟨areaIndex (3,7,8),true,(136077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[287, 298, 18, 40, 23, 301, 299],⟨areaIndex (4,7,8),true,(20523/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[287, 307, 23, 10, 27, 293],⟨areaIndex (1,3,8),false,(595677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[288, 308, 24, 11, 288],⟨areaIndex (2,4,8),false,(98921/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 314, 28, 343, 37, 41],⟨areaIndex (0,1,7),true,(9181/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 315, 29, 32, 40, 27],⟨areaIndex (1,4,7),true,(234277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 316, 30, 11, 18, 42],⟨areaIndex (1,5,7),true,(178573/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[286, 307, 310, 312, 308, 20, 304],⟨areaIndex (7,8,9),true,(104561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 6, 7, 313, 41, 34, 3],⟨areaIndex (0,1,8),true,(85859/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[287, 307, 29, 314, 21, 327, 19],⟨areaIndex (1,5,8),true,(104723/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(104723/500000)⟩, ⟨areaIndex (0,1,8),true,(85859/500000)⟩, ⟨areaIndex (7,8,9),true,(104561/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(178573/1000000)⟩, ⟨areaIndex (1,4,7),true,(234277/1000000)⟩, ⟨areaIndex (0,1,7),true,(9181/62500)⟩,
   ⟨areaIndex (2,4,8),false,(98921/250000)⟩, ⟨areaIndex (1,3,8),false,(595677/1000000)⟩, ⟨areaIndex (4,7,8),true,(20523/200000)⟩,
   ⟨areaIndex (3,7,8),true,(136077/1000000)⟩, ⟨areaIndex (3,4,7),true,(68897/200000)⟩, ⟨areaIndex (0,5,7),true,(161073/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[24, 8],⟨areaIndex (1,3,4),true,(723949/1000000)⟩⟩, .regular ⟨.polynomial 29,[321, 9],⟨areaIndex (2,3,4),true,(140493/200000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 345, 332],⟨areaIndex (0,1,3),true,(10403/31250)⟩⟩, .regular ⟨.polynomial 31,[14, 341, 310],⟨areaIndex (0,5,9),true,(347073/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[305, 334, 8],⟨areaIndex (3,4,7),false,(543131/1000000)⟩⟩, .regular ⟨.polynomial 33,[39, 325, 14],⟨areaIndex (2,3,8),true,(172067/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 29],⟨areaIndex (2,4,9),true,(224519/500000)⟩⟩, .regular ⟨.polynomial 35,[327, 19, 9],⟨areaIndex (2,8,9),true,(164297/500000)⟩⟩,
   .regular ⟨.polynomial 2,[357, 7, 44, 43, 313],⟨areaIndex (1,2,4),true,(130063/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 337, 355, 8, 309],⟨areaIndex (0,1,4),true,(131023/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 333, 343, 8, 302],⟨areaIndex (1,2,3),true,(101241/1000000)⟩⟩, .regular ⟨.polynomial 4,[0, 21, 341, 9, 312],⟨areaIndex (2,3,7),true,(28781/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(28781/250000)⟩, ⟨areaIndex (1,2,3),true,(101241/1000000)⟩, ⟨areaIndex (0,1,4),true,(131023/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(130063/1000000)⟩, ⟨areaIndex (2,8,9),true,(164297/500000)⟩, ⟨areaIndex (2,4,9),true,(224519/500000)⟩,
   ⟨areaIndex (2,3,8),true,(172067/500000)⟩, ⟨areaIndex (3,4,7),false,(543131/1000000)⟩, ⟨areaIndex (0,5,9),true,(347073/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(10403/31250)⟩, ⟨areaIndex (2,3,4),true,(140493/200000)⟩, ⟨areaIndex (1,3,4),true,(723949/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 37,[357, 329, 353, 10, 26],⟨areaIndex (0,3,4),true,(112137/250000)⟩⟩, .regular ⟨.polynomial 38,[12, 21, 17, 328, 8],⟨areaIndex (1,4,8),true,(44223/250000)⟩⟩,
   .regular ⟨.polynomial 47,[12, 22, 42, 329, 9],⟨areaIndex (2,4,8),true,(159277/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 323, 7, 330, 21],⟨areaIndex (3,8,9),true,(31623/200000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 333, 42, 338, 359, 277],⟨areaIndex (0,4,7),true,(56873/250000)⟩⟩, .regular ⟨.polynomial 10,[25, 6, 337, 16, 2, 347, 24],⟨areaIndex (2,4,7),true,(155333/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 31, 11, 348, 341, 22, 313],⟨areaIndex (1,7,9),true,(1818/15625)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 32, 9, 7, 320],⟨areaIndex (0,2,7),true,(126689/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[348, 363, 361, 350, 366, 30, 324],⟨areaIndex (3,5,7),true,(3591/20000)⟩⟩, .regular ⟨.polynomial 17,[10, 29, 20, 341, 12, 30, 316],⟨areaIndex (1,7,8),true,(28657/250000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 329, 339, 34, 344, 333, 283],⟨areaIndex (4,7,9),true,(32587/200000)⟩⟩, .regular ⟨.polynomial 44,[353, 26, 2],⟨areaIndex (1,3,5),true,(451123/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(451123/1000000)⟩, ⟨areaIndex (4,7,9),true,(32587/200000)⟩, ⟨areaIndex (1,7,8),true,(28657/250000)⟩,
   ⟨areaIndex (3,5,7),true,(3591/20000)⟩, ⟨areaIndex (0,2,7),true,(126689/1000000)⟩, ⟨areaIndex (1,7,9),true,(1818/15625)⟩,
   ⟨areaIndex (2,4,7),true,(155333/1000000)⟩, ⟨areaIndex (0,4,7),true,(56873/250000)⟩, ⟨areaIndex (3,8,9),true,(31623/200000)⟩,
   ⟨areaIndex (2,4,8),true,(159277/1000000)⟩, ⟨areaIndex (1,4,8),true,(44223/250000)⟩, ⟨areaIndex (0,3,4),true,(112137/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 21,[354, 2, 33],⟨areaIndex (1,3,8),true,(68741/200000)⟩⟩, .regular ⟨.polynomial 22,[28, 6, 332],⟨areaIndex (1,5,9),true,(15517/40000)⟩⟩,
   .regular ⟨.polynomial 45,[321, 11, 341],⟨areaIndex (2,3,8),false,(290051/500000)⟩⟩, .regular ⟨.polynomial 23,[15, 347, 36],⟨areaIndex (2,3,8),true,(344201/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 40, 5],⟨areaIndex (2,4,9),true,(449301/1000000)⟩⟩, .regular ⟨.polynomial 24,[344, 13, 337],⟨areaIndex (3,4,9),true,(68823/200000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(101241/1000000)⟩⟩, .regular ⟨.polynomial 27,[29],⟨areaIndex (2,4,5),false,(59507/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[335, 9, 370, 15, 381, 23, 365],⟨areaIndex (1,2,7),true,(96941/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[334, 43, 37, 363, 366, 356, 4],⟨areaIndex (2,7,9),true,(131069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[331, 11, 15, 38, 380, 375, 30],⟨areaIndex (0,5,7),true,(32277/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[331, 342, 16, 38, 34, 352, 5],⟨areaIndex (3,4,7),true,(21543/62500)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(21543/62500)⟩, ⟨areaIndex (0,5,7),true,(32277/200000)⟩, ⟨areaIndex (2,7,9),true,(131069/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96941/1000000)⟩, ⟨areaIndex (2,4,5),false,(59507/200000)⟩, ⟨areaIndex (1,2,5),true,(101241/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(68823/200000)⟩, ⟨areaIndex (2,4,9),true,(449301/1000000)⟩, ⟨areaIndex (2,3,8),true,(344201/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(290051/500000)⟩, ⟨areaIndex (1,5,9),true,(15517/40000)⟩, ⟨areaIndex (1,3,8),true,(68741/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[332, 343, 17, 39, 11, 349, 20],⟨areaIndex (3,7,8),true,(68151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[333, 344, 18, 40, 23, 347, 345],⟨areaIndex (4,7,8),true,(25667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[333, 353, 23, 10, 27, 339],⟨areaIndex (1,3,8),false,(297647/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[334, 354, 24, 11, 334],⟨areaIndex (2,4,8),false,(197589/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[13, 3, 360, 28, 389, 37, 41],⟨areaIndex (0,1,7),true,(147081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[14, 4, 361, 29, 32, 40, 27],⟨areaIndex (1,4,7),true,(117283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[15, 5, 362, 30, 11, 18, 42],⟨areaIndex (1,5,7),true,(89403/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[332, 353, 356, 358, 354, 20, 350],⟨areaIndex (7,8,9),true,(13071/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[39, 6, 7, 359, 41, 34, 3],⟨areaIndex (0,1,8),true,(42983/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[333, 353, 29, 360, 21, 373, 19],⟨areaIndex (1,5,8),true,(104807/500000)⟩⟩,
   .regular ⟨.polynomial 28,[24, 8],⟨areaIndex (1,3,4),true,(362073/500000)⟩⟩, .regular ⟨.polynomial 29,[367, 9],⟨areaIndex (2,3,4),true,(351259/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(351259/500000)⟩, ⟨areaIndex (1,3,4),true,(362073/500000)⟩, ⟨areaIndex (1,5,8),true,(104807/500000)⟩,
   ⟨areaIndex (0,1,8),true,(42983/250000)⟩, ⟨areaIndex (7,8,9),true,(13071/125000)⟩, ⟨areaIndex (1,5,7),true,(89403/500000)⟩,
   ⟨areaIndex (1,4,7),true,(117283/500000)⟩, ⟨areaIndex (0,1,7),true,(147081/1000000)⟩, ⟨areaIndex (2,4,8),false,(197589/500000)⟩,
   ⟨areaIndex (1,3,8),false,(297647/500000)⟩, ⟨areaIndex (4,7,8),true,(25667/250000)⟩, ⟨areaIndex (3,7,8),true,(68151/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 30,[7, 391, 378],⟨areaIndex (0,1,3),true,(333081/1000000)⟩⟩, .regular ⟨.polynomial 31,[14, 387, 356],⟨areaIndex (0,5,9),true,(69477/200000)⟩⟩,
   .regular ⟨.polynomial 32,[351, 380, 8],⟨areaIndex (3,4,7),false,(271421/500000)⟩⟩, .regular ⟨.polynomial 33,[39, 371, 14],⟨areaIndex (2,3,8),true,(172213/500000)⟩⟩,
   .regular ⟨.polynomial 34,[34, 18, 29],⟨areaIndex (2,4,9),true,(449337/1000000)⟩⟩, .regular ⟨.polynomial 35,[373, 19, 9],⟨areaIndex (2,8,9),true,(328637/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[403, 7, 44, 43, 359],⟨areaIndex (1,2,4),true,(65057/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 383, 401, 8, 355],⟨areaIndex (0,1,4),true,(131073/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[1, 379, 389, 8, 348],⟨areaIndex (1,2,3),true,(50627/500000)⟩⟩, .regular ⟨.polynomial 4,[0, 21, 387, 9, 358],⟨areaIndex (2,3,7),true,(57579/500000)⟩⟩,
   .regular ⟨.polynomial 37,[403, 375, 399, 10, 26],⟨areaIndex (0,3,4),true,(448721/1000000)⟩⟩, .regular ⟨.polynomial 38,[12, 21, 17, 374, 8],⟨areaIndex (1,4,8),true,(22143/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(22143/125000)⟩, ⟨areaIndex (0,3,4),true,(448721/1000000)⟩, ⟨areaIndex (2,3,7),true,(57579/500000)⟩,
   ⟨areaIndex (1,2,3),true,(50627/500000)⟩, ⟨areaIndex (0,1,4),true,(131073/1000000)⟩, ⟨areaIndex (1,2,4),true,(65057/500000)⟩,
   ⟨areaIndex (2,8,9),true,(328637/1000000)⟩, ⟨areaIndex (2,4,9),true,(449337/1000000)⟩, ⟨areaIndex (2,3,8),true,(172213/500000)⟩,
   ⟨areaIndex (3,4,7),false,(271421/500000)⟩, ⟨areaIndex (0,5,9),true,(69477/200000)⟩, ⟨areaIndex (0,1,3),true,(333081/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 47,[12, 22, 42, 375, 9],⟨areaIndex (2,4,8),true,(159479/1000000)⟩⟩, .regular ⟨.polynomial 9,[9, 369, 7, 376, 21],⟨areaIndex (3,8,9),true,(39599/250000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 27, 379, 42, 384, 405, 323],⟨areaIndex (0,4,7),true,(227893/1000000)⟩⟩, .regular ⟨.polynomial 10,[25, 6, 383, 16, 2, 393, 24],⟨areaIndex (2,4,7),true,(155507/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[34, 31, 11, 394, 387, 22, 359],⟨areaIndex (1,7,9),true,(116487/1000000)⟩⟩, .regular ⟨.polynomial 13,[16, 1, 6, 32, 9, 7, 366],⟨areaIndex (0,2,7),true,(5073/40000)⟩⟩,
   .regular ⟨.polynomial 41,[394, 409, 407, 396, 412, 30, 370],⟨areaIndex (3,5,7),true,(89807/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 29, 20, 387, 12, 30, 362],⟨areaIndex (1,7,8),true,(57351/500000)⟩⟩,
   .regular ⟨.polynomial 18,[20, 375, 385, 34, 390, 379, 329],⟨areaIndex (4,7,9),true,(32591/200000)⟩⟩, .regular ⟨.polynomial 44,[399, 26, 2],⟨areaIndex (1,3,5),true,(22571/50000)⟩⟩,
   .regular ⟨.polynomial 21,[400, 2, 33],⟨areaIndex (1,3,8),true,(86001/250000)⟩⟩, .regular ⟨.polynomial 22,[28, 6, 378],⟨areaIndex (1,5,9),true,(388293/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(388293/1000000)⟩, ⟨areaIndex (1,3,8),true,(86001/250000)⟩, ⟨areaIndex (1,3,5),true,(22571/50000)⟩,
   ⟨areaIndex (4,7,9),true,(32591/200000)⟩, ⟨areaIndex (1,7,8),true,(57351/500000)⟩, ⟨areaIndex (3,5,7),true,(89807/500000)⟩,
   ⟨areaIndex (0,2,7),true,(5073/40000)⟩, ⟨areaIndex (1,7,9),true,(116487/1000000)⟩, ⟨areaIndex (2,4,7),true,(155507/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(227893/1000000)⟩, ⟨areaIndex (3,8,9),true,(39599/250000)⟩, ⟨areaIndex (2,4,8),true,(159479/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 45,[367, 11, 387],⟨areaIndex (2,3,8),false,(5799/10000)⟩⟩, .regular ⟨.polynomial 23,[15, 393, 36],⟨areaIndex (2,3,8),true,(17223/50000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 40, 5],⟨areaIndex (2,4,9),true,(449531/1000000)⟩⟩, .regular ⟨.polynomial 24,[390, 13, 383],⟨areaIndex (3,4,9),true,(86099/250000)⟩⟩,
   .regular ⟨.polynomial 25,[19],⟨areaIndex (1,2,5),true,(50627/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[380, 8, 415, 14, 426, 22, 410],⟨areaIndex (1,2,7),true,(96947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[379, 42, 36, 408, 411, 401, 3],⟨areaIndex (2,7,9),true,(65547/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[376, 10, 14, 37, 425, 420, 29],⟨areaIndex (0,5,7),true,(80777/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[376, 387, 15, 37, 33, 397, 4],⟨areaIndex (3,4,7),true,(344791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[377, 388, 16, 38, 10, 394, 19],⟨areaIndex (3,7,8),true,(136417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[378, 389, 17, 39, 22, 392, 390],⟨areaIndex (4,7,8),true,(102697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[378, 398, 22, 9, 26, 384],⟨areaIndex (1,3,8),false,(595081/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(595081/1000000)⟩, ⟨areaIndex (4,7,8),true,(102697/1000000)⟩, ⟨areaIndex (3,7,8),true,(136417/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(344791/1000000)⟩, ⟨areaIndex (0,5,7),true,(80777/500000)⟩, ⟨areaIndex (2,7,9),true,(65547/500000)⟩,
   ⟨areaIndex (1,2,7),true,(96947/1000000)⟩, ⟨areaIndex (1,2,5),true,(50627/500000)⟩, ⟨areaIndex (3,4,9),true,(86099/250000)⟩,
   ⟨areaIndex (2,4,9),true,(449531/1000000)⟩, ⟨areaIndex (2,3,8),true,(17223/50000)⟩, ⟨areaIndex (2,3,8),false,(5799/10000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[379, 399, 23, 10, 379],⟨areaIndex (2,4,8),false,(394919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 3, 405, 27, 434, 36, 40],⟨areaIndex (0,1,7),true,(18397/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 4, 406, 28, 31, 39, 26],⟨areaIndex (1,4,7),true,(234719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 5, 407, 29, 10, 17, 41],⟨areaIndex (1,5,7),true,(178929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[377, 398, 401, 403, 399, 19, 395],⟨areaIndex (7,8,9),true,(104571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[38, 6, 7, 404, 40, 33, 3],⟨areaIndex (0,1,8),true,(10753/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[378, 398, 28, 405, 20, 418, 18],⟨areaIndex (1,5,8),true,(41941/200000)⟩⟩, .regular ⟨.polynomial 28,[23, 8],⟨areaIndex (1,3,4),true,(724249/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[412, 9],⟨areaIndex (2,3,4),true,(702547/1000000)⟩⟩, .regular ⟨.polynomial 30,[7, 436, 423],⟨areaIndex (0,1,3),true,(41647/125000)⟩⟩,
   .regular ⟨.polynomial 31,[14, 432, 401],⟨areaIndex (0,5,9),true,(173777/500000)⟩⟩, .regular ⟨.polynomial 32,[396, 425, 8],⟨areaIndex (3,4,7),false,(542689/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(542689/1000000)⟩, ⟨areaIndex (0,5,9),true,(173777/500000)⟩, ⟨areaIndex (0,1,3),true,(41647/125000)⟩,
   ⟨areaIndex (2,3,4),true,(702547/1000000)⟩, ⟨areaIndex (1,3,4),true,(724249/1000000)⟩, ⟨areaIndex (1,5,8),true,(41941/200000)⟩,
   ⟨areaIndex (0,1,8),true,(10753/62500)⟩, ⟨areaIndex (7,8,9),true,(104571/1000000)⟩, ⟨areaIndex (1,5,7),true,(178929/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(234719/1000000)⟩, ⟨areaIndex (0,1,7),true,(18397/125000)⟩, ⟨areaIndex (2,4,8),false,(394919/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 33,[38, 416, 14],⟨areaIndex (2,3,8),true,(13783/40000)⟩⟩, .regular ⟨.polynomial 34,[33, 18, 28],⟨areaIndex (2,4,9),true,(112389/250000)⟩⟩,
   .regular ⟨.polynomial 35,[418, 19, 9],⟨areaIndex (2,8,9),true,(65733/200000)⟩⟩, .regular ⟨.polynomial 2,[448, 7, 43, 42, 404],⟨areaIndex (1,2,4),true,(6507/50000)⟩⟩,
   .regular ⟨.polynomial 46,[6, 428, 446, 8, 400],⟨areaIndex (0,1,4),true,(131099/1000000)⟩⟩, .regular ⟨.polynomial 3,[1, 424, 434, 8, 393],⟨areaIndex (1,2,3),true,(5063/50000)⟩⟩,
   .regular ⟨.polynomial 4,[0, 21, 432, 9, 403],⟨areaIndex (2,3,7),true,(14397/125000)⟩⟩, .regular ⟨.polynomial 38,[11, 20, 16, 418, 7],⟨areaIndex (1,4,8),true,(88639/500000)⟩⟩,
   .regular ⟨.polynomial 47,[11, 21, 40, 419, 8],⟨areaIndex (2,4,8),true,(159597/1000000)⟩⟩, .regular ⟨.polynomial 9,[8, 413, 6, 420, 20],⟨areaIndex (3,8,9),true,(79271/500000)⟩⟩,
   .regular ⟨.polynomial 39,[13, 26, 423, 40, 428, 449, 367],⟨areaIndex (0,4,7),true,(57029/250000)⟩⟩, .regular ⟨.polynomial 10,[24, 5, 427, 15, 2, 437, 23],⟨areaIndex (2,4,7),true,(155603/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(155603/1000000)⟩, ⟨areaIndex (0,4,7),true,(57029/250000)⟩, ⟨areaIndex (3,8,9),true,(79271/500000)⟩,
   ⟨areaIndex (2,4,8),true,(159597/1000000)⟩, ⟨areaIndex (1,4,8),true,(88639/500000)⟩, ⟨areaIndex (2,3,7),true,(14397/125000)⟩,
   ⟨areaIndex (1,2,3),true,(5063/50000)⟩, ⟨areaIndex (0,1,4),true,(131099/1000000)⟩, ⟨areaIndex (1,2,4),true,(6507/50000)⟩,
   ⟨areaIndex (2,8,9),true,(65733/200000)⟩, ⟨areaIndex (2,4,9),true,(112389/250000)⟩, ⟨areaIndex (2,3,8),true,(13783/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 40,[32, 30, 10, 438, 431, 21, 403],⟨areaIndex (1,7,9),true,(29141/250000)⟩⟩, .regular ⟨.polynomial 41,[437, 452, 450, 439, 455, 28, 413],⟨areaIndex (3,5,7),true,(179647/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 27, 18, 430, 10, 28, 405],⟨areaIndex (1,7,8),true,(5737/50000)⟩⟩, .regular ⟨.polynomial 18,[18, 418, 428, 32, 433, 422, 372],⟨areaIndex (4,7,9),true,(162969/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[442, 24, 2],⟨areaIndex (1,3,5),true,(56447/125000)⟩⟩, .regular ⟨.polynomial 21,[443, 2, 31],⟨areaIndex (1,3,8),true,(344157/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[409, 9, 429],⟨areaIndex (2,3,8),false,(289891/500000)⟩⟩, .regular ⟨.polynomial 23,[12, 435, 33],⟨areaIndex (2,3,8),true,(344593/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[8, 37, 4],⟨areaIndex (2,4,9),true,(224833/500000)⟩⟩, .regular ⟨.polynomial 24,[432, 11, 425],⟨areaIndex (3,4,9),true,(172271/500000)⟩⟩,
   .regular ⟨.polynomial 25,[16],⟨areaIndex (1,2,5),true,(5063/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[422, 7, 457, 12, 468, 19, 452],⟨areaIndex (1,2,7),true,(96949/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96949/1000000)⟩, ⟨areaIndex (1,2,5),true,(5063/50000)⟩, ⟨areaIndex (3,4,9),true,(172271/500000)⟩,
   ⟨areaIndex (2,4,9),true,(224833/500000)⟩, ⟨areaIndex (2,3,8),true,(344593/1000000)⟩, ⟨areaIndex (2,3,8),false,(289891/500000)⟩,
   ⟨areaIndex (1,3,8),true,(344157/1000000)⟩, ⟨areaIndex (1,3,5),true,(56447/125000)⟩, ⟨areaIndex (4,7,9),true,(162969/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(5737/50000)⟩, ⟨areaIndex (3,5,7),true,(179647/1000000)⟩, ⟨areaIndex (1,7,9),true,(29141/250000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[421, 39, 33, 450, 453, 443, 3],⟨areaIndex (2,7,9),true,(32777/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[418, 9, 12, 34, 467, 462, 26],⟨areaIndex (0,5,7),true,(40411/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[418, 429, 13, 34, 30, 439, 4],⟨areaIndex (3,4,7),true,(172423/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[419, 430, 14, 35, 9, 436, 17],⟨areaIndex (3,7,8),true,(136477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[420, 431, 15, 36, 20, 434, 432],⟨areaIndex (4,7,8),true,(12839/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,3, true⟩,[420, 440, 20, 9, 23, 426],⟨areaIndex (1,3,8),false,(594957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,2,4, false⟩,[421, 441, 21, 10, 421],⟨areaIndex (2,4,8),false,(197393/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[12, 3, 447, 24, 476, 33, 37],⟨areaIndex (0,1,7),true,(36807/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,4, true⟩,[13, 4, 448, 25, 28, 36, 24],⟨areaIndex (1,4,7),true,(117401/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[14, 5, 449, 26, 10, 16, 38],⟨areaIndex (1,5,7),true,(35799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[419, 440, 443, 445, 441, 18, 437],⟨areaIndex (7,8,9),true,(52287/500000)⟩⟩, .regular ⟨.polynomial 28,[20, 6],⟨areaIndex (1,3,4),true,(362151/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(362151/500000)⟩, ⟨areaIndex (7,8,9),true,(52287/500000)⟩, ⟨areaIndex (1,5,7),true,(35799/200000)⟩,
   ⟨areaIndex (1,4,7),true,(117401/500000)⟩, ⟨areaIndex (0,1,7),true,(36807/250000)⟩, ⟨areaIndex (2,4,8),false,(197393/500000)⟩,
   ⟨areaIndex (1,3,8),false,(594957/1000000)⟩, ⟨areaIndex (4,7,8),true,(12839/125000)⟩, ⟨areaIndex (3,7,8),true,(136477/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(172423/500000)⟩, ⟨areaIndex (0,5,7),true,(40411/250000)⟩, ⟨areaIndex (2,7,9),true,(32777/250000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 29,[452, 7],⟨areaIndex (2,3,4),true,(351281/500000)⟩⟩, .regular ⟨.polynomial 30,[5, 476, 463],⟨areaIndex (0,1,3),true,(83307/250000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 472, 441],⟨areaIndex (0,5,9),true,(86911/250000)⟩⟩, .regular ⟨.polynomial 32,[436, 465, 12],⟨areaIndex (1,4,7),false,(216281/500000)⟩⟩,
   .regular ⟨.polynomial 32,[437, 466, 7],⟨areaIndex (3,4,7),false,(271303/500000)⟩⟩, .regular ⟨.polynomial 33,[34, 457, 13],⟨areaIndex (2,3,8),true,(344653/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[30, 17, 26],⟨areaIndex (2,4,9),true,(5621/12500)⟩⟩, .regular ⟨.polynomial 35,[459, 18, 8],⟨areaIndex (2,8,9),true,(164341/500000)⟩⟩,
   .regular ⟨.polynomial 2,[489, 8, 39, 38, 445],⟨areaIndex (1,2,4),true,(65077/500000)⟩⟩, .regular ⟨.polynomial 3,[0, 464, 474, 8, 433],⟨areaIndex (1,2,3),true,(6329/62500)⟩⟩,
   .regular ⟨.polynomial 38,[10, 17, 13, 457, 5],⟨areaIndex (1,4,8),true,(177349/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 18, 35, 458, 6],⟨areaIndex (2,4,8),true,(7983/50000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(7983/50000)⟩, ⟨areaIndex (1,4,8),true,(177349/1000000)⟩, ⟨areaIndex (1,2,3),true,(6329/62500)⟩,
   ⟨areaIndex (1,2,4),true,(65077/500000)⟩, ⟨areaIndex (2,8,9),true,(164341/500000)⟩, ⟨areaIndex (2,4,9),true,(5621/12500)⟩,
   ⟨areaIndex (2,3,8),true,(344653/1000000)⟩, ⟨areaIndex (3,4,7),false,(271303/500000)⟩, ⟨areaIndex (1,4,7),false,(216281/500000)⟩,
   ⟨areaIndex (0,5,9),true,(86911/250000)⟩, ⟨areaIndex (0,1,3),true,(83307/250000)⟩, ⟨areaIndex (2,3,4),true,(351281/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 9,[6, 452, 4, 459, 17],⟨areaIndex (3,8,9),true,(158617/1000000)⟩⟩, .regular ⟨.polynomial 10,[20, 3, 465, 13, 1, 475, 19],⟨areaIndex (2,4,7),true,(155657/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 26, 7, 476, 469, 17, 441],⟨areaIndex (1,7,9),true,(23321/200000)⟩⟩, .regular ⟨.polynomial 17,[5, 22, 15, 467, 6, 23, 442],⟨areaIndex (1,7,8),true,(2869/25000)⟩⟩,
   .regular ⟨.polynomial 21,[478, 0, 24],⟨areaIndex (1,3,8),true,(344237/1000000)⟩⟩, .regular ⟨.polynomial 24,[464, 4, 457],⟨areaIndex (3,4,9),true,(344617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,1,4, false⟩,[451, 465, 7, 1, 451],⟨areaIndex (1,4,8),false,(433171/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[447, 458, 4, 21, 19, 468, 1],⟨areaIndex (3,4,7),true,(172437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[448, 459, 5, 22, 3, 465, 7],⟨areaIndex (3,7,8),true,(34127/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[449, 460, 6, 23, 10, 463, 461],⟨areaIndex (4,7,8),true,(321/3125)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, true⟩,[17, 0, 1, 469, 21, 8],⟨areaIndex (2,4,8),true,(159679/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(159679/1000000)⟩, ⟨areaIndex (4,7,8),true,(321/3125)⟩, ⟨areaIndex (3,7,8),true,(34127/250000)⟩,
   ⟨areaIndex (3,4,7),true,(172437/500000)⟩, ⟨areaIndex (1,4,8),false,(433171/1000000)⟩, ⟨areaIndex (3,4,9),true,(344617/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(344237/1000000)⟩, ⟨areaIndex (1,7,8),true,(2869/25000)⟩, ⟨areaIndex (1,7,9),true,(23321/200000)⟩,
   ⟨areaIndex (2,4,7),true,(155657/1000000)⟩, ⟨areaIndex (3,8,9),true,(158617/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(83307/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(86911/250000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),false,(216281/500000)⟩, ⟨areaIndex (1,4,8),false,(433171/1000000)⟩, ⟨areaIndex (2,3,4),true,(351281/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(159679/1000000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(164341/500000)⟩, ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(172437/500000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(344617/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(321/3125)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmpmpStage0
