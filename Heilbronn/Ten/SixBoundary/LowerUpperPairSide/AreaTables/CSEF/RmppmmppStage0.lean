module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmppmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmppStage0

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
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(562203770743/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(184836063/250000000)⟩, ⟨areaIndex (2,4,9),false,(47797275779/62500000000)⟩,
   ⟨areaIndex (2,3,4),false,(104047288217/125000000000)⟩, ⟨areaIndex (1,5,9),false,(100870768159/125000000000)⟩, ⟨areaIndex (1,4,9),false,(108801/125000)⟩,
   ⟨areaIndex (1,3,4),false,(108801/125000)⟩, ⟨areaIndex (1,2,9),false,(41793670877/100000000000)⟩, ⟨areaIndex (1,2,4),false,(148163/200000)⟩,
   ⟨areaIndex (0,4,9),false,(13663702551/15625000000)⟩, ⟨areaIndex (0,3,9),false,(717587/1000000)⟩, ⟨areaIndex (0,3,4),false,(104419871263/125000000000)⟩,
   ⟨areaIndex (0,2,9),false,(139821196207/250000000000)⟩, ⟨areaIndex (0,1,4),false,(293723/1000000)⟩, ⟨areaIndex (0,1,3),false,(619535834049/1000000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(20952711783/125000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,5),true,(16199/125000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(437796229257/1000000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,9),true,(347/500)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(19507001923/125000000000)⟩,
   ⟨areaIndex (0,2,4),true,(15272443623/62500000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(16199/125000)⟩,
   ⟨areaIndex (0,1,3),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (562203770743/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (108801/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (41793670877/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (148163/200000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (717587/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (104419871263/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (139821196207/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (20952711783/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (16199/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (437796229257/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (19507001923/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation0 : Relation := .fan (0,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (0,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,4) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,4,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,9) 8

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,4,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨3,1,2,4,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,2,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,0,7,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .plucker ⟨9,0,2,4,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 0 5 2 4 7 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 0 5 2 4 8 9

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 0 9 2 4 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 1 5 2 3 4 7

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 2 4 1 3 7 9

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 2 7 1 3 4 5

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 2 8 0 4 7 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 8 1 4 7 9

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 7 1 2 4 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 5 8 0 3 4 9

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 7 8 0 2 4 9

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .six 7 8 1 2 4 9

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (0,1,4,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (0,3,7,9)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (0,5,7,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,7,8,9)

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (1,2,4,9)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (1,3,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (2,3,4,7)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .affine (2,3,4,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (2,3,7,8)

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .affine (2,4,8,9)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,7,8,9)

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (3,4,5,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (3,4,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (4,5,8,9)

def clause47 : Clause := [(relation47.index facts false).getD []]

def terms48 : SignedPoly := [((-1),[(2,3,4),(2,4,9)]), ((-897/1000),[(2,3,4)]), ((897/1000),[(3,4,9)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.domain.quad_support hs (a := 4) (b := 2) (c := 9) (d := 3) (sg := true) (ps := [7, 8]) (i := 2) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,OneCorner.LowerCentralSidePair.supportRate] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms49 : SignedPoly := [((-1),[(0,3,9),(0,1,3)]), ((1023/1000),[(0,3,9)]), ((-1023/1000),[(1,3,9)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms50 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms51 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause51 : Clause := [(terms51.index facts).getD []]

theorem clause51_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause51).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms51 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms51,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms52 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause52 : Clause := [(terms52.index facts).getD []]

theorem clause52_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause52).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms52 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms52,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms53 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause53 : Clause := [(terms53.index facts).getD []]

theorem clause53_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause53).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms53 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms53,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation54 : Relation := .fan (0,1,3) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (0,5,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (3,4,5) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (3,4,7) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (4,7,9) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,5,7,8,9⟩

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .plucker ⟨7,2,3,4,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨7,2,4,8,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨9,0,3,4,5⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 0 7 1 2 4 9

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 8 1 2 4 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 3 5 1 2 4 9

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 3 7 0 1 4 5

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,3,5,7)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (4,7,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(4,7,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 4 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation72 : Relation := .fan (0,8,9) 7

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (2,3,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .plucker ⟨0,1,2,4,9⟩

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨0,1,2,5,7⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨1,0,3,4,5⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,1,4,7,8⟩

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨4,0,1,2,9⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,0,1,4,9⟩

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .plucker ⟨8,2,3,4,7⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .plucker ⟨9,1,2,4,7⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .six 3 7 0 1 2 9

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 3 8 0 2 4 5

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 4 7 0 1 2 9

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (1,4,7,9)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .fan (1,4,9) 7

def clause86 : Clause := [(relation86.index facts false).getD []]

def relation87 : Relation := .fan (2,8,9) 7

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨7,0,1,2,8⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,2,4,8⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,0,2,4,9⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   clause51_holds S hs,
   clause52_holds S hs,
   clause53_holds S hs,
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 46, 18],⟨areaIndex (0,4,7),false,(502477/1000000)⟩⟩, .regular ⟨.polynomial 1,[10, 50, 18],⟨areaIndex (0,8,9),false,(688477/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 38, 35],⟨areaIndex (3,4,7),false,(646379/1000000)⟩⟩, .regular ⟨.polynomial 3,[5, 36, 32],⟨areaIndex (4,7,9),false,(578757/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[6, 36, 21],⟨areaIndex (2,8,9),false,(578757/1000000)⟩⟩, .regular ⟨.polynomial 5,[63, 55, 60, 59, 18],⟨areaIndex (0,2,5),true,(1669/15625)⟩⟩,
   .regular ⟨.polynomial 6,[64, 44, 62, 48, 14],⟨areaIndex (0,1,9),true,(103391/1000000)⟩⟩, .regular ⟨.polynomial 7,[65, 38, 61, 49, 19],⟨areaIndex (1,2,4),true,(156033/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[0, 43, 50, 45, 10],⟨areaIndex (1,2,3),true,(10337/100000)⟩⟩, .regular ⟨.polynomial 9,[41, 38, 40, 39, 4],⟨areaIndex (2,4,7),true,(63231/500000)⟩⟩,
   .regular ⟨.polynomial 10,[1, 36, 50, 47, 16],⟨areaIndex (2,3,7),true,(21457/200000)⟩⟩, .regular ⟨.polynomial 11,[65, 29, 59, 1, 13],⟨areaIndex (0,4,7),true,(203909/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(203909/1000000)⟩, ⟨areaIndex (2,3,7),true,(21457/200000)⟩, ⟨areaIndex (2,4,7),true,(63231/500000)⟩,
   ⟨areaIndex (1,2,3),true,(10337/100000)⟩, ⟨areaIndex (1,2,4),true,(156033/1000000)⟩, ⟨areaIndex (0,1,9),true,(103391/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(1669/15625)⟩, ⟨areaIndex (2,8,9),false,(578757/1000000)⟩, ⟨areaIndex (4,7,9),false,(578757/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(646379/1000000)⟩, ⟨areaIndex (0,8,9),false,(688477/1000000)⟩, ⟨areaIndex (0,4,7),false,(502477/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[0, 29, 60, 31, 8],⟨areaIndex (0,4,8),true,(36071/250000)⟩⟩, .regular ⟨.polynomial 13,[5, 31, 51, 3, 15],⟨areaIndex (1,4,7),true,(34337/200000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 31, 52, 33, 10],⟨areaIndex (1,4,8),true,(69553/500000)⟩⟩, .regular ⟨.polynomial 15,[52, 34, 5, 40, 12],⟨areaIndex (2,4,8),true,(59023/500000)⟩⟩,
   .regular ⟨.polynomial 16,[53, 33, 0, 40, 18],⟨areaIndex (3,4,8),true,(79/800)⟩⟩, .regular ⟨.polynomial 17,[7, 34, 48, 36, 13],⟨areaIndex (2,4,8),true,(131839/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[70, 36, 64, 44, 17],⟨areaIndex (3,7,9),true,(25819/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 50, 67, 61, 24],⟨areaIndex (0,2,9),true,(156587/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 38, 66, 51, 29],⟨areaIndex (2,7,9),true,(24753/200000)⟩⟩, .regular ⟨.polynomial 21,[63, 45, 59, 56, 23],⟨areaIndex (1,3,9),true,(11963/125000)⟩⟩,
   .regular ⟨.polynomial 22,[12, 69, 40, 16, 1, 72, 24],⟨areaIndex (0,5,7),true,(20031/200000)⟩⟩, .regular ⟨.polynomial 23,[5, 70, 40, 17, 51, 73, 25],⟨areaIndex (0,5,8),true,(19003/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(19003/200000)⟩, ⟨areaIndex (0,5,7),true,(20031/200000)⟩, ⟨areaIndex (1,3,9),true,(11963/125000)⟩,
   ⟨areaIndex (2,7,9),true,(24753/200000)⟩, ⟨areaIndex (0,2,9),true,(156587/1000000)⟩, ⟨areaIndex (3,7,9),true,(25819/250000)⟩,
   ⟨areaIndex (2,4,8),true,(131839/1000000)⟩, ⟨areaIndex (3,4,8),true,(79/800)⟩, ⟨areaIndex (2,4,8),true,(59023/500000)⟩,
   ⟨areaIndex (1,4,8),true,(69553/500000)⟩, ⟨areaIndex (1,4,7),true,(34337/200000)⟩, ⟨areaIndex (0,4,8),true,(36071/250000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[43, 4, 54, 72, 6, 70, 22],⟨areaIndex (2,4,7),true,(66353/500000)⟩⟩, .regular ⟨.polynomial 25,[51, 70, 0, 66, 14, 64, 28],⟨areaIndex (1,5,7),true,(117673/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 57, 7, 18, 4, 1, 29],⟨areaIndex (1,7,9),true,(28039/250000)⟩⟩, .regular ⟨.polynomial 27,[54, 71, 66, 16, 68, 2, 33],⟨areaIndex (2,5,7),true,(112531/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[46, 81, 74, 10, 76, 58, 23],⟨areaIndex (0,4,7),true,(51983/250000)⟩⟩, .regular ⟨.polynomial 29,[47, 72, 2, 11, 67, 59, 24],⟨areaIndex (1,4,7),true,(181899/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[22, 11, 61, 70, 72, 56, 35],⟨areaIndex (2,3,7),true,(4899/40000)⟩⟩, .regular ⟨.polynomial 31,[55, 7, 79, 54, 82, 51, 42],⟨areaIndex (5,8,9),true,(118901/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[86, 47, 80, 62, 12, 51, 34],⟨areaIndex (0,7,8),true,(133153/1000000)⟩⟩, .regular ⟨.polynomial 33,[25, 48, 71, 63, 75, 52, 35],⟨areaIndex (1,7,8),true,(114679/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[47, 82, 39],⟨areaIndex (0,1,9),false,(470131/1000000)⟩⟩, .regular ⟨.polynomial 35,[87, 81, 16],⟨areaIndex (0,3,9),true,(72319/250000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(72319/250000)⟩, ⟨areaIndex (0,1,9),false,(470131/1000000)⟩, ⟨areaIndex (1,7,8),true,(114679/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(133153/1000000)⟩, ⟨areaIndex (5,8,9),true,(118901/1000000)⟩, ⟨areaIndex (2,3,7),true,(4899/40000)⟩,
   ⟨areaIndex (1,4,7),true,(181899/1000000)⟩, ⟨areaIndex (0,4,7),true,(51983/250000)⟩, ⟨areaIndex (2,5,7),true,(112531/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(28039/250000)⟩, ⟨areaIndex (1,5,7),true,(117673/1000000)⟩, ⟨areaIndex (2,4,7),true,(66353/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[13, 82, 52],⟨areaIndex (0,5,9),true,(57231/200000)⟩⟩, .regular ⟨.polynomial 37,[4, 83, 52],⟨areaIndex (0,8,9),true,(319153/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[45, 43, 69],⟨areaIndex (1,2,4),false,(118869/200000)⟩⟩, .regular ⟨.polynomial 39,[79, 5, 61],⟨areaIndex (1,3,8),true,(300679/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[43, 9, 15],⟨areaIndex (3,4,7),false,(288599/500000)⟩⟩, .regular ⟨.polynomial 41,[44, 23, 24],⟨areaIndex (2,3,8),false,(60179/100000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 72, 64],⟨areaIndex (2,3,8),true,(12339/40000)⟩⟩, .regular ⟨.polynomial 43,[25, 45, 60],⟨areaIndex (2,8,9),false,(269959/500000)⟩⟩,
   .regular ⟨.polynomial 44,[74, 23, 59],⟨areaIndex (2,8,9),true,(61953/200000)⟩⟩, .regular ⟨.polynomial 45,[28, 68, 65],⟨areaIndex (3,4,5),true,(1139/4000)⟩⟩,
   .regular ⟨.polynomial 46,[29, 68, 65],⟨areaIndex (3,4,7),true,(1139/4000)⟩⟩, .regular ⟨.polynomial 47,[67, 64, 15],⟨areaIndex (4,5,9),true,(304901/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(304901/1000000)⟩, ⟨areaIndex (3,4,7),true,(1139/4000)⟩, ⟨areaIndex (3,4,5),true,(1139/4000)⟩,
   ⟨areaIndex (2,8,9),true,(61953/200000)⟩, ⟨areaIndex (2,8,9),false,(269959/500000)⟩, ⟨areaIndex (2,3,8),true,(12339/40000)⟩,
   ⟨areaIndex (2,3,8),false,(60179/100000)⟩, ⟨areaIndex (3,4,7),false,(288599/500000)⟩, ⟨areaIndex (1,3,8),true,(300679/1000000)⟩,
   ⟨areaIndex (1,2,4),false,(118869/200000)⟩, ⟨areaIndex (0,8,9),true,(319153/1000000)⟩, ⟨areaIndex (0,5,9),true,(57231/200000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 48 ⟨areaIndex (2,3,4), areaIndex (2,4,9), areaIndex (3,4,9), (897/1000)⟩ [85, 50] ⟨areaIndex (3,4,9),true,(20463/200000)⟩, .support 49 ⟨areaIndex (0,3,9), areaIndex (0,1,3), areaIndex (1,3,9), (1023/1000)⟩ [13, 63] ⟨areaIndex (1,3,9),true,(14261/125000)⟩,
   .regular ⟨.polynomial 50,[4],⟨areaIndex (2,3,5),false,(2861/4000)⟩⟩, .regular ⟨.polynomial 51,[88],⟨areaIndex (2,4,5),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,5, false⟩,[62, 33, 98, 104, 102, 6, 4],⟨areaIndex (4,5,7),true,(145313/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[62, 71, 99, 24, 111, 45, 95],⟨areaIndex (1,2,7),true,(99703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,2, false⟩,[63, 71, 16, 41, 112, 46, 96],⟨areaIndex (1,2,8),true,(29001/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[61, 8, 25, 95, 97, 90, 86],⟨areaIndex (2,7,9),true,(78607/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,8, false⟩,[60, 72, 29, 30, 16, 79, 77],⟨areaIndex (3,7,8),true,(58467/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[60, 40, 39, 14, 115, 114, 113],⟨areaIndex (0,1,8),true,(136021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[16, 1, 88, 27, 116, 115, 0],⟨areaIndex (0,1,7),true,(130499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,2,4, true⟩,[17, 2, 89, 28, 96, 41],⟨areaIndex (2,4,7),true,(134081/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(134081/1000000)⟩, ⟨areaIndex (0,1,7),true,(130499/1000000)⟩, ⟨areaIndex (0,1,8),true,(136021/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(58467/500000)⟩, ⟨areaIndex (2,7,9),true,(78607/500000)⟩, ⟨areaIndex (1,2,8),true,(29001/250000)⟩,
   ⟨areaIndex (1,2,7),true,(99703/1000000)⟩, ⟨areaIndex (4,5,7),true,(145313/1000000)⟩, ⟨areaIndex (2,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(2861/4000)⟩, ⟨areaIndex (1,3,9),true,(14261/125000)⟩, ⟨areaIndex (3,4,9),true,(20463/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[62, 78, 4, 0, 62],⟨areaIndex (2,4,7),false,(328543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[63, 79, 5, 1, 63],⟨areaIndex (4,7,9),false,(236731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[64, 79, 17, 44, 56, 112, 25],⟨areaIndex (0,5,8),true,(63989/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[65, 80, 18, 45, 100, 14],⟨areaIndex (3,4,8),true,(102033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[65, 80, 8, 36, 21, 87, 85],⟨areaIndex (3,7,8),true,(120103/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[21, 80, 9, 95, 59, 2, 28],⟨areaIndex (0,5,7),true,(35967/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[22, 81, 10, 96, 58, 51, 104],⟨areaIndex (1,4,7),true,(237601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[23, 82, 11, 97, 49, 98],⟨areaIndex (2,4,7),true,(157929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,0,9, false⟩,[68, 88, 91, 4, 32, 116, 31],⟨areaIndex (0,8,9),true,(354137/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[69, 89, 92, 5, 50, 87, 85],⟨areaIndex (7,8,9),true,(31367/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[29, 89, 5, 6, 127, 126, 11],⟨areaIndex (0,1,8),true,(6153/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,5, true⟩,[9, 1, 88, 90, 121, 5, 34],⟨areaIndex (0,5,8),true,(35233/250000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(35233/250000)⟩, ⟨areaIndex (0,1,8),true,(6153/40000)⟩, ⟨areaIndex (7,8,9),true,(31367/250000)⟩,
   ⟨areaIndex (0,8,9),true,(354137/1000000)⟩, ⟨areaIndex (2,4,7),true,(157929/1000000)⟩, ⟨areaIndex (1,4,7),true,(237601/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(35967/250000)⟩, ⟨areaIndex (3,7,8),true,(120103/1000000)⟩, ⟨areaIndex (3,4,8),true,(102033/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(63989/500000)⟩, ⟨areaIndex (4,7,9),false,(236731/500000)⟩, ⟨areaIndex (2,4,7),false,(328543/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[10, 2, 89, 91, 4, 103],⟨areaIndex (2,4,8),true,(8367/50000)⟩⟩, .regular ⟨.polynomial 52,[40, 92],⟨areaIndex (0,4,9),true,(733003/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[40, 93],⟨areaIndex (1,4,9),true,(714529/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 127, 115],⟨areaIndex (0,1,3),true,(316499/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[10, 122, 92],⟨areaIndex (0,5,9),true,(82467/250000)⟩⟩, .regular ⟨.polynomial 3,[79, 9, 21],⟨areaIndex (4,7,9),false,(224807/500000)⟩⟩,
   .regular ⟨.polynomial 4,[80, 5, 95],⟨areaIndex (2,8,9),false,(504417/1000000)⟩⟩, .regular ⟨.polynomial 56,[15, 102, 99],⟨areaIndex (3,4,5),true,(288033/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[16, 15, 99],⟨areaIndex (3,4,7),true,(4924/15625)⟩⟩, .regular ⟨.polynomial 58,[100, 98, 11],⟨areaIndex (4,7,9),true,(77867/250000)⟩⟩,
   .regular ⟨.polynomial 6,[140, 7, 138, 124, 43],⟨areaIndex (0,1,9),true,(132083/1000000)⟩⟩, .regular ⟨.polynomial 6,[141, 8, 139, 125, 48],⟨areaIndex (1,2,4),true,(166981/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(166981/1000000)⟩, ⟨areaIndex (0,1,9),true,(132083/1000000)⟩, ⟨areaIndex (4,7,9),true,(77867/250000)⟩,
   ⟨areaIndex (3,4,7),true,(4924/15625)⟩, ⟨areaIndex (3,4,5),true,(288033/1000000)⟩, ⟨areaIndex (2,8,9),false,(504417/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(224807/500000)⟩, ⟨areaIndex (0,5,9),true,(82467/250000)⟩, ⟨areaIndex (0,1,3),true,(316499/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(714529/1000000)⟩, ⟨areaIndex (0,4,9),true,(733003/1000000)⟩, ⟨areaIndex (2,4,8),true,(8367/50000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[11, 28, 115, 114, 5],⟨areaIndex (2,4,7),true,(180109/1000000)⟩⟩, .regular ⟨.polynomial 59,[96, 33, 135, 122, 5],⟨areaIndex (0,2,4),false,(663389/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[140, 4, 12, 1, 88],⟨areaIndex (0,4,7),true,(34019/125000)⟩⟩, .regular ⟨.polynomial 12,[0, 104, 13, 106, 9],⟨areaIndex (0,4,8),true,(20791/100000)⟩⟩,
   .regular ⟨.polynomial 14,[21, 105, 13, 107, 10],⟨areaIndex (1,4,8),true,(98471/500000)⟩⟩, .regular ⟨.polynomial 16,[126, 106, 16, 40, 91],⟨areaIndex (3,4,8),true,(106783/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[5, 107, 121, 109, 12],⟨areaIndex (2,4,8),true,(45201/250000)⟩⟩, .regular ⟨.polynomial 60,[38, 108, 43, 110, 13],⟨areaIndex (4,5,8),true,(23281/250000)⟩⟩,
   .regular ⟨.polynomial 18,[144, 10, 138, 11, 91],⟨areaIndex (3,7,9),true,(115973/1000000)⟩⟩, .regular ⟨.polynomial 61,[62, 112, 123, 12, 32],⟨areaIndex (3,7,8),true,(123873/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[124, 12, 38, 113, 33],⟨areaIndex (7,8,9),true,(33167/250000)⟩⟩, .regular ⟨.polynomial 19,[12, 126, 21, 137, 100],⟨areaIndex (0,2,9),true,(11477/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(11477/62500)⟩, ⟨areaIndex (7,8,9),true,(33167/250000)⟩, ⟨areaIndex (3,7,8),true,(123873/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(115973/1000000)⟩, ⟨areaIndex (4,5,8),true,(23281/250000)⟩, ⟨areaIndex (2,4,8),true,(45201/250000)⟩,
   ⟨areaIndex (3,4,8),true,(106783/1000000)⟩, ⟨areaIndex (1,4,8),true,(98471/500000)⟩, ⟨areaIndex (0,4,8),true,(20791/100000)⟩,
   ⟨areaIndex (0,4,7),true,(34019/125000)⟩, ⟨areaIndex (0,2,4),false,(663389/1000000)⟩, ⟨areaIndex (2,4,7),true,(180109/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 63,[60, 48, 19, 47, 105],⟨areaIndex (3,5,9),true,(27891/200000)⟩⟩, .regular ⟨.polynomial 64,[13, 143, 128, 38, 139, 10, 102],⟨areaIndex (0,2,7),true,(15097/100000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 29, 129, 27, 140, 10, 103],⟨areaIndex (0,2,8),true,(212801/1000000)⟩⟩, .regular ⟨.polynomial 26,[139, 130, 6, 15, 49, 14, 102],⟨areaIndex (1,7,9),true,(12549/100000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 46, 139, 69, 141, 15, 106],⟨areaIndex (2,5,7),true,(141819/1000000)⟩⟩, .regular ⟨.polynomial 28,[19, 2, 147, 10, 27, 131, 22],⟨areaIndex (0,4,7),true,(7497/25000)⟩⟩,
   .regular ⟨.polynomial 29,[20, 47, 2, 11, 27, 132, 23],⟨areaIndex (1,4,7),true,(248349/1000000)⟩⟩, .regular ⟨.polynomial 66,[108, 52, 19, 6, 145, 23, 134],⟨areaIndex (1,3,5),false,(206227/250000)⟩⟩,
   .regular ⟨.polynomial 67,[143, 156, 154, 144, 159, 23, 117],⟨areaIndex (3,5,7),true,(85129/500000)⟩⟩, .regular ⟨.polynomial 30,[21, 12, 136, 145, 147, 24, 110],⟨areaIndex (2,3,7),true,(130071/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[57, 34, 32, 129, 70, 14, 117],⟨areaIndex (5,8,9),true,(65557/500000)⟩⟩, .regular ⟨.polynomial 32,[161, 12, 33, 137, 11, 126, 109],⟨areaIndex (0,7,8),true,(7693/50000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(7693/50000)⟩, ⟨areaIndex (5,8,9),true,(65557/500000)⟩, ⟨areaIndex (2,3,7),true,(130071/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(85129/500000)⟩, ⟨areaIndex (1,3,5),false,(206227/250000)⟩, ⟨areaIndex (1,4,7),true,(248349/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(7497/25000)⟩, ⟨areaIndex (2,5,7),true,(141819/1000000)⟩, ⟨areaIndex (1,7,9),true,(12549/100000)⟩,
   ⟨areaIndex (0,2,8),true,(212801/1000000)⟩, ⟨areaIndex (0,2,7),true,(15097/100000)⟩, ⟨areaIndex (3,5,9),true,(27891/200000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 33,[24, 13, 33, 138, 150, 127, 110],⟨areaIndex (1,7,8),true,(1987/15625)⟩⟩, .regular ⟨.polynomial 34,[122, 35, 114],⟨areaIndex (0,1,9),false,(53891/125000)⟩⟩,
   .regular ⟨.polynomial 35,[162, 156, 17],⟨areaIndex (0,3,9),true,(301973/1000000)⟩⟩, .regular ⟨.polynomial 40,[114, 5, 26],⟨areaIndex (3,4,7),false,(522199/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[6, 11, 7],⟨areaIndex (2,3,5),true,(110537/250000)⟩⟩, .regular ⟨.polynomial 42,[7, 143, 19],⟨areaIndex (2,3,8),true,(5421/15625)⟩⟩,
   .regular ⟨.polynomial 69,[29, 116, 58],⟨areaIndex (4,7,9),false,(213717/500000)⟩⟩, .regular ⟨.polynomial 43,[24, 117, 132],⟨areaIndex (2,8,9),false,(490953/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[146, 60, 21],⟨areaIndex (2,8,9),true,(191441/500000)⟩⟩, .regular ⟨.polynomial 46,[27, 23, 136],⟨areaIndex (3,4,7),true,(40457/125000)⟩⟩,
   .regular ⟨.polynomial 47,[26, 135, 11],⟨areaIndex (4,5,9),true,(158619/500000)⟩⟩, .regular ⟨.polynomial 70,[138, 136, 24],⟨areaIndex (4,7,9),true,(79667/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(79667/250000)⟩, ⟨areaIndex (4,5,9),true,(158619/500000)⟩, ⟨areaIndex (3,4,7),true,(40457/125000)⟩,
   ⟨areaIndex (2,8,9),true,(191441/500000)⟩, ⟨areaIndex (2,8,9),false,(490953/1000000)⟩, ⟨areaIndex (4,7,9),false,(213717/500000)⟩,
   ⟨areaIndex (2,3,8),true,(5421/15625)⟩, ⟨areaIndex (2,3,5),true,(110537/250000)⟩, ⟨areaIndex (3,4,7),false,(522199/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(301973/1000000)⟩, ⟨areaIndex (0,1,9),false,(53891/125000)⟩, ⟨areaIndex (1,7,8),true,(1987/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 50,[7],⟨areaIndex (3,4,5),false,(139463/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[130, 1, 167, 19, 130],⟨areaIndex (0,4,7),false,(462809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[131, 2, 168, 20, 180, 38, 164],⟨areaIndex (1,2,7),true,(100867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[132, 3, 169, 21, 179, 128],⟨areaIndex (1,4,7),false,(413431/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,9, true⟩,[133, 4, 170, 22, 13, 75],⟨areaIndex (3,7,9),true,(120923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,1, true⟩,[130, 5, 25, 22, 138, 15],⟨areaIndex (0,1,7),false,(253477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[129, 8, 41, 20, 184, 50, 182],⟨areaIndex (0,1,7),true,(73539/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,4, false⟩,[129, 7, 71, 42, 129],⟨areaIndex (2,4,7),false,(2311/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,5, true⟩,[130, 145, 11, 37, 122, 178, 51],⟨areaIndex (0,5,8),true,(3767/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[131, 146, 12, 38, 33, 138],⟨areaIndex (0,8,9),false,(539059/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,2,3, true⟩,[132, 147, 13, 39, 133, 165],⟨areaIndex (2,3,8),false,(512377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,4, false⟩,[133, 148, 14, 40, 133],⟨areaIndex (2,4,8),false,(2311/8000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(2311/8000)⟩, ⟨areaIndex (2,3,8),false,(512377/1000000)⟩, ⟨areaIndex (0,8,9),false,(539059/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(3767/25000)⟩, ⟨areaIndex (2,4,7),false,(2311/8000)⟩, ⟨areaIndex (0,1,7),true,(73539/500000)⟩,
   ⟨areaIndex (0,1,7),false,(253477/1000000)⟩, ⟨areaIndex (3,7,9),true,(120923/1000000)⟩, ⟨areaIndex (1,4,7),false,(413431/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(100867/1000000)⟩, ⟨areaIndex (0,4,7),false,(462809/1000000)⟩, ⟨areaIndex (3,4,5),false,(139463/250000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[134, 149, 15, 41, 169, 83],⟨areaIndex (3,4,8),true,(13573/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,4,5, false⟩,[135, 150, 16, 42, 167, 14],⟨areaIndex (4,5,8),true,(19077/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,8, false⟩,[135, 150, 78, 33, 20, 157, 155],⟨areaIndex (3,7,8),true,(62471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,4, true⟩,[19, 40, 79, 165, 189, 47, 61],⟨areaIndex (0,4,7),true,(158613/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[20, 41, 80, 166, 130, 7, 59],⟨areaIndex (0,5,7),true,(81557/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[21, 42, 81, 167, 53, 48, 62],⟨areaIndex (1,4,7),true,(56059/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[22, 43, 82, 168, 7, 173],⟨areaIndex (2,3,7),false,(51849/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[23, 44, 83, 169, 48, 170],⟨areaIndex (2,4,7),true,(2367/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,7,9, false⟩,[19, 6, 163, 7, 15, 20, 156],⟨areaIndex (7,8,9),true,(27079/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,1, false⟩,[29, 160, 6, 8, 65, 197, 14],⟨areaIndex (0,1,8),true,(83257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,0,3, true⟩,[27, 1, 159, 161, 153, 194, 31],⟨areaIndex (0,3,8),false,(48239/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,3, true⟩,[28, 2, 160, 162, 146, 4, 178],⟨areaIndex (2,3,8),false,(15823/31250)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(15823/31250)⟩, ⟨areaIndex (0,3,8),false,(48239/125000)⟩, ⟨areaIndex (0,1,8),true,(83257/500000)⟩,
   ⟨areaIndex (7,8,9),true,(27079/200000)⟩, ⟨areaIndex (2,4,7),true,(2367/12500)⟩, ⟨areaIndex (2,3,7),false,(51849/200000)⟩,
   ⟨areaIndex (1,4,7),true,(56059/200000)⟩, ⟨areaIndex (0,5,7),true,(81557/500000)⟩, ⟨areaIndex (0,4,7),true,(158613/500000)⟩,
   ⟨areaIndex (3,7,8),true,(62471/500000)⟩, ⟨areaIndex (4,5,8),true,(19077/200000)⟩, ⟨areaIndex (3,4,8),true,(13573/125000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[29, 3, 161, 163, 4, 175],⟨areaIndex (2,4,8),true,(192199/1000000)⟩⟩, .regular ⟨.polynomial 52,[37, 164],⟨areaIndex (0,4,9),true,(75371/100000)⟩⟩,
   .regular ⟨.polynomial 71,[37, 165],⟨areaIndex (1,3,4),true,(363509/500000)⟩⟩, .regular ⟨.polynomial 53,[38, 166],⟨areaIndex (1,4,9),true,(363509/500000)⟩⟩,
   .regular ⟨.polynomial 54,[21, 200, 188],⟨areaIndex (0,1,3),true,(166539/500000)⟩⟩, .regular ⟨.polynomial 72,[41, 195, 8],⟨areaIndex (0,8,9),true,(76451/200000)⟩⟩,
   .regular ⟨.polynomial 73,[44, 180, 15],⟨areaIndex (2,3,8),true,(348013/1000000)⟩⟩, .regular ⟨.polynomial 3,[153, 11, 95],⟨areaIndex (4,7,9),false,(418183/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[154, 7, 169],⟨areaIndex (2,8,9),false,(239779/500000)⟩⟩, .regular ⟨.polynomial 57,[20, 18, 172],⟨areaIndex (3,4,7),true,(163263/500000)⟩⟩,
   .regular ⟨.polynomial 58,[173, 171, 13],⟨areaIndex (4,7,9),true,(64279/200000)⟩⟩, .regular ⟨.polynomial 74,[213, 9, 211, 59, 69],⟨areaIndex (0,1,9),true,(70767/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(70767/500000)⟩, ⟨areaIndex (4,7,9),true,(64279/200000)⟩, ⟨areaIndex (3,4,7),true,(163263/500000)⟩,
   ⟨areaIndex (2,8,9),false,(239779/500000)⟩, ⟨areaIndex (4,7,9),false,(418183/1000000)⟩, ⟨areaIndex (2,3,8),true,(348013/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(76451/200000)⟩, ⟨areaIndex (0,1,3),true,(166539/500000)⟩, ⟨areaIndex (1,4,9),true,(363509/500000)⟩,
   ⟨areaIndex (1,3,4),true,(363509/500000)⟩, ⟨areaIndex (0,4,9),true,(75371/100000)⟩, ⟨areaIndex (2,4,8),true,(192199/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 75,[214, 19, 211, 58, 30],⟨areaIndex (0,2,5),true,(28809/250000)⟩⟩, .regular ⟨.polynomial 6,[215, 9, 213, 199, 47],⟨areaIndex (1,2,4),true,(92391/500000)⟩⟩,
   .regular ⟨.polynomial 76,[9, 197, 213, 11, 54],⟨areaIndex (0,1,4),true,(13429/100000)⟩⟩, .regular ⟨.polynomial 77,[1, 189, 36, 14, 31],⟨areaIndex (1,2,8),true,(63299/500000)⟩⟩,
   .regular ⟨.polynomial 9,[15, 104, 191, 190, 7],⟨areaIndex (2,4,7),true,(39519/200000)⟩⟩, .regular ⟨.polynomial 78,[2, 192, 15, 3, 166],⟨areaIndex (0,2,4),true,(6677/25000)⟩⟩,
   .regular ⟨.polynomial 12,[26, 179, 16, 181, 10],⟨areaIndex (0,4,8),true,(119083/500000)⟩⟩, .regular ⟨.polynomial 14,[25, 180, 15, 182, 11],⟨areaIndex (1,4,8),true,(224017/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[201, 181, 19, 115, 166],⟨areaIndex (3,4,8),true,(110109/1000000)⟩⟩, .regular ⟨.polynomial 17,[4, 182, 196, 184, 13],⟨areaIndex (2,4,8),true,(99141/500000)⟩⟩,
   .regular ⟨.polynomial 79,[39, 11, 212, 28, 44],⟨areaIndex (1,7,9),true,(158461/1000000)⟩⟩, .regular ⟨.polynomial 18,[219, 12, 213, 13, 45],⟨areaIndex (3,7,9),true,(130197/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(130197/1000000)⟩, ⟨areaIndex (1,7,9),true,(158461/1000000)⟩, ⟨areaIndex (2,4,8),true,(99141/500000)⟩,
   ⟨areaIndex (3,4,8),true,(110109/1000000)⟩, ⟨areaIndex (1,4,8),true,(224017/1000000)⟩, ⟨areaIndex (0,4,8),true,(119083/500000)⟩,
   ⟨areaIndex (0,2,4),true,(6677/25000)⟩, ⟨areaIndex (2,4,7),true,(39519/200000)⟩, ⟨areaIndex (1,2,8),true,(63299/500000)⟩,
   ⟨areaIndex (0,1,4),true,(13429/100000)⟩, ⟨areaIndex (1,2,4),true,(92391/500000)⟩, ⟨areaIndex (0,2,5),true,(28809/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[198, 13, 112, 187, 40],⟨areaIndex (7,8,9),true,(77041/500000)⟩⟩, .regular ⟨.polynomial 80,[18, 188, 199, 4, 37],⟨areaIndex (3,7,8),true,(147487/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[14, 201, 24, 212, 175],⟨areaIndex (0,2,9),true,(9669/50000)⟩⟩, .regular ⟨.polynomial 81,[213, 16, 4, 202, 176],⟨areaIndex (2,7,9),true,(32137/200000)⟩⟩,
   .regular ⟨.polynomial 65,[14, 22, 203, 30, 214, 9, 177],⟨areaIndex (0,2,8),true,(239363/1000000)⟩⟩, .regular ⟨.polynomial 24,[192, 2, 203, 27, 7, 219, 43],⟨areaIndex (2,4,7),true,(98801/500000)⟩⟩,
   .regular ⟨.polynomial 28,[19, 1, 220, 8, 28, 204, 21],⟨areaIndex (0,4,7),true,(345037/1000000)⟩⟩, .regular ⟨.polynomial 29,[20, 15, 8, 9, 27, 205, 22],⟨areaIndex (1,4,7),true,(36419/125000)⟩⟩,
   .regular ⟨.polynomial 82,[234, 8, 218, 228, 5, 216, 37],⟨areaIndex (0,1,9),true,(467/3125)⟩⟩, .regular ⟨.polynomial 30,[19, 9, 208, 217, 219, 23, 182],⟨areaIndex (2,3,7),true,(136679/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[16, 201, 228, 27, 21, 13, 35],⟨areaIndex (2,4,5),true,(181109/1000000)⟩⟩, .regular ⟨.polynomial 84,[237, 24, 221, 4, 2, 5, 55],⟨areaIndex (0,2,9),true,(221337/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(221337/1000000)⟩, ⟨areaIndex (2,4,5),true,(181109/1000000)⟩, ⟨areaIndex (2,3,7),true,(136679/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(467/3125)⟩, ⟨areaIndex (1,4,7),true,(36419/125000)⟩, ⟨areaIndex (0,4,7),true,(345037/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(98801/500000)⟩, ⟨areaIndex (0,2,8),true,(239363/1000000)⟩, ⟨areaIndex (2,7,9),true,(32137/200000)⟩,
   ⟨areaIndex (0,2,9),true,(9669/50000)⟩, ⟨areaIndex (3,7,8),true,(147487/1000000)⟩, ⟨areaIndex (7,8,9),true,(77041/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 32,[18, 11, 34, 210, 0, 199, 182],⟨areaIndex (0,7,8),true,(172383/1000000)⟩⟩, .regular ⟨.polynomial 34,[194, 35, 186],⟨areaIndex (0,1,9),false,(410421/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[6, 15, 27],⟨areaIndex (1,4,9),true,(96401/125000)⟩⟩, .regular ⟨.polynomial 42,[5, 213, 13],⟨areaIndex (2,3,8),true,(188583/500000)⟩⟩,
   .regular ⟨.polynomial 43,[18, 186, 201],⟨areaIndex (2,8,9),false,(18939/40000)⟩⟩, .regular ⟨.polynomial 44,[215, 13, 16],⟨areaIndex (2,8,9),true,(407767/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[216, 1, 17],⟨areaIndex (2,7,9),false,(226393/1000000)⟩⟩, .regular ⟨.polynomial 70,[206, 204, 18],⟨areaIndex (4,7,9),true,(170041/500000)⟩⟩,
   .regular ⟨.polynomial 51,[9],⟨areaIndex (2,3,4),false,(818891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,4, false⟩,[198, 1, 235, 14, 198],⟨areaIndex (0,4,7),false,(88279/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[199, 2, 236, 15, 248, 32, 232],⟨areaIndex (1,2,7),true,(2569/25000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,1,4, false⟩,[196, 3, 24, 15, 196],⟨areaIndex (1,4,7),false,(74373/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(74373/200000)⟩, ⟨areaIndex (1,2,7),true,(2569/25000)⟩, ⟨areaIndex (0,4,7),false,(88279/200000)⟩,
   ⟨areaIndex (2,3,4),false,(818891/1000000)⟩, ⟨areaIndex (4,7,9),true,(170041/500000)⟩, ⟨areaIndex (2,7,9),false,(226393/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(407767/1000000)⟩, ⟨areaIndex (2,8,9),false,(18939/40000)⟩, ⟨areaIndex (2,3,8),true,(188583/500000)⟩,
   ⟨areaIndex (1,4,9),true,(96401/125000)⟩, ⟨areaIndex (0,1,9),false,(410421/1000000)⟩, ⟨areaIndex (0,7,8),true,(172383/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,4), 7,2,4, false⟩,[197, 4, 25, 16, 34, 194],⟨areaIndex (2,4,7),false,(254531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,2,9, false⟩,[198, 5, 26, 17, 235, 224],⟨areaIndex (2,7,9),true,(162681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,1, false⟩,[5, 29, 28, 10, 252, 45, 35],⟨areaIndex (0,1,8),true,(42537/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[51, 25, 225, 17, 253, 46, 0],⟨areaIndex (0,1,7),true,(987/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[198, 8, 2, 22, 198],⟨areaIndex (4,7,9),false,(202237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,4, true⟩,[12, 28, 3, 227, 39, 33, 14],⟨areaIndex (1,4,7),true,(39181/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[13, 29, 4, 228, 32, 229],⟨areaIndex (2,4,7),true,(204443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,0,7, true⟩,[2, 30, 216, 218, 9, 245],⟨areaIndex (0,7,8),false,(108517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,1,7, true⟩,[3, 31, 217, 219, 8, 33],⟨areaIndex (1,7,8),false,(82213/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[4, 32, 218, 220, 2, 232],⟨areaIndex (2,4,8),true,(206577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,9, true⟩,[5, 33, 219, 221, 204, 15],⟨areaIndex (2,8,9),false,(465133/1000000)⟩⟩, .regular ⟨.polynomial 86,[5, 36, 15],⟨areaIndex (1,4,9),true,(811991/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(811991/1000000)⟩, ⟨areaIndex (2,8,9),false,(465133/1000000)⟩, ⟨areaIndex (2,4,8),true,(206577/1000000)⟩,
   ⟨areaIndex (1,7,8),false,(82213/500000)⟩, ⟨areaIndex (0,7,8),false,(108517/500000)⟩, ⟨areaIndex (2,4,7),true,(204443/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(39181/125000)⟩, ⟨areaIndex (4,7,9),false,(202237/500000)⟩, ⟨areaIndex (0,1,7),true,(987/6250)⟩,
   ⟨areaIndex (0,1,8),true,(42537/250000)⟩, ⟨areaIndex (2,7,9),true,(162681/1000000)⟩, ⟨areaIndex (2,4,7),false,(254531/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 86,[209, 6, 16],⟨areaIndex (1,7,9),false,(108439/500000)⟩⟩, .regular ⟨.polynomial 4,[3, 19, 222],⟨areaIndex (2,4,9),true,(44209/62500)⟩⟩,
   .regular ⟨.polynomial 87,[3, 236, 37],⟨areaIndex (2,7,9),false,(218051/1000000)⟩⟩, .regular ⟨.polynomial 6,[265, 3, 48, 249, 25],⟨areaIndex (1,2,4),true,(26803/125000)⟩⟩,
   .regular ⟨.polynomial 9,[6, 14, 2, 238, 5],⟨areaIndex (2,4,7),true,(106839/500000)⟩⟩, .regular ⟨.polynomial 13,[1, 21, 5, 0, 211],⟨areaIndex (1,4,7),true,(80557/250000)⟩⟩,
   .regular ⟨.polynomial 88,[14, 240, 29, 19, 9],⟨areaIndex (0,2,7),true,(197053/1000000)⟩⟩, .regular ⟨.polynomial 79,[15, 23, 257, 1, 6],⟨areaIndex (0,4,7),true,(192903/500000)⟩⟩,
   .regular ⟨.polynomial 89,[1, 231, 0, 242, 12],⟨areaIndex (2,4,7),true,(249757/1000000)⟩⟩, .regular ⟨.polynomial 89,[13, 20, 2, 232, 243],⟨areaIndex (0,4,7),false,(198473/500000)⟩⟩,
   .regular ⟨.polynomial 90,[3, 26, 260, 1, 7],⟨areaIndex (0,4,7),true,(82771/200000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(82771/200000)⟩, ⟨areaIndex (0,4,7),false,(198473/500000)⟩, ⟨areaIndex (2,4,7),true,(249757/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(192903/500000)⟩, ⟨areaIndex (0,2,7),true,(197053/1000000)⟩, ⟨areaIndex (1,4,7),true,(80557/250000)⟩,
   ⟨areaIndex (2,4,7),true,(106839/500000)⟩, ⟨areaIndex (1,2,4),true,(26803/125000)⟩, ⟨areaIndex (2,7,9),false,(218051/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(44209/62500)⟩, ⟨areaIndex (1,7,9),false,(108439/500000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 1)
    (index := areaIndex (0,4,7)) (low := (82771/200000))
    (high := (198473/500000)) hb18
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmppmmppStage0
