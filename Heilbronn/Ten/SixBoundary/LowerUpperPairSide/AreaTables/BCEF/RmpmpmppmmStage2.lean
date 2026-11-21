module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage BC_EF/rmpmpmppmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((80483/500000),(310453/500000)), ((110839/1000000),(201211/500000)), ((252061/500000),(881577/1000000)), ((609567/1000000),(907/1000)), ((110839/1000000),(169873/250000)), ((609567/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((87849/250000),(380063/500000)), ((140791/1000000),(123007/250000)), ((65457/200000),(907/1000)), ((207889/500000),(109571/125000)), ((71/100),(1)), ((7541/62500),(518803/1000000))]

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
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) false, Bracket.fact (4,8,9) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(180661028303/250000000000)⟩, ⟨areaIndex (3,7,9),false,(15938308243/31250000000)⟩, ⟨areaIndex (3,5,9),false,(406657/500000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (2,5,9),false,(378709002983/500000000000)⟩, ⟨areaIndex (2,4,9),false,(699914400249/1000000000000)⟩,
   ⟨areaIndex (2,4,5),false,(151678530561/200000000000)⟩, ⟨areaIndex (2,3,9),false,(24370668127/62500000000)⟩, ⟨areaIndex (2,3,4),false,(852585681/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(946664605717/1000000000000)⟩, ⟨areaIndex (1,3,9),false,(87398302173/125000000000)⟩, ⟨areaIndex (1,3,5),false,(989691973/1000000000)⟩,
   ⟨areaIndex (1,2,4),false,(385369/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (0,5,9),false,(419517/500000)⟩,
   ⟨areaIndex (0,4,9),false,(21660608063/25000000000)⟩, ⟨areaIndex (0,3,9),false,(98293/125000)⟩, ⟨areaIndex (0,3,5),false,(419517/500000)⟩,
   ⟨areaIndex (0,2,9),false,(284716815717/500000000000)⟩, ⟨areaIndex (0,2,5),false,(369836538309/500000000000)⟩, ⟨areaIndex (0,2,4),false,(84904818589/100000000000)⟩,
   ⟨areaIndex (0,2,3),false,(436559945119/500000000000)⟩, ⟨areaIndex (0,1,9),false,(609589005583/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(184009129917/250000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(110839/1000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(609567/1000000)⟩, ⟨areaIndex (1,3,4),true,(34627551/100000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(280473734417/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,3),true,(193557816661/500000000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(110839/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(210688486239/1000000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (180661028303/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,7,9) true false
      [((1),[8, 13]), ((-1),[3, 8]), ((-1),[13]), ((-1),[9, 12]), ((1),[9]), ((1),[3, 12])] (15938308243/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (406657/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (3,4,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.right_cap_ceilings.2
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (378709002983/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (699914400249/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (151678530561/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (24370668127/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (852585681/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (946664605717/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (87398302173/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (989691973/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (385369/500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[5, 12]), ((-1),[0, 12])] (419517/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (21660608063/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (98293/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (419517/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (284716815717/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (369836538309/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (84904818589/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (436559945119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (609589005583/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (184009129917/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (110839/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (609567/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (34627551/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (280473734417/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (193557816661/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110839/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (210688486239/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 2 4 7

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 7 0 3 4 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 9 0 2 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 8 1 3 5 9

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 4 8 2 3 5 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 7 9 0 1 3 5

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 8 9 2 3 4 5

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .affine (0,2,4,7)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (1,2,3,7)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,3,4,8)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,4,5,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (2,5,7,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (3,5,8,9)

def clause18 : Clause := [(relation18.index facts false).getD []]

def terms19 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation23 : Relation := .fan (0,1,9) 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .fan (0,2,4) 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (0,2,8) 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (0,3,5) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (1,3,9) 7

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .fan (1,5,9) 7

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .fan (2,3,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (3,4,7) 8

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .plucker ⟨1,0,3,5,9⟩

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 4 0 3 5 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 2 5 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 3 5 0 2 4 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 7 9 0 2 3 5

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (0,3,4,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (0,3,5,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (1,2,4,7)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (1,5,7,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,4) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,5,8) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .six 3 8 0 1 5 9

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .affine (1,3,4,8)

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨5,2,3,4,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 3 7 0 1 5 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 4 7 2 3 5 9

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (0,2,3,7)

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .affine (2,3,5,8)

def clause56 : Clause := [(relation56.index facts true).getD []]

def terms57 : SignedPoly := [((-1),[(1,3,9),(0,1,9)]), ((120409/62500),[(1,3,9)]), ((-120409/62500),[(0,3,9)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := by
      have hp := pentagon_convex_of_signs hs (a := 9) (b := 3)
        (c := 4) (d := 0) (e := 1) (by decide +kernel)
      have he0 := UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he0
      rw [← signed_areaVars_index (3,4,9) true hs (by decide) (by decide +kernel)] at he0
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he0
      have h0 : ((66/125) : ℝ)^2 ≤ sarea (W 9) (W 3) (W 4) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he0]
      have he1 := UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
      simp [Endpoint.Holds] at he1
      rw [← signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)] at he1
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he1
      have h1 : ((66/125) : ℝ)^2 ≤ sarea (W 3) (W 4) (W 0) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he1]
      have he2 := box_seed hbox hs (0,1,4) true true
          [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (110839/1000000) (by decide) (by decide +kernel) (by decide +kernel)
          (by
            norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
            all_goals ring)
          (by decide +kernel)
      simp [Endpoint.Holds] at he2
      rw [← signed_areaVars_index (0,1,4) true hs (by decide) (by decide +kernel)] at he2
      norm_num [pointAt,cloud,Bracket.eval,sgArea,sarea] at he2
      have h2 : ((83/250) : ℝ)^2 ≤ sarea (W 4) (W 0) (W 1) := by
        norm_num [pointAt,cloud,sarea]
        linarith only [he2]
      exact PentagonSupport.ear_product_bound hp (u := (66/125)) (v := (66/125))
        (w := (83/250)) (g := (0)) h0 h1 h2 (by norm_num) (fun hd => hd.le)
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   clause19_holds S hs,
   clause20_holds S hs,
   clause21_holds S hs,
   clause22_holds S hs,
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   clause57_holds S hbox hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[67, 55, 64, 57, 23],⟨areaIndex (0,5,9),true,(117507/1000000)⟩⟩, .regular ⟨.polynomial 1,[71, 46, 68, 50, 24],⟨areaIndex (1,2,5),true,(7017/62500)⟩⟩,
   .regular ⟨.polynomial 2,[42, 37, 41, 38, 8],⟨areaIndex (2,3,7),true,(29829/250000)⟩⟩, .regular ⟨.polynomial 3,[66, 31, 59, 42, 20],⟨areaIndex (2,3,8),true,(14979/125000)⟩⟩,
   .regular ⟨.polynomial 4,[71, 43, 61, 2, 15],⟨areaIndex (0,2,5),true,(3027/31250)⟩⟩, .regular ⟨.polynomial 5,[67, 49, 41, 74, 66, 51, 18],⟨areaIndex (0,4,7),true,(112023/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[43, 50, 41, 52, 42, 51, 19],⟨areaIndex (4,5,7),true,(41369/250000)⟩⟩, .regular ⟨.polynomial 7,[65, 48, 36, 73, 59, 51, 23],⟨areaIndex (1,4,7),true,(19833/200000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 72, 65, 55, 3, 51, 29],⟨areaIndex (1,5,9),true,(282433/1000000)⟩⟩, .regular ⟨.polynomial 9,[54, 33, 0, 39, 52, 34, 11],⟨areaIndex (1,4,8),true,(1339/10000)⟩⟩,
   .regular ⟨.polynomial 10,[49, 34, 44, 40, 48, 35, 12],⟨areaIndex (2,4,8),true,(121893/1000000)⟩⟩, .regular ⟨.polynomial 11,[56, 61, 68, 52, 78, 38, 34],⟨areaIndex (5,7,9),true,(124023/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(124023/1000000)⟩, ⟨areaIndex (2,4,8),true,(121893/1000000)⟩, ⟨areaIndex (1,4,8),true,(1339/10000)⟩,
   ⟨areaIndex (1,5,9),true,(282433/1000000)⟩, ⟨areaIndex (1,4,7),true,(19833/200000)⟩, ⟨areaIndex (4,5,7),true,(41369/250000)⟩,
   ⟨areaIndex (0,4,7),true,(112023/1000000)⟩, ⟨areaIndex (0,2,5),true,(3027/31250)⟩, ⟨areaIndex (2,3,8),true,(14979/125000)⟩,
   ⟨areaIndex (2,3,7),true,(29829/250000)⟩, ⟨areaIndex (1,2,5),true,(7017/62500)⟩, ⟨areaIndex (0,5,9),true,(117507/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[43, 44, 49, 38, 51, 36, 20],⟨areaIndex (5,8,9),true,(116279/1000000)⟩⟩, .regular ⟨.polynomial 13,[74, 7, 49],⟨areaIndex (0,2,4),true,(298023/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[62, 58, 11],⟨areaIndex (1,2,3),true,(76329/250000)⟩⟩, .regular ⟨.polynomial 15,[11, 4, 45],⟨areaIndex (2,3,4),true,(13389/40000)⟩⟩,
   .regular ⟨.polynomial 16,[52, 51, 9],⟨areaIndex (2,4,5),true,(87869/250000)⟩⟩, .regular ⟨.polynomial 17,[52, 50, 5],⟨areaIndex (2,5,9),true,(310023/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 44, 5],⟨areaIndex (3,5,9),true,(302279/1000000)⟩⟩, .regular ⟨.polynomial 19,[4],⟨areaIndex (1,2,5),true,(76329/250000)⟩⟩,
   .regular ⟨.polynomial 20,[51],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 20,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(26611/40000)⟩⟩, .regular ⟨.polynomial 21,[6],⟨areaIndex (2,3,4),false,(162131/250000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(162131/250000)⟩, ⟨areaIndex (2,4,5),false,(26611/40000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(76329/250000)⟩, ⟨areaIndex (3,5,9),true,(302279/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(310023/1000000)⟩, ⟨areaIndex (2,4,5),true,(87869/250000)⟩, ⟨areaIndex (2,3,4),true,(13389/40000)⟩,
   ⟨areaIndex (1,2,3),true,(76329/250000)⟩, ⟨areaIndex (0,2,4),true,(298023/1000000)⟩, ⟨areaIndex (5,8,9),true,(116279/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[46, 65, 74, 90, 77, 14, 48],⟨areaIndex (4,7,8),true,(99239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,1,9, true⟩,[43, 58, 75, 86, 47, 72],⟨areaIndex (1,7,9),false,(98821/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[44, 59, 76, 87, 83, 65, 7],⟨areaIndex (3,5,7),true,(350579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[45, 60, 77, 88, 83, 23, 53],⟨areaIndex (3,7,8),true,(48691/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[45, 56, 79, 84, 87, 66, 10],⟨areaIndex (2,8,9),true,(137671/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[42, 26, 73, 77, 97, 15, 87],⟨areaIndex (0,4,7),true,(158457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[43, 27, 74, 78, 95, 90, 86],⟨areaIndex (0,7,8),true,(4717/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,3,9, true⟩,[43, 67, 23, 79, 74, 69, 60],⟨areaIndex (3,7,9),true,(68943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,5, true⟩,[42, 0, 73, 76, 99, 89, 31],⟨areaIndex (0,5,7),true,(120999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[12, 6, 68, 30, 13, 78],⟨areaIndex (1,5,7),true,(36103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[11, 27, 69, 70, 18, 73],⟨areaIndex (2,3,7),true,(143807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[12, 28, 70, 71, 11, 13],⟨areaIndex (3,4,7),false,(15937/31250)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(15937/31250)⟩, ⟨areaIndex (2,3,7),true,(143807/1000000)⟩, ⟨areaIndex (1,5,7),true,(36103/200000)⟩,
   ⟨areaIndex (0,5,7),true,(120999/1000000)⟩, ⟨areaIndex (3,7,9),true,(68943/500000)⟩, ⟨areaIndex (0,7,8),true,(4717/40000)⟩,
   ⟨areaIndex (0,4,7),true,(158457/1000000)⟩, ⟨areaIndex (2,8,9),true,(137671/1000000)⟩, ⟨areaIndex (3,7,8),true,(48691/500000)⟩,
   ⟨areaIndex (3,5,7),true,(350579/1000000)⟩, ⟨areaIndex (1,7,9),false,(98821/250000)⟩, ⟨areaIndex (4,7,8),true,(99239/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[13, 29, 71, 72, 15, 67],⟨areaIndex (3,5,7),false,(320209/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[14, 30, 72, 73, 75, 66, 18],⟨areaIndex (3,7,9),true,(4633/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[42, 26, 71, 73, 108, 105, 102],⟨areaIndex (0,1,7),true,(57919/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,0,5, true⟩,[3, 14, 11, 69, 96, 93, 6],⟨areaIndex (0,5,8),true,(1343/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[43, 64, 66, 70, 109, 108, 104],⟨areaIndex (0,1,8),true,(146753/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[44, 65, 67, 71, 80, 24, 23],⟨areaIndex (2,5,8),true,(367033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[45, 66, 68, 72, 7, 78, 75],⟨areaIndex (2,7,8),true,(3119/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[46, 67, 69, 73, 16, 36, 31],⟨areaIndex (5,7,8),true,(159937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[7, 0, 16, 72, 83, 9],⟨areaIndex (2,3,8),true,(31603/250000)⟩⟩, .regular ⟨.polynomial 22,[2, 17],⟨areaIndex (2,3,5),true,(17601/25000)⟩⟩,
   .regular ⟨.polynomial 23,[7, 96, 87],⟨areaIndex (0,1,9),true,(150919/500000)⟩⟩, .regular ⟨.polynomial 24,[108, 17, 83],⟨areaIndex (0,2,4),true,(344457/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(344457/1000000)⟩, ⟨areaIndex (0,1,9),true,(150919/500000)⟩, ⟨areaIndex (2,3,5),true,(17601/25000)⟩,
   ⟨areaIndex (2,3,8),true,(31603/250000)⟩, ⟨areaIndex (5,7,8),true,(159937/1000000)⟩, ⟨areaIndex (2,7,8),true,(3119/31250)⟩,
   ⟨areaIndex (2,5,8),true,(367033/1000000)⟩, ⟨areaIndex (0,1,8),true,(146753/1000000)⟩, ⟨areaIndex (0,5,8),true,(1343/10000)⟩,
   ⟨areaIndex (0,1,7),true,(57919/500000)⟩, ⟨areaIndex (3,7,9),true,(4633/31250)⟩, ⟨areaIndex (3,5,7),false,(320209/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 25,[109, 17, 5],⟨areaIndex (0,2,8),true,(310733/1000000)⟩⟩, .regular ⟨.polynomial 26,[105, 9, 77],⟨areaIndex (0,3,5),true,(3203/10000)⟩⟩,
   .regular ⟨.polynomial 27,[94, 91, 12],⟨areaIndex (1,3,9),true,(20891/62500)⟩⟩, .regular ⟨.polynomial 28,[17, 92, 39],⟨areaIndex (1,5,9),true,(198769/500000)⟩⟩,
   .regular ⟨.polynomial 29,[7, 41, 82],⟨areaIndex (2,3,4),true,(68261/200000)⟩⟩, .regular ⟨.polynomial 30,[83, 25, 28],⟨areaIndex (3,4,7),true,(289621/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[121, 3, 7, 99, 63],⟨areaIndex (0,1,3),true,(227193/1000000)⟩⟩, .regular ⟨.polynomial 2,[2, 90, 9, 91, 32],⟨areaIndex (2,3,7),true,(14613/100000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 28, 0, 84, 19],⟨areaIndex (2,3,8),true,(128277/1000000)⟩⟩, .regular ⟨.polynomial 4,[124, 11, 7, 37, 68],⟨areaIndex (0,2,5),true,(20621/125000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 102, 93, 104, 94, 103, 71],⟨areaIndex (4,5,7),true,(43797/250000)⟩⟩, .regular ⟨.polynomial 33,[9, 48, 87, 11, 115, 42, 35],⟨areaIndex (0,5,8),true,(4/25)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(4/25)⟩, ⟨areaIndex (4,5,7),true,(43797/250000)⟩, ⟨areaIndex (0,2,5),true,(20621/125000)⟩,
   ⟨areaIndex (2,3,8),true,(128277/1000000)⟩, ⟨areaIndex (2,3,7),true,(14613/100000)⟩, ⟨areaIndex (0,1,3),true,(227193/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(289621/1000000)⟩, ⟨areaIndex (2,3,4),true,(68261/200000)⟩, ⟨areaIndex (1,5,9),true,(198769/500000)⟩,
   ⟨areaIndex (1,3,9),true,(20891/62500)⟩, ⟨areaIndex (0,3,5),true,(3203/10000)⟩, ⟨areaIndex (0,2,8),true,(310733/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[106, 95, 6, 40, 104, 43, 39],⟨areaIndex (1,4,7),true,(169037/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 89, 50, 11, 12, 92, 40],⟨areaIndex (0,4,8),true,(55113/500000)⟩⟩,
   .regular ⟨.polynomial 9,[107, 86, 10, 92, 11, 87, 64],⟨areaIndex (1,4,8),true,(7669/50000)⟩⟩, .regular ⟨.polynomial 10,[17, 87, 45, 93, 101, 88, 65],⟨areaIndex (2,4,8),true,(126589/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[18, 114, 14, 97, 6, 26, 85],⟨areaIndex (5,7,9),true,(68559/500000)⟩⟩, .regular ⟨.polynomial 12,[96, 36, 48, 91, 19, 89, 41],⟨areaIndex (5,8,9),true,(85553/500000)⟩⟩,
   .regular ⟨.polynomial 37,[122, 4, 96],⟨areaIndex (0,3,4),true,(148113/500000)⟩⟩, .regular ⟨.polynomial 38,[123, 7, 95],⟨areaIndex (0,3,5),true,(173/500)⟩⟩,
   .regular ⟨.polynomial 14,[116, 112, 12],⟨areaIndex (1,2,3),true,(33213/100000)⟩⟩, .regular ⟨.polynomial 39,[117, 8, 105],⟨areaIndex (1,2,4),true,(355037/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[36, 111, 5],⟨areaIndex (1,5,9),true,(410633/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 7, 101],⟨areaIndex (2,3,4),true,(173933/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(173933/500000)⟩, ⟨areaIndex (1,5,9),true,(410633/1000000)⟩, ⟨areaIndex (1,2,4),true,(355037/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(33213/100000)⟩, ⟨areaIndex (0,3,5),true,(173/500)⟩, ⟨areaIndex (0,3,4),true,(148113/500000)⟩,
   ⟨areaIndex (5,8,9),true,(85553/500000)⟩, ⟨areaIndex (5,7,9),true,(68559/500000)⟩, ⟨areaIndex (2,4,8),true,(126589/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(7669/50000)⟩, ⟨areaIndex (0,4,8),true,(55113/500000)⟩, ⟨areaIndex (1,4,7),true,(169037/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[108, 107, 13],⟨areaIndex (2,4,5),true,(90297/250000)⟩⟩, .regular ⟨.polynomial 17,[108, 106, 8],⟨areaIndex (2,5,9),true,(161559/500000)⟩⟩,
   .regular ⟨.polynomial 18,[102, 100, 8],⟨areaIndex (3,5,9),true,(178553/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(33213/100000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(326067/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(159703/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[100, 119, 128, 39, 16, 15, 102],⟨areaIndex (4,7,8),true,(104839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[97, 112, 129, 140, 11, 33, 4],⟨areaIndex (3,5,7),true,(25393/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[98, 113, 130, 141, 136, 23, 106],⟨areaIndex (3,7,8),true,(98761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[99, 114, 131, 142, 21, 39, 15],⟨areaIndex (5,7,8),true,(97813/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[99, 110, 22, 138, 43, 126, 48],⟨areaIndex (1,7,8),true,(105231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,9, false⟩,[100, 111, 23, 139, 36, 32, 12],⟨areaIndex (1,8,9),true,(160039/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(160039/500000)⟩, ⟨areaIndex (1,7,8),true,(105231/1000000)⟩, ⟨areaIndex (5,7,8),true,(97813/500000)⟩,
   ⟨areaIndex (3,7,8),true,(98761/1000000)⟩, ⟨areaIndex (3,5,7),true,(25393/62500)⟩, ⟨areaIndex (4,7,8),true,(104839/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(159703/250000)⟩, ⟨areaIndex (2,4,5),false,(326067/500000)⟩, ⟨areaIndex (1,2,5),true,(33213/100000)⟩,
   ⟨areaIndex (3,5,9),true,(178553/500000)⟩, ⟨areaIndex (2,5,9),true,(161559/500000)⟩, ⟨areaIndex (2,4,5),true,(90297/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[101, 112, 24, 140, 143, 122, 10],⟨areaIndex (2,8,9),true,(139123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[98, 29, 129, 133, 153, 37, 18],⟨areaIndex (0,4,7),true,(41747/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[99, 30, 130, 134, 45, 37, 142],⟨areaIndex (0,7,8),true,(26699/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[99, 123, 26, 135, 3, 2, 111],⟨areaIndex (7,8,9),true,(26103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[67, 8, 123, 32, 12, 133],⟨areaIndex (1,5,7),true,(211279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 30, 124, 125, 19, 13],⟨areaIndex (1,2,7),true,(24499/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 31, 125, 126, 18, 44],⟨areaIndex (2,3,7),true,(15001/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 32, 126, 127, 70, 122],⟨areaIndex (3,5,7),false,(317523/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 33, 127, 128, 130, 121, 17],⟨areaIndex (3,7,9),true,(157189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[97, 28, 126, 128, 163, 160, 46],⟨areaIndex (0,1,7),true,(59321/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[97, 118, 120, 124, 39, 162, 47],⟨areaIndex (0,1,8),true,(76013/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[98, 119, 121, 125, 4, 131, 128],⟨areaIndex (2,7,8),true,(100639/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(100639/1000000)⟩, ⟨areaIndex (0,1,8),true,(76013/500000)⟩, ⟨areaIndex (0,1,7),true,(59321/500000)⟩,
   ⟨areaIndex (3,7,9),true,(157189/1000000)⟩, ⟨areaIndex (3,5,7),false,(317523/500000)⟩, ⟨areaIndex (2,3,7),true,(15001/100000)⟩,
   ⟨areaIndex (1,2,7),true,(24499/250000)⟩, ⟨areaIndex (1,5,7),true,(211279/1000000)⟩, ⟨areaIndex (7,8,9),true,(26103/200000)⟩,
   ⟨areaIndex (0,7,8),true,(26699/200000)⟩, ⟨areaIndex (0,4,7),true,(41747/250000)⟩, ⟨areaIndex (2,8,9),true,(139123/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 14, 15, 124, 50, 5],⟨areaIndex (2,3,8),true,(131459/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 16],⟨areaIndex (2,3,5),true,(113/160)⟩⟩,
   .regular ⟨.polynomial 23,[4, 148, 139],⟨areaIndex (0,1,9),true,(152321/500000)⟩⟩, .regular ⟨.polynomial 24,[160, 13, 135],⟨areaIndex (0,2,4),true,(88247/250000)⟩⟩,
   .regular ⟨.polynomial 25,[161, 13, 4],⟨areaIndex (0,2,8),true,(163567/500000)⟩⟩, .regular ⟨.polynomial 41,[11, 40, 137],⟨areaIndex (1,2,4),true,(360033/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[146, 143, 9],⟨areaIndex (1,3,9),true,(343189/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 144, 38],⟨areaIndex (1,5,9),true,(441397/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 145, 16],⟨areaIndex (1,8,9),true,(164373/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 41, 135],⟨areaIndex (2,3,4),true,(43881/125000)⟩⟩,
   .regular ⟨.polynomial 43,[141, 10, 24],⟨areaIndex (2,5,8),true,(77853/200000)⟩⟩, .regular ⟨.polynomial 30,[137, 26, 28],⟨areaIndex (3,4,7),true,(1483/5000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(1483/5000)⟩, ⟨areaIndex (2,5,8),true,(77853/200000)⟩, ⟨areaIndex (2,3,4),true,(43881/125000)⟩,
   ⟨areaIndex (1,8,9),true,(164373/500000)⟩, ⟨areaIndex (1,5,9),true,(441397/1000000)⟩, ⟨areaIndex (1,3,9),true,(343189/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(360033/1000000)⟩, ⟨areaIndex (0,2,8),true,(163567/500000)⟩, ⟨areaIndex (0,2,4),true,(88247/250000)⟩,
   ⟨areaIndex (0,1,9),true,(152321/500000)⟩, ⟨areaIndex (2,3,5),true,(113/160)⟩, ⟨areaIndex (2,3,8),true,(131459/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[175, 5, 9, 153, 117],⟨areaIndex (0,1,3),true,(57469/250000)⟩⟩, .regular ⟨.polynomial 44,[7, 144, 33, 145, 32],⟨areaIndex (1,2,7),true,(24677/250000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 145, 12, 146, 33],⟨areaIndex (2,3,7),true,(150779/1000000)⟩⟩, .regular ⟨.polynomial 32,[13, 30, 0, 139, 19],⟨areaIndex (2,3,8),true,(26383/200000)⟩⟩,
   .regular ⟨.polynomial 4,[179, 14, 44, 36, 123],⟨areaIndex (0,2,5),true,(182479/1000000)⟩⟩, .regular ⟨.polynomial 6,[40, 157, 148, 159, 149, 158, 126],⟨areaIndex (4,5,7),true,(176489/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[46, 50, 142, 14, 170, 41, 36],⟨areaIndex (0,5,8),true,(21567/125000)⟩⟩, .regular ⟨.polynomial 34,[161, 150, 7, 39, 159, 42, 94],⟨areaIndex (1,4,7),true,(3623/20000)⟩⟩,
   .regular ⟨.polynomial 35,[16, 144, 52, 48, 15, 147, 95],⟨areaIndex (0,4,8),true,(118027/1000000)⟩⟩, .regular ⟨.polynomial 9,[162, 141, 13, 147, 14, 142, 119],⟨areaIndex (1,4,8),true,(159417/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[20, 142, 44, 148, 156, 143, 120],⟨areaIndex (2,4,8),true,(128339/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 169, 51, 152, 6, 26, 140],⟨areaIndex (5,7,9),true,(144931/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(144931/1000000)⟩, ⟨areaIndex (2,4,8),true,(128339/1000000)⟩, ⟨areaIndex (1,4,8),true,(159417/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(118027/1000000)⟩, ⟨areaIndex (1,4,7),true,(3623/20000)⟩, ⟨areaIndex (0,5,8),true,(21567/125000)⟩,
   ⟨areaIndex (4,5,7),true,(176489/1000000)⟩, ⟨areaIndex (0,2,5),true,(182479/1000000)⟩, ⟨areaIndex (2,3,8),true,(26383/200000)⟩,
   ⟨areaIndex (2,3,7),true,(150779/1000000)⟩, ⟨areaIndex (1,2,7),true,(24677/250000)⟩, ⟨areaIndex (0,1,3),true,(57469/250000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 12,[151, 35, 47, 146, 22, 144, 42],⟨areaIndex (5,8,9),true,(87827/500000)⟩⟩, .regular ⟨.polynomial 37,[177, 4, 151],⟨areaIndex (0,3,4),true,(304027/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[178, 7, 150],⟨areaIndex (0,3,5),true,(44817/125000)⟩⟩, .regular ⟨.polynomial 14,[13, 167, 12],⟨areaIndex (1,2,3),true,(342487/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 8, 160],⟨areaIndex (1,2,4),true,(186429/500000)⟩⟩, .regular ⟨.polynomial 15,[13, 6, 155],⟨areaIndex (2,3,4),true,(176627/500000)⟩⟩,
   .regular ⟨.polynomial 16,[162, 161, 12],⟨areaIndex (2,4,5),true,(362489/1000000)⟩⟩, .regular ⟨.polynomial 17,[162, 160, 7],⟨areaIndex (2,5,9),true,(330931/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[156, 154, 7],⟨areaIndex (3,5,9),true,(180827/500000)⟩⟩, .regular ⟨.polynomial 19,[5],⟨areaIndex (1,2,5),true,(342487/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(323373/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(637511/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(637511/1000000)⟩, ⟨areaIndex (2,4,5),false,(323373/500000)⟩, ⟨areaIndex (1,2,5),true,(342487/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(180827/500000)⟩, ⟨areaIndex (2,5,9),true,(330931/1000000)⟩, ⟨areaIndex (2,4,5),true,(362489/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(176627/500000)⟩, ⟨areaIndex (1,2,4),true,(186429/500000)⟩, ⟨areaIndex (1,2,3),true,(342487/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(44817/125000)⟩, ⟨areaIndex (0,3,4),true,(304027/1000000)⟩, ⟨areaIndex (5,8,9),true,(87827/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[154, 173, 182, 38, 15, 14, 156],⟨areaIndex (4,7,8),true,(2139/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[151, 166, 183, 194, 10, 35, 4],⟨areaIndex (3,5,7),true,(415833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[152, 167, 184, 195, 190, 22, 160],⟨areaIndex (3,7,8),true,(19871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[153, 168, 185, 196, 20, 28, 14],⟨areaIndex (5,7,8),true,(208441/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[153, 164, 21, 192, 42, 180, 47],⟨areaIndex (1,7,8),true,(13619/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[154, 165, 22, 193, 196, 175, 9],⟨areaIndex (2,8,9),true,(139989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[151, 27, 182, 28, 206, 38, 16],⟨areaIndex (0,4,7),true,(34153/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[152, 28, 183, 29, 44, 38, 195],⟨areaIndex (0,7,8),true,(137199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[152, 176, 24, 30, 35, 2, 164],⟨areaIndex (7,8,9),true,(132489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[120, 7, 176, 30, 11, 186],⟨areaIndex (1,5,7),true,(109761/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[121, 170, 35, 30, 29, 19],⟨areaIndex (0,5,8),true,(86293/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 29, 178, 179, 18, 13],⟨areaIndex (1,2,7),true,(6429/62500)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(6429/62500)⟩, ⟨areaIndex (0,5,8),true,(86293/500000)⟩, ⟨areaIndex (1,5,7),true,(109761/500000)⟩,
   ⟨areaIndex (7,8,9),true,(132489/1000000)⟩, ⟨areaIndex (0,7,8),true,(137199/1000000)⟩, ⟨areaIndex (0,4,7),true,(34153/200000)⟩,
   ⟨areaIndex (2,8,9),true,(139989/1000000)⟩, ⟨areaIndex (1,7,8),true,(13619/125000)⟩, ⟨areaIndex (5,7,8),true,(208441/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(19871/200000)⟩, ⟨areaIndex (3,5,7),true,(415833/1000000)⟩, ⟨areaIndex (4,7,8),true,(2139/20000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[13, 30, 179, 180, 18, 46],⟨areaIndex (2,3,7),true,(152353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[14, 31, 180, 181, 124, 176],⟨areaIndex (3,5,7),false,(31639/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[15, 32, 181, 182, 184, 175, 17],⟨areaIndex (3,7,9),true,(158377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[151, 27, 180, 182, 217, 214, 48],⟨areaIndex (0,1,7),true,(59493/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,1, false⟩,[151, 172, 174, 178, 39, 216, 49],⟨areaIndex (0,1,8),true,(152761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[152, 173, 175, 179, 4, 185, 182],⟨areaIndex (2,7,8),true,(100953/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[4, 14, 15, 178, 52, 5],⟨areaIndex (2,3,8),true,(66641/500000)⟩⟩, .regular ⟨.polynomial 22,[1, 16],⟨areaIndex (2,3,5),true,(353579/500000)⟩⟩,
   .regular ⟨.polynomial 23,[4, 202, 193],⟨areaIndex (0,1,9),true,(152493/500000)⟩⟩, .regular ⟨.polynomial 24,[214, 14, 189],⟨areaIndex (0,2,4),true,(71353/200000)⟩⟩,
   .regular ⟨.polynomial 25,[215, 14, 4],⟨areaIndex (0,2,8),true,(20697/62500)⟩⟩, .regular ⟨.polynomial 26,[211, 12, 183],⟨areaIndex (0,3,5),true,(179293/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(179293/500000)⟩, ⟨areaIndex (0,2,8),true,(20697/62500)⟩, ⟨areaIndex (0,2,4),true,(71353/200000)⟩,
   ⟨areaIndex (0,1,9),true,(152493/500000)⟩, ⟨areaIndex (2,3,5),true,(353579/500000)⟩, ⟨areaIndex (2,3,8),true,(66641/500000)⟩,
   ⟨areaIndex (2,7,8),true,(100953/1000000)⟩, ⟨areaIndex (0,1,8),true,(152761/1000000)⟩, ⟨areaIndex (0,1,7),true,(59493/500000)⟩,
   ⟨areaIndex (3,7,9),true,(158377/1000000)⟩, ⟨areaIndex (3,5,7),false,(31639/50000)⟩, ⟨areaIndex (2,3,7),true,(152353/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 41,[12, 40, 192],⟨areaIndex (1,2,4),true,(188507/500000)⟩⟩, .regular ⟨.polynomial 27,[201, 198, 10],⟨areaIndex (1,3,9),true,(344377/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[16, 199, 38],⟨areaIndex (1,5,9),true,(457453/1000000)⟩⟩, .regular ⟨.polynomial 42,[22, 200, 18],⟨areaIndex (1,8,9),true,(334441/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 41, 190],⟨areaIndex (2,3,4),true,(354621/1000000)⟩⟩, .regular ⟨.polynomial 43,[196, 11, 25],⟨areaIndex (2,5,8),true,(201197/500000)⟩⟩,
   .regular ⟨.polynomial 30,[192, 27, 29],⟨areaIndex (3,4,7),true,(59861/200000)⟩⟩, .regular ⟨.polynomial 31,[230, 5, 10, 208, 172],⟨areaIndex (0,1,3),true,(46043/200000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 199, 34, 200, 33],⟨areaIndex (1,2,7),true,(103461/1000000)⟩⟩, .regular ⟨.polynomial 2,[4, 200, 13, 201, 34],⟨areaIndex (2,3,7),true,(3817/25000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 31, 0, 194, 20],⟨areaIndex (2,3,8),true,(4171/31250)⟩⟩, .regular ⟨.polynomial 4,[234, 15, 11, 37, 178],⟨areaIndex (0,2,5),true,(9527/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(9527/50000)⟩, ⟨areaIndex (2,3,8),true,(4171/31250)⟩, ⟨areaIndex (2,3,7),true,(3817/25000)⟩,
   ⟨areaIndex (1,2,7),true,(103461/1000000)⟩, ⟨areaIndex (0,1,3),true,(46043/200000)⟩, ⟨areaIndex (3,4,7),true,(59861/200000)⟩,
   ⟨areaIndex (2,5,8),true,(201197/500000)⟩, ⟨areaIndex (2,3,4),true,(354621/1000000)⟩, ⟨areaIndex (1,8,9),true,(334441/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(457453/1000000)⟩, ⟨areaIndex (1,3,9),true,(344377/1000000)⟩, ⟨areaIndex (1,2,4),true,(188507/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[0, 196, 12, 6, 147],⟨areaIndex (0,5,8),true,(1429/8000)⟩⟩, .regular ⟨.polynomial 6,[42, 213, 204, 215, 205, 214, 182],⟨areaIndex (4,5,7),true,(22083/125000)⟩⟩,
   .regular ⟨.polynomial 34,[216, 205, 7, 40, 214, 43, 149],⟨areaIndex (1,4,7),true,(46423/250000)⟩⟩, .regular ⟨.polynomial 35,[17, 199, 52, 15, 16, 202, 150],⟨areaIndex (0,4,8),true,(4851/40000)⟩⟩,
   .regular ⟨.polynomial 46,[239, 198, 13, 228, 19, 200, 186],⟨areaIndex (1,3,8),true,(47409/500000)⟩⟩, .regular ⟨.polynomial 9,[218, 197, 14, 203, 15, 198, 175],⟨areaIndex (1,4,8),true,(40347/250000)⟩⟩,
   .regular ⟨.polynomial 10,[22, 198, 46, 204, 212, 199, 176],⟨areaIndex (2,4,8),true,(16167/125000)⟩⟩, .regular ⟨.polynomial 36,[23, 225, 19, 208, 7, 28, 196],⟨areaIndex (5,7,9),true,(148079/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[207, 38, 49, 202, 24, 200, 44],⟨areaIndex (5,8,9),true,(176461/1000000)⟩⟩, .regular ⟨.polynomial 37,[233, 5, 207],⟨areaIndex (0,3,4),true,(12291/40000)⟩⟩,
   .regular ⟨.polynomial 38,[234, 9, 206],⟨areaIndex (0,3,5),true,(2917/8000)⟩⟩, .regular ⟨.polynomial 14,[14, 223, 13],⟨areaIndex (1,2,3),true,(349141/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(349141/1000000)⟩, ⟨areaIndex (0,3,5),true,(2917/8000)⟩, ⟨areaIndex (0,3,4),true,(12291/40000)⟩,
   ⟨areaIndex (5,8,9),true,(176461/1000000)⟩, ⟨areaIndex (5,7,9),true,(148079/1000000)⟩, ⟨areaIndex (2,4,8),true,(16167/125000)⟩,
   ⟨areaIndex (1,4,8),true,(40347/250000)⟩, ⟨areaIndex (1,3,8),true,(47409/500000)⟩, ⟨areaIndex (0,4,8),true,(4851/40000)⟩,
   ⟨areaIndex (1,4,7),true,(46423/250000)⟩, ⟨areaIndex (4,5,7),true,(22083/125000)⟩, ⟨areaIndex (0,5,8),true,(1429/8000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 39,[15, 9, 216],⟨areaIndex (1,2,4),true,(382153/1000000)⟩⟩, .regular ⟨.polynomial 47,[8, 7, 211],⟨areaIndex (1,3,4),true,(174603/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 7, 212],⟨areaIndex (2,3,4),true,(11119/31250)⟩⟩, .regular ⟨.polynomial 16,[219, 218, 13],⟨areaIndex (2,4,5),true,(45333/125000)⟩⟩,
   .regular ⟨.polynomial 17,[219, 217, 8],⟨areaIndex (2,5,9),true,(334079/1000000)⟩⟩, .regular ⟨.polynomial 18,[213, 211, 8],⟨areaIndex (3,5,9),true,(362461/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(349141/1000000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(20131/31250)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(79667/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[211, 230, 239, 41, 17, 15, 213],⟨areaIndex (4,7,8),true,(107747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[208, 223, 240, 251, 11, 38, 4],⟨areaIndex (3,5,7),true,(41911/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[209, 224, 241, 252, 247, 24, 217],⟨areaIndex (3,7,8),true,(99609/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(99609/1000000)⟩, ⟨areaIndex (3,5,7),true,(41911/100000)⟩, ⟨areaIndex (4,7,8),true,(107747/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(79667/125000)⟩, ⟨areaIndex (2,4,5),false,(20131/31250)⟩, ⟨areaIndex (1,2,5),true,(349141/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(362461/1000000)⟩, ⟨areaIndex (2,5,9),true,(334079/1000000)⟩, ⟨areaIndex (2,4,5),true,(45333/125000)⟩,
   ⟨areaIndex (2,3,4),true,(11119/31250)⟩, ⟨areaIndex (1,3,4),true,(174603/500000)⟩, ⟨areaIndex (1,2,4),true,(382153/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[210, 225, 242, 253, 23, 30, 15],⟨areaIndex (5,7,8),true,(213713/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[210, 221, 24, 249, 45, 237, 51],⟨areaIndex (1,7,8),true,(6869/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[211, 222, 25, 250, 253, 232, 9],⟨areaIndex (2,8,9),true,(70169/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[208, 29, 239, 30, 263, 41, 17],⟨areaIndex (0,4,7),true,(173079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[209, 30, 240, 31, 47, 41, 252],⟨areaIndex (0,7,8),true,(138061/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[209, 233, 26, 32, 37, 2, 221],⟨areaIndex (7,8,9),true,(66769/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[177, 7, 233, 32, 11, 243],⟨areaIndex (1,5,7),true,(111917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[178, 8, 234, 33, 15, 230],⟨areaIndex (4,5,7),true,(44279/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[179, 228, 38, 33, 270, 36, 267],⟨areaIndex (0,1,8),true,(1231/8000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[180, 229, 39, 34, 33, 22],⟨areaIndex (0,5,8),true,(22663/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[14, 2, 237, 238, 21, 15],⟨areaIndex (1,2,7),true,(52787/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 3, 238, 239, 20, 51],⟨areaIndex (2,3,7),true,(153457/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(153457/1000000)⟩, ⟨areaIndex (1,2,7),true,(52787/500000)⟩, ⟨areaIndex (0,5,8),true,(22663/125000)⟩,
   ⟨areaIndex (0,1,8),true,(1231/8000)⟩, ⟨areaIndex (4,5,7),true,(44279/250000)⟩, ⟨areaIndex (1,5,7),true,(111917/500000)⟩,
   ⟨areaIndex (7,8,9),true,(66769/500000)⟩, ⟨areaIndex (0,7,8),true,(138061/1000000)⟩, ⟨areaIndex (0,4,7),true,(173079/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(70169/500000)⟩, ⟨areaIndex (1,7,8),true,(6869/62500)⟩, ⟨areaIndex (5,7,8),true,(213713/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 4, 239, 240, 183, 235],⟨areaIndex (3,5,7),false,(631693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 240, 241, 243, 234, 19],⟨areaIndex (3,7,9),true,(158753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[210, 30, 239, 241, 276, 273, 53],⟨areaIndex (0,1,7),true,(29757/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[210, 231, 233, 237, 3, 243, 240],⟨areaIndex (2,7,8),true,(101101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 15, 16, 236, 56, 4],⟨areaIndex (2,3,8),true,(134101/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 17],⟨areaIndex (2,3,5),true,(17689/25000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 260, 251],⟨areaIndex (0,1,9),true,(76257/250000)⟩⟩, .regular ⟨.polynomial 24,[272, 15, 247],⟨areaIndex (0,2,4),true,(359079/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[273, 15, 4],⟨areaIndex (0,2,8),true,(166081/500000)⟩⟩, .regular ⟨.polynomial 26,[269, 11, 241],⟨areaIndex (0,3,5),true,(45913/125000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 43, 250],⟨areaIndex (1,2,4),true,(192133/500000)⟩⟩, .regular ⟨.polynomial 27,[259, 256, 9],⟨areaIndex (1,3,9),true,(344753/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(344753/1000000)⟩, ⟨areaIndex (1,2,4),true,(192133/500000)⟩, ⟨areaIndex (0,3,5),true,(45913/125000)⟩,
   ⟨areaIndex (0,2,8),true,(166081/500000)⟩, ⟨areaIndex (0,2,4),true,(359079/1000000)⟩, ⟨areaIndex (0,1,9),true,(76257/250000)⟩,
   ⟨areaIndex (2,3,5),true,(17689/25000)⟩, ⟨areaIndex (2,3,8),true,(134101/1000000)⟩, ⟨areaIndex (2,7,8),true,(101101/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(29757/250000)⟩, ⟨areaIndex (3,7,9),true,(158753/1000000)⟩, ⟨areaIndex (3,5,7),false,(631693/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 28,[17, 257, 40],⟨areaIndex (1,5,9),true,(464913/1000000)⟩⟩, .regular ⟨.polynomial 42,[23, 258, 19],⟨areaIndex (1,8,9),true,(168221/500000)⟩⟩,
   .regular ⟨.polynomial 29,[9, 43, 248],⟨areaIndex (2,3,4),true,(356437/1000000)⟩⟩, .regular ⟨.polynomial 48,[255, 254, 19],⟨areaIndex (2,4,5),true,(90779/250000)⟩⟩,
   .regular ⟨.polynomial 43,[255, 12, 27],⟨areaIndex (2,5,8),true,(203907/500000)⟩⟩, .regular ⟨.polynomial 30,[251, 29, 31],⟨areaIndex (3,4,7),true,(75089/250000)⟩⟩,
   .regular ⟨.polynomial 31,[289, 6, 11, 267, 231],⟨areaIndex (0,1,3),true,(230279/1000000)⟩⟩, .regular ⟨.polynomial 44,[8, 258, 36, 259, 35],⟨areaIndex (1,2,7),true,(105879/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 259, 14, 260, 36],⟨areaIndex (2,3,7),true,(30721/200000)⟩⟩, .regular ⟨.polynomial 32,[15, 33, 0, 253, 20],⟨areaIndex (2,3,8),true,(67093/500000)⟩⟩,
   .regular ⟨.polynomial 4,[293, 16, 12, 39, 237],⟨areaIndex (0,2,5),true,(39213/200000)⟩⟩, .regular ⟨.polynomial 45,[0, 255, 13, 6, 206],⟨areaIndex (0,5,8),true,(92627/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(92627/500000)⟩, ⟨areaIndex (0,2,5),true,(39213/200000)⟩, ⟨areaIndex (2,3,8),true,(67093/500000)⟩,
   ⟨areaIndex (2,3,7),true,(30721/200000)⟩, ⟨areaIndex (1,2,7),true,(105879/1000000)⟩, ⟨areaIndex (0,1,3),true,(230279/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(75089/250000)⟩, ⟨areaIndex (2,5,8),true,(203907/500000)⟩, ⟨areaIndex (2,4,5),true,(90779/250000)⟩,
   ⟨areaIndex (2,3,4),true,(356437/1000000)⟩, ⟨areaIndex (1,8,9),true,(168221/500000)⟩, ⟨areaIndex (1,5,9),true,(464913/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 49,[8, 37, 263, 259, 207],⟨areaIndex (4,5,7),true,(7093/40000)⟩⟩, .regular ⟨.polynomial 34,[47, 264, 7, 42, 273, 9, 208],⟨areaIndex (1,4,7),true,(188657/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[18, 258, 55, 16, 17, 261, 209],⟨areaIndex (0,4,8),true,(123253/1000000)⟩⟩, .regular ⟨.polynomial 46,[298, 257, 14, 287, 20, 259, 245],⟨areaIndex (1,3,8),true,(95649/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[277, 256, 15, 262, 16, 257, 234],⟨areaIndex (1,4,8),true,(32457/200000)⟩⟩, .regular ⟨.polynomial 10,[23, 257, 48, 263, 271, 258, 235],⟨areaIndex (2,4,8),true,(64871/500000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 284, 20, 267, 7, 28, 255],⟨areaIndex (5,7,9),true,(150137/1000000)⟩⟩, .regular ⟨.polynomial 12,[266, 40, 15, 261, 25, 259, 46],⟨areaIndex (5,8,9),true,(176711/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[292, 5, 266],⟨areaIndex (0,3,4),true,(309253/1000000)⟩⟩, .regular ⟨.polynomial 38,[293, 9, 265],⟨areaIndex (0,3,5),true,(185627/500000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 282, 13],⟨areaIndex (1,2,3),true,(88121/250000)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 275],⟨areaIndex (1,2,4),true,(24221/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(24221/62500)⟩, ⟨areaIndex (1,2,3),true,(88121/250000)⟩, ⟨areaIndex (0,3,5),true,(185627/500000)⟩,
   ⟨areaIndex (0,3,4),true,(309253/1000000)⟩, ⟨areaIndex (5,8,9),true,(176711/1000000)⟩, ⟨areaIndex (5,7,9),true,(150137/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(64871/500000)⟩, ⟨areaIndex (1,4,8),true,(32457/200000)⟩, ⟨areaIndex (1,3,8),true,(95649/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123253/1000000)⟩, ⟨areaIndex (1,4,7),true,(188657/1000000)⟩, ⟨areaIndex (4,5,7),true,(7093/40000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 47,[8, 7, 270],⟨areaIndex (1,3,4),true,(175467/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 271],⟨areaIndex (2,3,4),true,(5577/15625)⟩⟩,
   .regular ⟨.polynomial 16,[278, 277, 13],⟨areaIndex (2,4,5),true,(14533/40000)⟩⟩, .regular ⟨.polynomial 17,[278, 276, 8],⟨areaIndex (2,5,9),true,(336137/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[272, 270, 8],⟨areaIndex (3,5,9),true,(362711/1000000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(88121/250000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(10048/15625)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(25467/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[270, 289, 298, 41, 17, 15, 272],⟨areaIndex (4,7,8),true,(21637/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[267, 282, 299, 310, 11, 39, 4],⟨areaIndex (3,5,7),true,(420427/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[268, 283, 300, 311, 306, 24, 276],⟨areaIndex (3,7,8),true,(49863/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[269, 284, 301, 312, 23, 30, 15],⟨areaIndex (5,7,8),true,(4317/20000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(4317/20000)⟩, ⟨areaIndex (3,7,8),true,(49863/500000)⟩, ⟨areaIndex (3,5,7),true,(420427/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(21637/200000)⟩, ⟨areaIndex (2,3,4),false,(25467/40000)⟩, ⟨areaIndex (2,4,5),false,(10048/15625)⟩,
   ⟨areaIndex (1,2,5),true,(88121/250000)⟩, ⟨areaIndex (3,5,9),true,(362711/1000000)⟩, ⟨areaIndex (2,5,9),true,(336137/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(14533/40000)⟩, ⟨areaIndex (2,3,4),true,(5577/15625)⟩, ⟨areaIndex (1,3,4),true,(175467/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[269, 280, 24, 308, 45, 296, 53],⟨areaIndex (1,7,8),true,(55193/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[270, 281, 25, 309, 312, 291, 9],⟨areaIndex (2,8,9),true,(70283/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[267, 29, 298, 30, 322, 42, 17],⟨areaIndex (0,4,7),true,(279/1600)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[268, 30, 299, 31, 54, 42, 311],⟨areaIndex (0,7,8),true,(69261/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[268, 292, 26, 32, 38, 2, 280],⟨areaIndex (7,8,9),true,(134017/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[236, 7, 292, 32, 11, 302],⟨areaIndex (1,5,7),true,(225891/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[237, 8, 293, 33, 15, 289],⟨areaIndex (4,5,7),true,(177949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[238, 287, 38, 33, 329, 36, 326],⟨areaIndex (0,1,8),true,(38681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[239, 288, 39, 34, 33, 22],⟨areaIndex (0,5,8),true,(18703/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[14, 2, 296, 297, 21, 15],⟨areaIndex (1,2,7),true,(5351/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 3, 297, 298, 20, 52],⟨areaIndex (2,3,7),true,(19243/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 4, 298, 299, 242, 294],⟨areaIndex (3,5,7),false,(631213/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(631213/1000000)⟩, ⟨areaIndex (2,3,7),true,(19243/125000)⟩, ⟨areaIndex (1,2,7),true,(5351/50000)⟩,
   ⟨areaIndex (0,5,8),true,(18703/100000)⟩, ⟨areaIndex (0,1,8),true,(38681/250000)⟩, ⟨areaIndex (4,5,7),true,(177949/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(225891/1000000)⟩, ⟨areaIndex (7,8,9),true,(134017/1000000)⟩, ⟨areaIndex (0,7,8),true,(69261/500000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1600)⟩, ⟨areaIndex (2,8,9),true,(70283/500000)⟩, ⟨areaIndex (1,7,8),true,(55193/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 299, 300, 302, 293, 19],⟨areaIndex (3,7,9),true,(19863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[269, 30, 298, 300, 335, 332, 54],⟨areaIndex (0,1,7),true,(119033/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[269, 290, 292, 296, 3, 302, 299],⟨areaIndex (2,7,8),true,(50583/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 15, 16, 295, 57, 4],⟨areaIndex (2,3,8),true,(134469/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 17],⟨areaIndex (2,3,5),true,(353871/500000)⟩⟩, .regular ⟨.polynomial 23,[3, 319, 310],⟨areaIndex (0,1,9),true,(305033/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[331, 15, 306],⟨areaIndex (0,2,4),true,(2883/8000)⟩⟩, .regular ⟨.polynomial 25,[332, 15, 4],⟨areaIndex (0,2,8),true,(20793/62500)⟩⟩,
   .regular ⟨.polynomial 26,[328, 11, 300],⟨areaIndex (0,3,5),true,(37303/100000)⟩⟩, .regular ⟨.polynomial 41,[11, 43, 309],⟨areaIndex (1,2,4),true,(388677/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[318, 315, 9],⟨areaIndex (1,3,9),true,(43113/125000)⟩⟩, .regular ⟨.polynomial 28,[17, 316, 40],⟨areaIndex (1,5,9),true,(117257/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(117257/250000)⟩, ⟨areaIndex (1,3,9),true,(43113/125000)⟩, ⟨areaIndex (1,2,4),true,(388677/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37303/100000)⟩, ⟨areaIndex (0,2,8),true,(20793/62500)⟩, ⟨areaIndex (0,2,4),true,(2883/8000)⟩,
   ⟨areaIndex (0,1,9),true,(305033/1000000)⟩, ⟨areaIndex (2,3,5),true,(353871/500000)⟩, ⟨areaIndex (2,3,8),true,(134469/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(50583/500000)⟩, ⟨areaIndex (0,1,7),true,(119033/1000000)⟩, ⟨areaIndex (3,7,9),true,(19863/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 42,[23, 317, 19],⟨areaIndex (1,8,9),true,(337403/1000000)⟩⟩, .regular ⟨.polynomial 29,[9, 43, 307],⟨areaIndex (2,3,4),true,(357211/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[314, 313, 19],⟨areaIndex (2,4,5),true,(363949/1000000)⟩⟩, .regular ⟨.polynomial 43,[314, 12, 27],⟨areaIndex (2,5,8),true,(12813/31250)⟩⟩,
   .regular ⟨.polynomial 30,[310, 29, 31],⟨areaIndex (3,4,7),true,(300911/1000000)⟩⟩, .regular ⟨.polynomial 31,[348, 6, 11, 326, 290],⟨areaIndex (0,1,3),true,(230297/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 317, 36, 318, 35],⟨areaIndex (1,2,7),true,(21437/200000)⟩⟩, .regular ⟨.polynomial 2,[5, 318, 14, 319, 36],⟨areaIndex (2,3,7),true,(154011/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[15, 33, 0, 312, 20],⟨areaIndex (2,3,8),true,(33627/250000)⟩⟩, .regular ⟨.polynomial 4,[352, 16, 12, 39, 296],⟨areaIndex (0,2,5),true,(99681/500000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 314, 13, 6, 265],⟨areaIndex (0,5,8),true,(11817/62500)⟩⟩, .regular ⟨.polynomial 49,[8, 37, 322, 318, 266],⟨areaIndex (4,5,7),true,(178239/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(178239/1000000)⟩, ⟨areaIndex (0,5,8),true,(11817/62500)⟩, ⟨areaIndex (0,2,5),true,(99681/500000)⟩,
   ⟨areaIndex (2,3,8),true,(33627/250000)⟩, ⟨areaIndex (2,3,7),true,(154011/1000000)⟩, ⟨areaIndex (1,2,7),true,(21437/200000)⟩,
   ⟨areaIndex (0,1,3),true,(230297/1000000)⟩, ⟨areaIndex (3,4,7),true,(300911/1000000)⟩, ⟨areaIndex (2,5,8),true,(12813/31250)⟩,
   ⟨areaIndex (2,4,5),true,(363949/1000000)⟩, ⟨areaIndex (2,3,4),true,(357211/1000000)⟩, ⟨areaIndex (1,8,9),true,(337403/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 34,[47, 323, 7, 42, 332, 9, 267],⟨areaIndex (1,4,7),true,(190243/1000000)⟩⟩, .regular ⟨.polynomial 35,[18, 317, 55, 16, 17, 320, 268],⟨areaIndex (0,4,8),true,(124423/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[357, 316, 14, 346, 20, 318, 304],⟨areaIndex (1,3,8),true,(48053/500000)⟩⟩, .regular ⟨.polynomial 9,[336, 315, 15, 321, 16, 316, 293],⟨areaIndex (1,4,8),true,(40693/250000)⟩⟩,
   .regular ⟨.polynomial 10,[23, 316, 48, 322, 330, 317, 294],⟨areaIndex (2,4,8),true,(64999/500000)⟩⟩, .regular ⟨.polynomial 36,[24, 343, 20, 326, 7, 28, 314],⟨areaIndex (5,7,9),true,(757/5000)⟩⟩,
   .regular ⟨.polynomial 12,[325, 40, 15, 320, 25, 318, 46],⟨areaIndex (5,8,9),true,(44269/250000)⟩⟩, .regular ⟨.polynomial 37,[351, 5, 325],⟨areaIndex (0,3,4),true,(310423/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[352, 9, 324],⟨areaIndex (0,3,5),true,(11721/31250)⟩⟩, .regular ⟨.polynomial 14,[14, 341, 13],⟨areaIndex (1,2,3),true,(88549/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 9, 334],⟨areaIndex (1,2,4),true,(97607/250000)⟩⟩, .regular ⟨.polynomial 47,[8, 7, 329],⟨areaIndex (1,3,4),true,(175939/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(175939/500000)⟩, ⟨areaIndex (1,2,4),true,(97607/250000)⟩, ⟨areaIndex (1,2,3),true,(88549/250000)⟩,
   ⟨areaIndex (0,3,5),true,(11721/31250)⟩, ⟨areaIndex (0,3,4),true,(310423/1000000)⟩, ⟨areaIndex (5,8,9),true,(44269/250000)⟩,
   ⟨areaIndex (5,7,9),true,(757/5000)⟩, ⟨areaIndex (2,4,8),true,(64999/500000)⟩, ⟨areaIndex (1,4,8),true,(40693/250000)⟩,
   ⟨areaIndex (1,3,8),true,(48053/500000)⟩, ⟨areaIndex (0,4,8),true,(124423/1000000)⟩, ⟨areaIndex (1,4,7),true,(190243/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 15,[15, 7, 330],⟨areaIndex (2,3,4),true,(178753/500000)⟩⟩, .regular ⟨.polynomial 16,[337, 336, 13],⟨areaIndex (2,4,5),true,(364239/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[337, 335, 8],⟨areaIndex (2,5,9),true,(1687/5000)⟩⟩, .regular ⟨.polynomial 18,[331, 329, 8],⟨areaIndex (3,5,9),true,(90769/250000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(88549/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(321247/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(635761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[329, 348, 357, 41, 17, 15, 331],⟨areaIndex (4,7,8),true,(54219/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[326, 341, 358, 369, 11, 39, 4],⟨areaIndex (3,5,7),true,(210663/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[327, 342, 359, 370, 365, 24, 335],⟨areaIndex (3,7,8),true,(99779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[328, 343, 360, 371, 23, 30, 15],⟨areaIndex (5,7,8),true,(108539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[328, 339, 24, 367, 45, 355, 53],⟨areaIndex (1,7,8),true,(22123/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(22123/200000)⟩, ⟨areaIndex (5,7,8),true,(108539/500000)⟩, ⟨areaIndex (3,7,8),true,(99779/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(210663/500000)⟩, ⟨areaIndex (4,7,8),true,(54219/500000)⟩, ⟨areaIndex (2,3,4),false,(635761/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(321247/500000)⟩, ⟨areaIndex (1,2,5),true,(88549/250000)⟩, ⟨areaIndex (3,5,9),true,(90769/250000)⟩,
   ⟨areaIndex (2,5,9),true,(1687/5000)⟩, ⟨areaIndex (2,4,5),true,(364239/1000000)⟩, ⟨areaIndex (2,3,4),true,(178753/500000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[329, 340, 25, 368, 371, 350, 9],⟨areaIndex (2,8,9),true,(70353/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[326, 29, 357, 30, 381, 42, 17],⟨areaIndex (0,4,7),true,(175103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[327, 30, 358, 31, 54, 42, 370],⟨areaIndex (0,7,8),true,(138817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[327, 351, 26, 32, 38, 2, 339],⟨areaIndex (7,8,9),true,(26853/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[295, 7, 351, 32, 11, 361],⟨areaIndex (1,5,7),true,(56759/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[296, 8, 352, 33, 15, 348],⟨areaIndex (4,5,7),true,(89367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[297, 346, 38, 33, 388, 36, 385],⟨areaIndex (0,1,8),true,(77533/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[298, 347, 39, 34, 33, 22],⟨areaIndex (0,5,8),true,(37999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[14, 2, 355, 356, 21, 15],⟨areaIndex (1,2,7),true,(107783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 3, 356, 357, 20, 52],⟨areaIndex (2,3,7),true,(9637/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 4, 357, 358, 301, 353],⟨areaIndex (3,5,7),false,(126193/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 358, 359, 361, 352, 19],⟨areaIndex (3,7,9),true,(19877/125000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(19877/125000)⟩, ⟨areaIndex (3,5,7),false,(126193/200000)⟩, ⟨areaIndex (2,3,7),true,(9637/62500)⟩,
   ⟨areaIndex (1,2,7),true,(107783/1000000)⟩, ⟨areaIndex (0,5,8),true,(37999/200000)⟩, ⟨areaIndex (0,1,8),true,(77533/500000)⟩,
   ⟨areaIndex (4,5,7),true,(89367/500000)⟩, ⟨areaIndex (1,5,7),true,(56759/250000)⟩, ⟨areaIndex (7,8,9),true,(26853/200000)⟩,
   ⟨areaIndex (0,7,8),true,(138817/1000000)⟩, ⟨areaIndex (0,4,7),true,(175103/1000000)⟩, ⟨areaIndex (2,8,9),true,(70353/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[328, 30, 357, 359, 394, 391, 54],⟨areaIndex (0,1,7),true,(59517/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[328, 349, 351, 355, 3, 361, 358],⟨areaIndex (2,7,8),true,(253/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[3, 15, 16, 354, 57, 4],⟨areaIndex (2,3,8),true,(134647/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 17],⟨areaIndex (2,3,5),true,(707829/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 378, 369],⟨areaIndex (0,1,9),true,(152517/500000)⟩⟩, .regular ⟨.polynomial 24,[390, 15, 365],⟨areaIndex (0,2,4),true,(361103/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[391, 15, 4],⟨areaIndex (0,2,8),true,(333017/1000000)⟩⟩, .regular ⟨.polynomial 26,[387, 11, 359],⟨areaIndex (0,3,5),true,(75199/200000)⟩⟩,
   .regular ⟨.polynomial 41,[11, 43, 368],⟨areaIndex (1,2,4),true,(195513/500000)⟩⟩, .regular ⟨.polynomial 27,[377, 374, 9],⟨areaIndex (1,3,9),true,(43127/125000)⟩⟩,
   .regular ⟨.polynomial 28,[17, 375, 40],⟨areaIndex (1,5,9),true,(117859/250000)⟩⟩, .regular ⟨.polynomial 42,[23, 376, 19],⟨areaIndex (1,8,9),true,(8447/25000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(8447/25000)⟩, ⟨areaIndex (1,5,9),true,(117859/250000)⟩, ⟨areaIndex (1,3,9),true,(43127/125000)⟩,
   ⟨areaIndex (1,2,4),true,(195513/500000)⟩, ⟨areaIndex (0,3,5),true,(75199/200000)⟩, ⟨areaIndex (0,2,8),true,(333017/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(361103/1000000)⟩, ⟨areaIndex (0,1,9),true,(152517/500000)⟩, ⟨areaIndex (2,3,5),true,(707829/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(134647/1000000)⟩, ⟨areaIndex (2,7,8),true,(253/2500)⟩, ⟨areaIndex (0,1,7),true,(59517/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 29,[9, 43, 366],⟨areaIndex (2,3,4),true,(71529/200000)⟩⟩, .regular ⟨.polynomial 48,[373, 372, 19],⟨areaIndex (2,4,5),true,(182367/500000)⟩⟩,
   .regular ⟨.polynomial 43,[373, 12, 27],⟨areaIndex (2,5,8),true,(205639/500000)⟩⟩, .regular ⟨.polynomial 30,[369, 29, 31],⟨areaIndex (3,4,7),true,(301217/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[407, 6, 11, 385, 349],⟨areaIndex (0,1,3),true,(57577/250000)⟩⟩, .regular ⟨.polynomial 44,[8, 376, 36, 377, 35],⟨areaIndex (1,2,7),true,(107869/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 377, 14, 378, 36],⟨areaIndex (2,3,7),true,(6169/40000)⟩⟩, .regular ⟨.polynomial 32,[15, 33, 0, 371, 20],⟨areaIndex (2,3,8),true,(26933/200000)⟩⟩,
   .regular ⟨.polynomial 4,[411, 16, 12, 39, 355],⟨areaIndex (0,2,5),true,(50269/250000)⟩⟩, .regular ⟨.polynomial 45,[0, 373, 13, 6, 324],⟨areaIndex (0,5,8),true,(191111/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[8, 37, 381, 377, 325],⟨areaIndex (4,5,7),true,(44741/250000)⟩⟩, .regular ⟨.polynomial 34,[47, 382, 7, 42, 391, 9, 326],⟨areaIndex (1,4,7),true,(191107/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(191107/1000000)⟩, ⟨areaIndex (4,5,7),true,(44741/250000)⟩, ⟨areaIndex (0,5,8),true,(191111/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(50269/250000)⟩, ⟨areaIndex (2,3,8),true,(26933/200000)⟩, ⟨areaIndex (2,3,7),true,(6169/40000)⟩,
   ⟨areaIndex (1,2,7),true,(107869/1000000)⟩, ⟨areaIndex (0,1,3),true,(57577/250000)⟩, ⟨areaIndex (3,4,7),true,(301217/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(205639/500000)⟩, ⟨areaIndex (2,4,5),true,(182367/500000)⟩, ⟨areaIndex (2,3,4),true,(71529/200000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 35,[18, 376, 55, 16, 17, 379, 327],⟨areaIndex (0,4,8),true,(62531/500000)⟩⟩, .regular ⟨.polynomial 46,[416, 375, 14, 405, 20, 377, 363],⟨areaIndex (1,3,8),true,(96373/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[395, 374, 15, 380, 16, 375, 352],⟨areaIndex (1,4,8),true,(8153/50000)⟩⟩, .regular ⟨.polynomial 10,[23, 375, 48, 381, 389, 376, 353],⟨areaIndex (2,4,8),true,(130153/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[24, 402, 20, 385, 7, 28, 373],⟨areaIndex (5,7,9),true,(152063/1000000)⟩⟩, .regular ⟨.polynomial 12,[384, 40, 15, 379, 25, 377, 46],⟨areaIndex (5,8,9),true,(88739/500000)⟩⟩,
   .regular ⟨.polynomial 37,[410, 5, 384],⟨areaIndex (0,3,4),true,(155531/500000)⟩⟩, .regular ⟨.polynomial 38,[411, 9, 383],⟨areaIndex (0,3,5),true,(377111/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[14, 400, 13],⟨areaIndex (1,2,3),true,(177547/500000)⟩⟩, .regular ⟨.polynomial 39,[15, 9, 393],⟨areaIndex (1,2,4),true,(48997/125000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 7, 388],⟨areaIndex (1,3,4),true,(352433/1000000)⟩⟩, .regular ⟨.polynomial 15,[15, 7, 389],⟨areaIndex (2,3,4),true,(178909/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(178909/500000)⟩, ⟨areaIndex (1,3,4),true,(352433/1000000)⟩, ⟨areaIndex (1,2,4),true,(48997/125000)⟩,
   ⟨areaIndex (1,2,3),true,(177547/500000)⟩, ⟨areaIndex (0,3,5),true,(377111/1000000)⟩, ⟨areaIndex (0,3,4),true,(155531/500000)⟩,
   ⟨areaIndex (5,8,9),true,(88739/500000)⟩, ⟨areaIndex (5,7,9),true,(152063/1000000)⟩, ⟨areaIndex (2,4,8),true,(130153/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(8153/50000)⟩, ⟨areaIndex (1,3,8),true,(96373/1000000)⟩, ⟨areaIndex (0,4,8),true,(62531/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 16,[396, 395, 13],⟨areaIndex (2,4,5),true,(91241/250000)⟩⟩, .regular ⟨.polynomial 17,[396, 394, 8],⟨areaIndex (2,5,9),true,(338063/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[390, 388, 8],⟨areaIndex (3,5,9),true,(181739/500000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(177547/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(321091/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(158759/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[388, 407, 416, 41, 17, 15, 390],⟨areaIndex (4,7,8),true,(108579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[385, 400, 417, 428, 11, 39, 4],⟨areaIndex (3,5,7),true,(52743/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[386, 401, 418, 429, 424, 24, 394],⟨areaIndex (3,7,8),true,(24951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[387, 402, 419, 430, 23, 30, 15],⟨areaIndex (5,7,8),true,(6809/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[387, 398, 24, 426, 45, 414, 53],⟨areaIndex (1,7,8),true,(55371/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[388, 399, 25, 427, 430, 409, 9],⟨areaIndex (2,8,9),true,(140779/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(140779/1000000)⟩, ⟨areaIndex (1,7,8),true,(55371/500000)⟩, ⟨areaIndex (5,7,8),true,(6809/31250)⟩,
   ⟨areaIndex (3,7,8),true,(24951/250000)⟩, ⟨areaIndex (3,5,7),true,(52743/125000)⟩, ⟨areaIndex (4,7,8),true,(108579/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(158759/250000)⟩, ⟨areaIndex (2,4,5),false,(321091/500000)⟩, ⟨areaIndex (1,2,5),true,(177547/500000)⟩,
   ⟨areaIndex (3,5,9),true,(181739/500000)⟩, ⟨areaIndex (2,5,9),true,(338063/1000000)⟩, ⟨areaIndex (2,4,5),true,(91241/250000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[385, 29, 416, 30, 440, 42, 17],⟨areaIndex (0,4,7),true,(21937/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[386, 30, 417, 31, 54, 42, 429],⟨areaIndex (0,7,8),true,(34739/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[386, 410, 26, 32, 38, 2, 398],⟨areaIndex (7,8,9),true,(26879/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[354, 7, 410, 32, 11, 420],⟨areaIndex (1,5,7),true,(45539/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[355, 8, 411, 33, 15, 407],⟨areaIndex (4,5,7),true,(4483/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[356, 405, 38, 33, 447, 36, 444],⟨areaIndex (0,1,8),true,(77631/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[357, 406, 39, 34, 33, 22],⟨areaIndex (0,5,8),true,(191617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[14, 2, 414, 415, 21, 15],⟨areaIndex (1,2,7),true,(108189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 3, 415, 416, 20, 52],⟨areaIndex (2,3,7),true,(6173/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 4, 416, 417, 360, 412],⟨areaIndex (3,5,7),false,(630831/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 417, 418, 420, 411, 19],⟨areaIndex (3,7,9),true,(79553/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[386, 407, 409, 413, 2, 419, 416],⟨areaIndex (2,7,8),true,(101217/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(101217/1000000)⟩, ⟨areaIndex (3,7,9),true,(79553/500000)⟩, ⟨areaIndex (3,5,7),false,(630831/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(6173/40000)⟩, ⟨areaIndex (1,2,7),true,(108189/1000000)⟩, ⟨areaIndex (0,5,8),true,(191617/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(77631/500000)⟩, ⟨areaIndex (4,5,7),true,(4483/25000)⟩, ⟨areaIndex (1,5,7),true,(45539/200000)⟩,
   ⟨areaIndex (7,8,9),true,(26879/200000)⟩, ⟨areaIndex (0,7,8),true,(34739/250000)⟩, ⟨areaIndex (0,4,7),true,(21937/125000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 14, 15, 412, 56, 3],⟨areaIndex (2,3,8),true,(134737/1000000)⟩⟩, .regular ⟨.polynomial 22,[1, 16],⟨areaIndex (2,3,5),true,(707871/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[447, 13, 422],⟨areaIndex (0,2,4),true,(45187/125000)⟩⟩, .regular ⟨.polynomial 25,[448, 13, 3],⟨areaIndex (0,2,8),true,(333173/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[444, 9, 416],⟨areaIndex (0,3,5),true,(377617/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 41, 425],⟨areaIndex (1,2,4),true,(49037/125000)⟩⟩,
   .regular ⟨.polynomial 27,[434, 431, 7],⟨areaIndex (1,3,9),true,(172553/500000)⟩⟩, .regular ⟨.polynomial 28,[15, 432, 38],⟨areaIndex (1,5,9),true,(236379/500000)⟩⟩,
   .regular ⟨.polynomial 42,[21, 433, 17],⟨areaIndex (1,8,9),true,(338137/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 41, 423],⟨areaIndex (2,3,4),true,(35789/100000)⟩⟩,
   .regular ⟨.polynomial 48,[430, 429, 17],⟨areaIndex (2,4,5),true,(9133/25000)⟩⟩, .regular ⟨.polynomial 43,[430, 11, 25],⟨areaIndex (2,5,8),true,(82421/200000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(82421/200000)⟩, ⟨areaIndex (2,4,5),true,(9133/25000)⟩, ⟨areaIndex (2,3,4),true,(35789/100000)⟩,
   ⟨areaIndex (1,8,9),true,(338137/1000000)⟩, ⟨areaIndex (1,5,9),true,(236379/500000)⟩, ⟨areaIndex (1,3,9),true,(172553/500000)⟩,
   ⟨areaIndex (1,2,4),true,(49037/125000)⟩, ⟨areaIndex (0,3,5),true,(377617/1000000)⟩, ⟨areaIndex (0,2,8),true,(333173/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(45187/125000)⟩, ⟨areaIndex (2,3,5),true,(707871/1000000)⟩, ⟨areaIndex (2,3,8),true,(134737/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 30,[426, 27, 29],⟨areaIndex (3,4,7),true,(301383/1000000)⟩⟩, .regular ⟨.polynomial 31,[464, 6, 68, 442, 406],⟨areaIndex (0,1,3),true,(230317/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[8, 433, 34, 434, 33],⟨areaIndex (1,2,7),true,(27059/250000)⟩⟩, .regular ⟨.polynomial 2,[5, 434, 13, 435, 34],⟨areaIndex (2,3,7),true,(77171/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 31, 0, 428, 18],⟨areaIndex (2,3,8),true,(67373/500000)⟩⟩, .regular ⟨.polynomial 4,[468, 15, 12, 37, 412],⟨areaIndex (0,2,5),true,(202003/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 430, 13, 6, 381],⟨areaIndex (0,5,8),true,(96143/500000)⟩⟩, .regular ⟨.polynomial 49,[8, 35, 438, 434, 382],⟨areaIndex (4,5,7),true,(35897/200000)⟩⟩,
   .regular ⟨.polynomial 34,[45, 439, 7, 40, 448, 9, 383],⟨areaIndex (1,4,7),true,(47897/250000)⟩⟩, .regular ⟨.polynomial 35,[18, 433, 53, 16, 17, 436, 384],⟨areaIndex (0,4,8),true,(25083/200000)⟩⟩,
   .regular ⟨.polynomial 46,[473, 432, 14, 462, 77, 434, 420],⟨areaIndex (1,3,8),true,(2413/25000)⟩⟩, .regular ⟨.polynomial 9,[452, 431, 15, 437, 16, 432, 409],⟨areaIndex (1,4,8),true,(81611/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(81611/500000)⟩, ⟨areaIndex (1,3,8),true,(2413/25000)⟩, ⟨areaIndex (0,4,8),true,(25083/200000)⟩,
   ⟨areaIndex (1,4,7),true,(47897/250000)⟩, ⟨areaIndex (4,5,7),true,(35897/200000)⟩, ⟨areaIndex (0,5,8),true,(96143/500000)⟩,
   ⟨areaIndex (0,2,5),true,(202003/1000000)⟩, ⟨areaIndex (2,3,8),true,(67373/500000)⟩, ⟨areaIndex (2,3,7),true,(77171/500000)⟩,
   ⟨areaIndex (1,2,7),true,(27059/250000)⟩, ⟨areaIndex (0,1,3),true,(230317/1000000)⟩, ⟨areaIndex (3,4,7),true,(301383/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 10,[22, 432, 46, 438, 446, 433, 410],⟨areaIndex (2,4,8),true,(130233/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 459, 20, 442, 7, 26, 430],⟨areaIndex (5,7,9),true,(15243/100000)⟩⟩,
   .regular ⟨.polynomial 12,[441, 38, 15, 436, 24, 434, 44],⟨areaIndex (5,8,9),true,(177783/1000000)⟩⟩, .regular ⟨.polynomial 37,[467, 5, 441],⟨areaIndex (0,3,4),true,(62283/200000)⟩⟩,
   .regular ⟨.polynomial 38,[468, 9, 440],⟨areaIndex (0,3,5),true,(189143/500000)⟩⟩, .regular ⟨.polynomial 14,[14, 457, 13],⟨areaIndex (1,2,3),true,(177789/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 9, 450],⟨areaIndex (1,2,4),true,(49103/125000)⟩⟩, .regular ⟨.polynomial 47,[8, 7, 445],⟨areaIndex (1,3,4),true,(176371/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 7, 446],⟨areaIndex (2,3,4),true,(357979/1000000)⟩⟩, .regular ⟨.polynomial 16,[453, 452, 13],⟨areaIndex (2,4,5),true,(73097/200000)⟩⟩,
   .regular ⟨.polynomial 17,[453, 451, 8],⟨areaIndex (2,5,9),true,(33843/100000)⟩⟩, .regular ⟨.polynomial 18,[447, 445, 8],⟨areaIndex (3,5,9),true,(363783/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(363783/1000000)⟩, ⟨areaIndex (2,5,9),true,(33843/100000)⟩, ⟨areaIndex (2,4,5),true,(73097/200000)⟩,
   ⟨areaIndex (2,3,4),true,(357979/1000000)⟩, ⟨areaIndex (1,3,4),true,(176371/500000)⟩, ⟨areaIndex (1,2,4),true,(49103/125000)⟩,
   ⟨areaIndex (1,2,3),true,(177789/500000)⟩, ⟨areaIndex (0,3,5),true,(189143/500000)⟩, ⟨areaIndex (0,3,4),true,(62283/200000)⟩,
   ⟨areaIndex (5,8,9),true,(177783/1000000)⟩, ⟨areaIndex (5,7,9),true,(15243/100000)⟩, ⟨areaIndex (2,4,8),true,(130233/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(177789/500000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(642021/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(126903/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[445, 464, 473, 98, 17, 15, 447],⟨areaIndex (4,7,8),true,(54329/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[442, 457, 474, 485, 11, 38, 4],⟨areaIndex (3,5,7),true,(105587/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[443, 458, 475, 486, 481, 24, 451],⟨areaIndex (3,7,8),true,(99817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[444, 459, 476, 487, 23, 30, 15],⟨areaIndex (5,7,8),true,(218421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[444, 455, 24, 483, 102, 471, 51],⟨areaIndex (1,7,8),true,(22163/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[445, 456, 25, 484, 487, 466, 9],⟨areaIndex (2,8,9),true,(7041/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[442, 29, 473, 30, 497, 42, 17],⟨areaIndex (0,4,7),true,(17571/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[443, 30, 474, 31, 52, 42, 486],⟨areaIndex (0,7,8),true,(139031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[443, 467, 26, 32, 38, 2, 455],⟨areaIndex (7,8,9),true,(67233/500000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(67233/500000)⟩, ⟨areaIndex (0,7,8),true,(139031/1000000)⟩, ⟨areaIndex (0,4,7),true,(17571/100000)⟩,
   ⟨areaIndex (2,8,9),true,(7041/50000)⟩, ⟨areaIndex (1,7,8),true,(22163/200000)⟩, ⟨areaIndex (5,7,8),true,(218421/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(99817/1000000)⟩, ⟨areaIndex (3,5,7),true,(105587/250000)⟩, ⟨areaIndex (4,7,8),true,(54329/500000)⟩,
   ⟨areaIndex (2,3,4),false,(126903/200000)⟩, ⟨areaIndex (2,4,5),false,(642021/1000000)⟩, ⟨areaIndex (1,2,5),true,(177789/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[411, 7, 467, 32, 11, 477],⟨areaIndex (1,5,7),true,(114039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[412, 8, 468, 33, 15, 464],⟨areaIndex (4,5,7),true,(7189/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[413, 462, 38, 33, 504, 36, 501],⟨areaIndex (0,1,8),true,(155391/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[414, 463, 39, 34, 33, 22],⟨areaIndex (0,5,8),true,(19259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[14, 2, 471, 472, 21, 15],⟨areaIndex (1,2,7),true,(108409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[15, 3, 472, 473, 20, 51],⟨areaIndex (2,3,7),true,(154393/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 4, 473, 474, 417, 469],⟨areaIndex (3,5,7),false,(315381/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 5, 474, 475, 477, 468, 19],⟨areaIndex (3,7,9),true,(159167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[443, 464, 466, 470, 2, 476, 473],⟨areaIndex (2,7,8),true,(101227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 14, 15, 469, 55, 3],⟨areaIndex (2,3,8),true,(134783/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[1, 16],⟨areaIndex (2,3,5),true,(353947/500000)⟩⟩, .regular ⟨.polynomial 24,[504, 13, 479],⟨areaIndex (0,2,4),true,(36171/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(36171/100000)⟩, ⟨areaIndex (2,3,5),true,(353947/500000)⟩, ⟨areaIndex (2,3,8),true,(134783/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(101227/1000000)⟩, ⟨areaIndex (3,7,9),true,(159167/1000000)⟩, ⟨areaIndex (3,5,7),false,(315381/500000)⟩,
   ⟨areaIndex (2,3,7),true,(154393/1000000)⟩, ⟨areaIndex (1,2,7),true,(108409/1000000)⟩, ⟨areaIndex (0,5,8),true,(19259/100000)⟩,
   ⟨areaIndex (0,1,8),true,(155391/1000000)⟩, ⟨areaIndex (4,5,7),true,(7189/40000)⟩, ⟨areaIndex (1,5,7),true,(114039/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 25,[505, 13, 3],⟨areaIndex (0,2,8),true,(166629/500000)⟩⟩, .regular ⟨.polynomial 26,[501, 9, 473],⟨areaIndex (0,3,5),true,(37859/100000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 41, 482],⟨areaIndex (1,2,4),true,(392997/1000000)⟩⟩, .regular ⟨.polynomial 27,[491, 488, 7],⟨areaIndex (1,3,9),true,(345167/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[15, 489, 38],⟨areaIndex (1,5,9),true,(118377/250000)⟩⟩, .regular ⟨.polynomial 42,[21, 490, 17],⟨areaIndex (1,8,9),true,(338281/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[8, 41, 480],⟨areaIndex (2,3,4),true,(5594/15625)⟩⟩, .regular ⟨.polynomial 48,[487, 486, 17],⟨areaIndex (2,4,5),true,(14629/40000)⟩⟩,
   .regular ⟨.polynomial 43,[487, 11, 25],⟨areaIndex (2,5,8),true,(51581/125000)⟩⟩, .regular ⟨.polynomial 30,[483, 27, 29],⟨areaIndex (3,4,7),true,(12059/40000)⟩⟩,
   .regular ⟨.polynomial 44,[7, 489, 33, 490, 32],⟨areaIndex (1,2,7),true,(54217/500000)⟩⟩, .regular ⟨.polynomial 2,[4, 490, 12, 491, 33],⟨areaIndex (2,3,7),true,(77201/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(77201/500000)⟩, ⟨areaIndex (1,2,7),true,(54217/500000)⟩, ⟨areaIndex (3,4,7),true,(12059/40000)⟩,
   ⟨areaIndex (2,5,8),true,(51581/125000)⟩, ⟨areaIndex (2,4,5),true,(14629/40000)⟩, ⟨areaIndex (2,3,4),true,(5594/15625)⟩,
   ⟨areaIndex (1,8,9),true,(338281/1000000)⟩, ⟨areaIndex (1,5,9),true,(118377/250000)⟩, ⟨areaIndex (1,3,9),true,(345167/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(392997/1000000)⟩, ⟨areaIndex (0,3,5),true,(37859/100000)⟩, ⟨areaIndex (0,2,8),true,(166629/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 32,[13, 30, 0, 484, 17],⟨areaIndex (2,3,8),true,(33697/250000)⟩⟩, .regular ⟨.polynomial 4,[524, 14, 11, 36, 468],⟨areaIndex (0,2,5),true,(10127/50000)⟩⟩,
   .regular ⟨.polynomial 45,[0, 486, 12, 5, 437],⟨areaIndex (0,5,8),true,(19301/100000)⟩⟩, .regular ⟨.polynomial 49,[7, 34, 494, 490, 438],⟨areaIndex (4,5,7),true,(179837/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[44, 495, 6, 39, 504, 8, 439],⟨areaIndex (1,4,7),true,(95929/500000)⟩⟩, .regular ⟨.polynomial 35,[17, 489, 52, 15, 16, 492, 440],⟨areaIndex (0,4,8),true,(125619/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[529, 488, 13, 518, 133, 490, 476],⟨areaIndex (1,3,8),true,(96603/1000000)⟩⟩, .regular ⟨.polynomial 9,[508, 487, 14, 493, 15, 488, 465],⟨areaIndex (1,4,8),true,(32663/200000)⟩⟩,
   .regular ⟨.polynomial 10,[21, 488, 45, 494, 502, 489, 466],⟨areaIndex (2,4,8),true,(65139/500000)⟩⟩, .regular ⟨.polynomial 36,[22, 515, 19, 498, 7, 25, 486],⟨areaIndex (5,7,9),true,(19081/125000)⟩⟩,
   .regular ⟨.polynomial 12,[497, 37, 14, 492, 23, 490, 43],⟨areaIndex (5,8,9),true,(88999/500000)⟩⟩, .regular ⟨.polynomial 37,[523, 5, 497],⟨areaIndex (0,3,4),true,(311619/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(311619/1000000)⟩, ⟨areaIndex (5,8,9),true,(88999/500000)⟩, ⟨areaIndex (5,7,9),true,(19081/125000)⟩,
   ⟨areaIndex (2,4,8),true,(65139/500000)⟩, ⟨areaIndex (1,4,8),true,(32663/200000)⟩, ⟨areaIndex (1,3,8),true,(96603/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(125619/1000000)⟩, ⟨areaIndex (1,4,7),true,(95929/500000)⟩, ⟨areaIndex (4,5,7),true,(179837/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(19301/100000)⟩, ⟨areaIndex (0,2,5),true,(10127/50000)⟩, ⟨areaIndex (2,3,8),true,(33697/250000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 38,[524, 9, 496],⟨areaIndex (0,3,5),true,(37901/100000)⟩⟩, .regular ⟨.polynomial 14,[14, 513, 13],⟨areaIndex (1,2,3),true,(88959/250000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 9, 506],⟨areaIndex (1,2,4),true,(98323/250000)⟩⟩, .regular ⟨.polynomial 47,[8, 7, 501],⟨areaIndex (1,3,4),true,(176459/500000)⟩⟩,
   .regular ⟨.polynomial 15,[15, 7, 502],⟨areaIndex (2,3,4),true,(179033/500000)⟩⟩, .regular ⟨.polynomial 16,[509, 508, 13],⟨areaIndex (2,4,5),true,(365837/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[509, 507, 8],⟨areaIndex (2,5,9),true,(42331/125000)⟩⟩, .regular ⟨.polynomial 18,[503, 501, 8],⟨areaIndex (3,5,9),true,(181999/500000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (1,2,5),true,(88959/250000)⟩⟩, .regular ⟨.polynomial 21,[4],⟨areaIndex (2,4,5),false,(320967/500000)⟩⟩,
   .regular ⟨.polynomial 21,[4],⟨areaIndex (2,3,4),false,(634163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[501, 520, 529, 154, 17, 15, 503],⟨areaIndex (4,7,8),true,(108703/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(108703/1000000)⟩, ⟨areaIndex (2,3,4),false,(634163/1000000)⟩, ⟨areaIndex (2,4,5),false,(320967/500000)⟩,
   ⟨areaIndex (1,2,5),true,(88959/250000)⟩, ⟨areaIndex (3,5,9),true,(181999/500000)⟩, ⟨areaIndex (2,5,9),true,(42331/125000)⟩,
   ⟨areaIndex (2,4,5),true,(365837/1000000)⟩, ⟨areaIndex (2,3,4),true,(179033/500000)⟩, ⟨areaIndex (1,3,4),true,(176459/500000)⟩,
   ⟨areaIndex (1,2,4),true,(98323/250000)⟩, ⟨areaIndex (1,2,3),true,(88959/250000)⟩, ⟨areaIndex (0,3,5),true,(37901/100000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[498, 513, 530, 541, 11, 37, 4],⟨areaIndex (3,5,7),true,(211307/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[499, 514, 531, 542, 537, 24, 507],⟨areaIndex (3,7,8),true,(6239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[500, 515, 532, 543, 23, 29, 15],⟨areaIndex (5,7,8),true,(54693/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[500, 511, 24, 539, 158, 527, 50],⟨areaIndex (1,7,8),true,(110857/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[501, 512, 25, 540, 543, 522, 9],⟨areaIndex (2,8,9),true,(35211/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[498, 29, 529, 30, 553, 41, 17],⟨areaIndex (0,4,7),true,(43957/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[499, 30, 530, 31, 51, 41, 542],⟨areaIndex (0,7,8),true,(34769/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[499, 523, 26, 32, 37, 2, 511],⟨areaIndex (7,8,9),true,(67253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[467, 7, 523, 32, 11, 533],⟨areaIndex (1,5,7),true,(228303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[468, 8, 524, 33, 15, 520],⟨areaIndex (4,5,7),true,(44999/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,5, true⟩,[469, 518, 37, 33, 32, 21],⟨areaIndex (0,5,8),true,(193201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[13, 1, 526, 527, 20, 14],⟨areaIndex (1,2,7),true,(108529/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(108529/1000000)⟩, ⟨areaIndex (0,5,8),true,(193201/1000000)⟩, ⟨areaIndex (4,5,7),true,(44999/250000)⟩,
   ⟨areaIndex (1,5,7),true,(228303/1000000)⟩, ⟨areaIndex (7,8,9),true,(67253/500000)⟩, ⟨areaIndex (0,7,8),true,(34769/250000)⟩,
   ⟨areaIndex (0,4,7),true,(43957/250000)⟩, ⟨areaIndex (2,8,9),true,(35211/250000)⟩, ⟨areaIndex (1,7,8),true,(110857/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(54693/250000)⟩, ⟨areaIndex (3,7,8),true,(6239/62500)⟩, ⟨areaIndex (3,5,7),true,(211307/500000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 2, 527, 528, 19, 49],⟨areaIndex (2,3,7),true,(15443/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[15, 3, 528, 529, 472, 524],⟨areaIndex (3,5,7),false,(157681/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[16, 4, 529, 530, 532, 523, 18],⟨areaIndex (3,7,9),true,(159207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[498, 519, 521, 525, 2, 531, 528],⟨areaIndex (2,7,8),true,(101231/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[2, 13, 14, 524, 53, 3],⟨areaIndex (2,3,8),true,(16851/125000)⟩⟩, .regular ⟨.polynomial 22,[1, 15],⟨areaIndex (2,3,5),true,(141581/200000)⟩⟩,
   .regular ⟨.polynomial 24,[559, 12, 534],⟨areaIndex (0,2,4),true,(90457/250000)⟩⟩, .regular ⟨.polynomial 25,[560, 12, 3],⟨areaIndex (0,2,8),true,(333307/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[556, 9, 528],⟨areaIndex (0,3,5),true,(379201/1000000)⟩⟩, .regular ⟨.polynomial 41,[9, 40, 537],⟨areaIndex (1,2,4),true,(393387/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[546, 543, 7],⟨areaIndex (1,3,9),true,(345207/1000000)⟩⟩, .regular ⟨.polynomial 28,[14, 544, 37],⟨areaIndex (1,5,9),true,(473951/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(473951/1000000)⟩, ⟨areaIndex (1,3,9),true,(345207/1000000)⟩, ⟨areaIndex (1,2,4),true,(393387/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(379201/1000000)⟩, ⟨areaIndex (0,2,8),true,(333307/1000000)⟩, ⟨areaIndex (0,2,4),true,(90457/250000)⟩,
   ⟨areaIndex (2,3,5),true,(141581/200000)⟩, ⟨areaIndex (2,3,8),true,(16851/125000)⟩, ⟨areaIndex (2,7,8),true,(101231/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(159207/1000000)⟩, ⟨areaIndex (3,5,7),false,(157681/250000)⟩, ⟨areaIndex (2,3,7),true,(15443/100000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 42,[20, 545, 16],⟨areaIndex (1,8,9),true,(338363/1000000)⟩⟩, .regular ⟨.polynomial 29,[8, 40, 535],⟨areaIndex (2,3,4),true,(179043/500000)⟩⟩,
   .regular ⟨.polynomial 48,[542, 541, 16],⟨areaIndex (2,4,5),true,(91499/250000)⟩⟩, .regular ⟨.polynomial 43,[542, 11, 24],⟨areaIndex (2,5,8),true,(413003/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[538, 26, 28],⟨areaIndex (3,4,7),true,(301527/1000000)⟩⟩, .regular ⟨.polynomial 44,[7, 544, 32, 545, 31],⟨areaIndex (1,2,7),true,(108543/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 545, 12, 546, 32],⟨areaIndex (2,3,7),true,(30887/200000)⟩⟩, .regular ⟨.polynomial 50,[5, 36, 549, 4, 490],⟨areaIndex (2,4,9),true,(85613/500000)⟩⟩,
   .regular ⟨.polynomial 32,[14, 30, 1, 540, 18],⟨areaIndex (2,3,8),true,(13481/100000)⟩⟩, .regular ⟨.polynomial 51,[6, 542, 1, 544, 34],⟨areaIndex (4,5,9),true,(18613/100000)⟩⟩,
   .regular ⟨.polynomial 4,[581, 16, 13, 37, 525],⟨areaIndex (0,2,5),true,(202859/1000000)⟩⟩, .regular ⟨.polynomial 45,[0, 543, 14, 7, 494],⟨areaIndex (0,5,8),true,(193469/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(193469/1000000)⟩, ⟨areaIndex (0,2,5),true,(202859/1000000)⟩, ⟨areaIndex (4,5,9),true,(18613/100000)⟩,
   ⟨areaIndex (2,3,8),true,(13481/100000)⟩, ⟨areaIndex (2,4,9),true,(85613/500000)⟩, ⟨areaIndex (2,3,7),true,(30887/200000)⟩,
   ⟨areaIndex (1,2,7),true,(108543/1000000)⟩, ⟨areaIndex (3,4,7),true,(301527/1000000)⟩, ⟨areaIndex (2,5,8),true,(413003/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(91499/250000)⟩, ⟨areaIndex (2,3,4),true,(179043/500000)⟩, ⟨areaIndex (1,8,9),true,(338363/1000000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 52,[1, 40, 15, 41, 495],⟨areaIndex (0,5,9),true,(111497/500000)⟩⟩, .regular ⟨.polynomial 49,[10, 36, 552, 548, 496],⟨areaIndex (4,5,7),true,(18007/100000)⟩⟩,
   .regular ⟨.polynomial 34,[46, 553, 9, 41, 562, 11, 497],⟨areaIndex (1,4,7),true,(19201/100000)⟩⟩, .regular ⟨.polynomial 35,[20, 547, 54, 18, 19, 550, 498],⟨areaIndex (0,4,8),true,(125743/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[587, 25, 3, 564, 191, 39, 529],⟨areaIndex (0,3,7),true,(173721/1000000)⟩⟩, .regular ⟨.polynomial 46,[588, 547, 17, 577, 192, 549, 535],⟨areaIndex (1,3,8),true,(24163/250000)⟩⟩,
   .regular ⟨.polynomial 54,[46, 558, 47, 13, 560, 4, 501],⟨areaIndex (4,7,9),true,(10523/62500)⟩⟩, .regular ⟨.polynomial 9,[568, 547, 19, 553, 20, 548, 525],⟨areaIndex (1,4,8),true,(16337/100000)⟩⟩,
   .regular ⟨.polynomial 10,[26, 548, 49, 554, 562, 549, 526],⟨areaIndex (2,4,8),true,(2036/15625)⟩⟩, .regular ⟨.polynomial 36,[27, 575, 24, 558, 10, 30, 546],⟨areaIndex (5,7,9),true,(76391/500000)⟩⟩,
   .regular ⟨.polynomial 12,[557, 41, 19, 552, 28, 550, 47],⟨areaIndex (5,8,9),true,(89071/500000)⟩⟩, .regular ⟨.polynomial 55,[588, 6, 16],⟨areaIndex (0,2,3),true,(105289/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(105289/250000)⟩, ⟨areaIndex (5,8,9),true,(89071/500000)⟩, ⟨areaIndex (5,7,9),true,(76391/500000)⟩,
   ⟨areaIndex (2,4,8),true,(2036/15625)⟩, ⟨areaIndex (1,4,8),true,(16337/100000)⟩, ⟨areaIndex (4,7,9),true,(10523/62500)⟩,
   ⟨areaIndex (1,3,8),true,(24163/250000)⟩, ⟨areaIndex (0,3,7),true,(173721/1000000)⟩, ⟨areaIndex (0,4,8),true,(125743/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(19201/100000)⟩, ⟨areaIndex (4,5,7),true,(18007/100000)⟩, ⟨areaIndex (0,5,9),true,(111497/500000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 37,[584, 8, 558],⟨areaIndex (0,3,4),true,(311743/1000000)⟩⟩, .regular ⟨.polynomial 38,[585, 13, 557],⟨areaIndex (0,3,5),true,(379469/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[20, 574, 19],⟨areaIndex (1,2,3),true,(177989/500000)⟩⟩, .regular ⟨.polynomial 39,[21, 12, 567],⟨areaIndex (1,2,4),true,(393553/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 8, 562],⟨areaIndex (1,3,4),true,(176511/500000)⟩⟩, .regular ⟨.polynomial 15,[20, 8, 563],⟨areaIndex (2,3,4),true,(179057/500000)⟩⟩,
   .regular ⟨.polynomial 56,[513, 26, 562],⟨areaIndex (2,3,8),false,(400997/1000000)⟩⟩, .regular ⟨.polynomial 16,[571, 570, 17],⟨areaIndex (2,4,5),true,(36607/100000)⟩⟩,
   .regular ⟨.polynomial 17,[571, 569, 10],⟨areaIndex (2,5,9),true,(169391/500000)⟩⟩, .regular ⟨.polynomial 18,[565, 563, 10],⟨areaIndex (3,5,9),true,(182071/500000)⟩⟩,
   .regular ⟨.polynomial 19,[7],⟨areaIndex (1,2,5),true,(177989/500000)⟩⟩, .regular ⟨.polynomial 20,[41],⟨areaIndex (3,4,5),false,(58419/200000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(58419/200000)⟩, ⟨areaIndex (1,2,5),true,(177989/500000)⟩, ⟨areaIndex (3,5,9),true,(182071/500000)⟩,
   ⟨areaIndex (2,5,9),true,(169391/500000)⟩, ⟨areaIndex (2,4,5),true,(36607/100000)⟩, ⟨areaIndex (2,3,8),false,(400997/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(179057/500000)⟩, ⟨areaIndex (1,3,4),true,(176511/500000)⟩, ⟨areaIndex (1,2,4),true,(393553/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(177989/500000)⟩, ⟨areaIndex (0,3,5),true,(379469/1000000)⟩, ⟨areaIndex (0,3,4),true,(311743/1000000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 21,[6],⟨areaIndex (2,4,5),false,(320943/500000)⟩⟩, .regular ⟨.polynomial 21,[5],⟨areaIndex (2,3,4),false,(63393/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,8, true⟩,[564, 583, 592, 217, 22, 18, 566],⟨areaIndex (4,7,8),true,(108731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[561, 576, 593, 604, 13, 45, 5],⟨areaIndex (3,5,7),true,(105697/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[562, 577, 594, 605, 600, 31, 570],⟨areaIndex (3,7,8),true,(24957/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[563, 578, 595, 606, 29, 37, 18],⟨areaIndex (5,7,8),true,(109501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[563, 574, 30, 602, 605, 584, 9],⟨areaIndex (2,8,9),true,(140859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[559, 583, 28, 37, 42, 0, 571],⟨areaIndex (7,8,9),true,(134529/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,0,2, true⟩,[6, 578, 23, 35, 569, 568],⟨areaIndex (0,2,8),false,(739911/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[528, 5, 584, 38, 528],⟨areaIndex (2,3,7),false,(97803/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,4,5, false⟩,[529, 6, 585, 39, 14, 581],⟨areaIndex (4,5,7),true,(7207/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,3, false⟩,[10, 0, 586, 587, 572, 22, 21],⟨areaIndex (0,3,7),false,(519969/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,3,7),false,(519969/1000000)⟩, ⟨areaIndex (4,5,7),true,(7207/40000)⟩, ⟨areaIndex (2,3,7),false,(97803/250000)⟩,
   ⟨areaIndex (0,2,8),false,(739911/1000000)⟩, ⟨areaIndex (7,8,9),true,(134529/1000000)⟩, ⟨areaIndex (2,8,9),true,(140859/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(109501/500000)⟩, ⟨areaIndex (3,7,8),true,(24957/250000)⟩, ⟨areaIndex (3,5,7),true,(105697/250000)⟩,
   ⟨areaIndex (4,7,8),true,(108731/1000000)⟩, ⟨areaIndex (2,3,4),false,(63393/100000)⟩, ⟨areaIndex (2,4,5),false,(320943/500000)⟩] ++ state44

theorem steps45_checked : replay facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,0,4, false⟩,[11, 1, 587, 588, 572, 606],⟨areaIndex (0,4,7),false,(117909/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[12, 2, 588, 589, 21, 14],⟨areaIndex (1,2,7),true,(27149/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,4, false⟩,[13, 3, 589, 590, 566, 596],⟨areaIndex (1,4,7),false,(265671/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[14, 4, 590, 591, 21, 57],⟨areaIndex (2,3,7),true,(3089/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[15, 5, 591, 592, 14, 16],⟨areaIndex (3,4,7),false,(123139/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[16, 6, 592, 593, 536, 588],⟨areaIndex (3,5,7),false,(39419/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[17, 7, 593, 594, 596, 587, 20],⟨areaIndex (3,7,9),true,(159233/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[18, 8, 594, 595, 18],⟨areaIndex (4,5,7),false,(227943/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,0,7, true⟩,[3, 17, 15, 590, 8, 7],⟨areaIndex (0,7,8),false,(231437/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,2,4, false⟩,[4, 18, 16, 591, 19, 597],⟨areaIndex (2,4,8),false,(368197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,4,7, true⟩,[5, 19, 17, 592, 5],⟨areaIndex (4,7,8),false,(18733/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[566, 587, 589, 593, 7, 599, 596],⟨areaIndex (2,7,8),true,(50617/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(50617/500000)⟩, ⟨areaIndex (4,7,8),false,(18733/62500)⟩, ⟨areaIndex (2,4,8),false,(368197/1000000)⟩,
   ⟨areaIndex (0,7,8),false,(231437/500000)⟩, ⟨areaIndex (4,5,7),false,(227943/500000)⟩, ⟨areaIndex (3,7,9),true,(159233/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(39419/62500)⟩, ⟨areaIndex (3,4,7),false,(123139/250000)⟩, ⟨areaIndex (2,3,7),true,(3089/20000)⟩,
   ⟨areaIndex (1,4,7),false,(265671/500000)⟩, ⟨areaIndex (1,2,7),true,(27149/250000)⟩, ⟨areaIndex (0,4,7),false,(117909/200000)⟩] ++ state45

theorem steps46_checked : replay facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 18, 19, 592, 66, 8],⟨areaIndex (2,3,8),true,(134821/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,7, false⟩,[7, 19, 20, 593, 15, 600],⟨areaIndex (2,7,8),false,(51377/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,4,5, true⟩,[8, 20, 21, 594, 26, 6],⟨areaIndex (4,5,8),false,(65371/200000)⟩⟩, .support 57 ⟨areaIndex (1,3,9), areaIndex (0,1,9), areaIndex (0,3,9), (120409/62500)⟩ [64, 589] ⟨areaIndex (0,3,9),true,(117989/500000)⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(117989/500000)⟩, ⟨areaIndex (4,5,8),false,(65371/200000)⟩, ⟨areaIndex (2,7,8),false,(51377/200000)⟩,
   ⟨areaIndex (2,3,8),true,(134821/1000000)⟩] ++ state46

theorem steps47_checked : replay facts clauses state46 steps47 = some state47 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(105289/250000)⟩,
   ⟨areaIndex (0,2,3),false,(436559945119/500000000000)⟩, ⟨areaIndex (0,2,4),true,(90457/250000)⟩, ⟨areaIndex (0,2,4),false,(84904818589/100000000000)⟩,
   ⟨areaIndex (0,2,5),true,(202859/1000000)⟩, ⟨areaIndex (0,2,5),false,(369836538309/500000000000)⟩, ⟨areaIndex (0,2,8),true,(333307/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(739911/1000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,9),false,(284716815717/500000000000)⟩,
   ⟨areaIndex (0,3,5),true,(379469/1000000)⟩, ⟨areaIndex (0,3,5),false,(419517/500000)⟩, ⟨areaIndex (0,3,7),false,(519969/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(117989/500000)⟩, ⟨areaIndex (0,4,8),true,(125743/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(280473734417/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(21660608063/25000000000)⟩, ⟨areaIndex (0,5,9),true,(111497/500000)⟩,
   ⟨areaIndex (0,5,9),false,(419517/500000)⟩, ⟨areaIndex (0,7,8),false,(231437/500000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(177989/500000)⟩, ⟨areaIndex (1,2,3),false,(347/500)⟩, ⟨areaIndex (1,2,5),true,(177989/500000)⟩,
   ⟨areaIndex (1,2,7),true,(27149/250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(176511/500000)⟩,
   ⟨areaIndex (1,3,5),true,(609567/1000000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(345207/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(19201/100000)⟩, ⟨areaIndex (1,4,7),false,(265671/500000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,9),false,(98821/250000)⟩, ⟨areaIndex (2,3,4),false,(63393/100000)⟩, ⟨areaIndex (2,3,5),true,(141581/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(134821/1000000)⟩, ⟨areaIndex (2,3,8),false,(400997/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,9),false,(24370668127/62500000000)⟩, ⟨areaIndex (2,4,5),true,(36607/100000)⟩,
   ⟨areaIndex (2,4,5),false,(320943/500000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(2036/15625)⟩,
   ⟨areaIndex (2,4,8),false,(368197/1000000)⟩, ⟨areaIndex (2,4,9),true,(85613/500000)⟩, ⟨areaIndex (2,4,9),false,(699914400249/1000000000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(413003/1000000)⟩, ⟨areaIndex (2,5,9),true,(169391/500000)⟩,
   ⟨areaIndex (2,5,9),false,(378709002983/500000000000)⟩, ⟨areaIndex (2,7,8),true,(50617/500000)⟩, ⟨areaIndex (2,7,8),false,(51377/200000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(301527/1000000)⟩,
   ⟨areaIndex (3,4,7),false,(123139/250000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),false,(347/500)⟩, ⟨areaIndex (3,5,7),true,(105697/250000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(182071/500000)⟩, ⟨areaIndex (3,5,9),false,(406657/500000)⟩, ⟨areaIndex (3,7,8),true,(24957/250000)⟩,
   ⟨areaIndex (3,7,9),true,(159233/1000000)⟩, ⟨areaIndex (3,7,9),false,(15938308243/31250000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(7207/40000)⟩, ⟨areaIndex (4,5,7),false,(227943/500000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(65371/200000)⟩, ⟨areaIndex (4,5,9),true,(18613/100000)⟩, ⟨areaIndex (4,5,9),false,(180661028303/250000000000)⟩,
   ⟨areaIndex (4,7,8),true,(108731/1000000)⟩, ⟨areaIndex (4,7,8),false,(18733/62500)⟩, ⟨areaIndex (4,7,9),true,(10523/62500)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(109501/500000)⟩, ⟨areaIndex (5,7,9),true,(76391/500000)⟩,
   ⟨areaIndex (7,8,9),true,(134529/1000000)⟩]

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
  have hsub : exported.all (state47.contains) = true := by decide +kernel
  intro e he
  exact hb48 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmppmmStage2
