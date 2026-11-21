module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmpmmmppmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((127367/1000000),(311367/500000)), ((10657/100000),(201211/500000)), ((56779/125000),(836739/1000000)), ((121331/200000),(907/1000)), ((10657/100000),(390673/500000)), ((121331/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((211049/500000),(836739/1000000)), ((177123/1000000),(636457/1000000)), ((19957/100000),(614211/1000000)), ((158009/500000),(401073/500000)), ((818653/1000000),(1)), ((4217/12500),(368299/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(55022148921/62500000000)⟩, ⟨areaIndex (2,5,7),false,(83950767003/125000000000)⟩, ⟨areaIndex (2,3,5),false,(119719553/125000000)⟩,
   ⟨areaIndex (1,5,9),false,(48596462443/50000000000)⟩, ⟨areaIndex (1,4,9),false,(89343/100000)⟩, ⟨areaIndex (1,3,9),false,(1272333663/2500000000)⟩,
   ⟨areaIndex (1,3,5),false,(99008899/100000000)⟩, ⟨areaIndex (1,3,4),false,(89343/100000)⟩, ⟨areaIndex (1,2,3),false,(662263283/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(872633/1000000)⟩, ⟨areaIndex (0,4,9),false,(85025404599/100000000000)⟩, ⟨areaIndex (0,3,5),false,(872633/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(10269440973/12500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(829683759769/1000000000000)⟩,
   ⟨areaIndex (0,2,3),false,(430295224287/500000000000)⟩, ⟨areaIndex (0,1,9),false,(41784711163/62500000000)⟩, ⟨areaIndex (0,1,5),false,(175583358563/500000000000)⟩,
   ⟨areaIndex (0,1,3),false,(184282223063/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,8,9),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(10657/100000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(121331/200000)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(10657/100000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (55022148921/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,7) false false
      [((1),[2, 9]), ((1),[5, 8]), ((-1),[2, 5])] (83950767003/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (119719553/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (48596462443/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (89343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (1272333663/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (99008899/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (89343/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (662263283/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (872633/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (85025404599/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (872633/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (10269440973/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (829683759769/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (430295224287/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (41784711163/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (175583358563/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (184282223063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (10657/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (121331/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (10657/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,9) 7

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,4,5,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨9,0,1,3,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨9,0,1,5,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 1 2 5 7 9

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 8 1 2 3 5

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 1 3 4 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 5 7 8 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 0 2 5 7

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 3 4 0 1 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 3 8 0 1 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 5 7 1 4 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 1 3 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,5,8)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,4,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,5,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms32 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(3,7,8)]), ((1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(5,7,8)]), ((1),[(7,8,9)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 9 5 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation39 : Relation := .fan (0,1,9) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,4) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,5,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,3) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,8) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨5,1,2,8,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 2 3 0 5 7 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 2 7 0 1 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,3,7)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .six 0 7 1 3 5 9

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 3 8 0 1 4 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,3,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 0 3 2 5 7 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (2,5,7,8)

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 8 1 3 5 9

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (1,5,7) 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 42, 22],⟨areaIndex (1,4,7),false,(70743/100000)⟩⟩, .regular ⟨.polynomial 1,[4, 43, 21],⟨areaIndex (1,5,7),false,(78593/100000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 52, 68, 55, 20],⟨areaIndex (1,2,5),true,(55869/500000)⟩⟩, .regular ⟨.polynomial 3,[50, 44, 49, 47, 7],⟨areaIndex (1,5,8),true,(1319/12500)⟩⟩,
   .regular ⟨.polynomial 4,[43, 36, 42, 38, 6],⟨areaIndex (2,7,9),true,(1181/12500)⟩⟩, .regular ⟨.polynomial 5,[55, 44, 54, 45, 13],⟨areaIndex (3,5,7),true,(182647/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 38, 62, 3, 9],⟨areaIndex (0,2,5),true,(98481/1000000)⟩⟩, .regular ⟨.polynomial 7,[44, 34, 39, 37, 9],⟨areaIndex (4,5,9),true,(1181/12500)⟩⟩,
   .regular ⟨.polynomial 8,[48, 29, 41, 2, 9],⟨areaIndex (3,5,8),true,(7587/62500)⟩⟩, .regular ⟨.polynomial 9,[73, 37, 68, 57, 13],⟨areaIndex (0,3,9),true,(14521/125000)⟩⟩,
   .regular ⟨.polynomial 10,[66, 52, 64, 54, 26],⟨areaIndex (5,7,9),true,(2707/20000)⟩⟩, .regular ⟨.polynomial 11,[59, 3, 55, 39, 15],⟨areaIndex (3,5,9),true,(6359/62500)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(6359/62500)⟩, ⟨areaIndex (5,7,9),true,(2707/20000)⟩, ⟨areaIndex (0,3,9),true,(14521/125000)⟩,
   ⟨areaIndex (3,5,8),true,(7587/62500)⟩, ⟨areaIndex (4,5,9),true,(1181/12500)⟩, ⟨areaIndex (0,2,5),true,(98481/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(182647/1000000)⟩, ⟨areaIndex (2,7,9),true,(1181/12500)⟩, ⟨areaIndex (1,5,8),true,(1319/12500)⟩,
   ⟨areaIndex (1,2,5),true,(55869/500000)⟩, ⟨areaIndex (1,5,7),false,(78593/100000)⟩, ⟨areaIndex (1,4,7),false,(70743/100000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[46, 76, 1, 80, 7, 78, 12],⟨areaIndex (0,1,7),true,(112699/1000000)⟩⟩, .regular ⟨.polynomial 13,[66, 70, 53, 78, 10, 75, 19],⟨areaIndex (0,2,8),true,(10189/100000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 79, 59, 76, 62, 74, 21],⟨areaIndex (0,8,9),true,(110963/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 60, 34, 62, 4, 61, 14],⟨areaIndex (5,8,9),true,(123037/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 58, 50, 80, 74, 68, 19],⟨areaIndex (0,2,7),true,(7263/62500)⟩⟩, .regular ⟨.polynomial 17,[4, 45, 59, 80, 71, 68, 33],⟨areaIndex (3,4,7),true,(46649/500000)⟩⟩,
   .regular ⟨.polynomial 18,[84, 43, 62, 80, 82, 9, 27],⟨areaIndex (1,3,8),true,(24537/200000)⟩⟩, .regular ⟨.polynomial 19,[65, 8, 60, 43, 64, 40, 17],⟨areaIndex (4,8,9),true,(8197/62500)⟩⟩,
   .regular ⟨.polynomial 20,[70, 39, 8, 63, 68, 41, 23],⟨areaIndex (3,7,8),true,(1181/12500)⟩⟩, .regular ⟨.polynomial 21,[8, 75, 63],⟨areaIndex (0,1,9),true,(298699/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[84, 79, 13],⟨areaIndex (0,3,5),true,(4803/15625)⟩⟩, .regular ⟨.polynomial 23,[83, 8, 3],⟨areaIndex (0,4,9),true,(67023/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(67023/200000)⟩, ⟨areaIndex (0,3,5),true,(4803/15625)⟩, ⟨areaIndex (0,1,9),true,(298699/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(1181/12500)⟩, ⟨areaIndex (4,8,9),true,(8197/62500)⟩, ⟨areaIndex (1,3,8),true,(24537/200000)⟩,
   ⟨areaIndex (3,4,7),true,(46649/500000)⟩, ⟨areaIndex (0,2,7),true,(7263/62500)⟩, ⟨areaIndex (5,8,9),true,(123037/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(110963/1000000)⟩, ⟨areaIndex (0,2,8),true,(10189/100000)⟩, ⟨areaIndex (0,1,7),true,(112699/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[81, 9, 8],⟨areaIndex (0,5,9),true,(327/1000)⟩⟩, .regular ⟨.polynomial 25,[6, 71, 54],⟨areaIndex (1,3,4),true,(61737/200000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 69, 47],⟨areaIndex (1,5,7),true,(911/3125)⟩⟩, .regular ⟨.polynomial 27,[66, 63, 9],⟨areaIndex (2,3,4),true,(139649/500000)⟩⟩,
   .regular ⟨.polynomial 28,[67, 59, 7],⟨areaIndex (2,3,8),true,(1753/6250)⟩⟩, .regular ⟨.polynomial 29,[29, 24, 18],⟨areaIndex (2,5,7),false,(26021/40000)⟩⟩,
   .regular ⟨.polynomial 30,[61, 25, 49],⟨areaIndex (2,8,9),true,(1753/6250)⟩⟩, .support 31 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [89, 1] ⟨areaIndex (0,2,5),true,(6349/62500)⟩,
   .regular ⟨.polynomial 32,[85],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 33,[63],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 34,[71],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[51, 77, 89, 22, 52, 44],⟨areaIndex (0,5,7),false,(339353/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(339353/500000)⟩, ⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(279/1000)⟩, ⟨areaIndex (0,2,5),true,(6349/62500)⟩, ⟨areaIndex (2,8,9),true,(1753/6250)⟩,
   ⟨areaIndex (2,5,7),false,(26021/40000)⟩, ⟨areaIndex (2,3,8),true,(1753/6250)⟩, ⟨areaIndex (2,3,4),true,(139649/500000)⟩,
   ⟨areaIndex (1,5,7),true,(911/3125)⟩, ⟨areaIndex (1,3,4),true,(61737/200000)⟩, ⟨areaIndex (0,5,9),true,(327/1000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[52, 78, 90, 23, 103, 40],⟨areaIndex (1,4,7),false,(630043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,5, false⟩,[53, 79, 91, 24, 103, 40],⟨areaIndex (1,5,7),false,(688591/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[54, 80, 92, 25, 6, 5, 38],⟨areaIndex (2,5,7),false,(72811/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[55, 81, 93, 26, 102, 13, 67],⟨areaIndex (3,4,7),true,(37219/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[56, 82, 94, 27, 16, 85],⟨areaIndex (4,7,9),true,(28631/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,9, true⟩,[57, 83, 95, 28, 16, 85],⟨areaIndex (5,7,9),true,(142027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[56, 77, 102, 28, 32, 80, 70],⟨areaIndex (3,8,9),true,(23899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[56, 38, 97, 26, 20, 83, 31],⟨areaIndex (3,5,7),true,(104553/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[57, 39, 98, 27, 106, 15, 1],⟨areaIndex (3,7,8),true,(59279/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[57, 74, 105, 107, 23, 93, 90],⟨areaIndex (1,8,9),true,(328207/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[58, 75, 106, 108, 100, 72, 5],⟨areaIndex (7,8,9),true,(98677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[58, 38, 104, 109, 34, 96, 20],⟨areaIndex (1,7,8),true,(116897/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(116897/1000000)⟩, ⟨areaIndex (7,8,9),true,(98677/1000000)⟩, ⟨areaIndex (1,8,9),true,(328207/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(59279/500000)⟩, ⟨areaIndex (3,5,7),true,(104553/500000)⟩, ⟨areaIndex (3,8,9),true,(23899/250000)⟩,
   ⟨areaIndex (5,7,9),true,(142027/1000000)⟩, ⟨areaIndex (4,7,9),true,(28631/200000)⟩, ⟨areaIndex (3,4,7),true,(37219/250000)⟩,
   ⟨areaIndex (2,5,7),false,(72811/125000)⟩, ⟨areaIndex (1,5,7),false,(688591/1000000)⟩, ⟨areaIndex (1,4,7),false,(630043/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,4,9, true⟩,[12, 69, 103, 105, 24, 40, 7],⟨areaIndex (4,8,9),true,(67061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[54, 75, 91, 98, 114, 111, 34],⟨areaIndex (0,7,8),true,(48141/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[13, 73, 2, 96, 116, 111, 108],⟨areaIndex (0,5,8),true,(24091/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,3,9, true⟩,[14, 74, 3, 97, 99, 79, 77],⟨areaIndex (3,8,9),true,(24091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,5, true⟩,[56, 3, 6, 98, 99, 96],⟨areaIndex (1,5,8),true,(111389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[15, 74, 5, 0, 98, 45, 12],⟨areaIndex (4,8,9),true,(45831/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[20, 10, 88, 93, 107, 21],⟨areaIndex (1,2,7),true,(114429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[21, 11, 89, 94, 93, 87],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[17, 77, 87, 89, 28, 86, 16],⟨areaIndex (3,4,8),true,(26333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[18, 78, 88, 90, 89, 15],⟨areaIndex (5,8,9),true,(3337/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[58, 16, 2, 92, 126, 124, 36],⟨areaIndex (0,1,7),true,(158189/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[59, 1, 28, 92, 127, 125, 37],⟨areaIndex (0,1,8),true,(114729/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(114729/1000000)⟩, ⟨areaIndex (0,1,7),true,(158189/1000000)⟩, ⟨areaIndex (5,8,9),true,(3337/25000)⟩,
   ⟨areaIndex (3,4,8),true,(26333/200000)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114429/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(45831/250000)⟩, ⟨areaIndex (1,5,8),true,(111389/1000000)⟩, ⟨areaIndex (3,8,9),true,(24091/200000)⟩,
   ⟨areaIndex (0,5,8),true,(24091/200000)⟩, ⟨areaIndex (0,7,8),true,(48141/500000)⟩, ⟨areaIndex (4,8,9),true,(67061/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 35,[83, 13],⟨areaIndex (1,4,9),true,(698527/1000000)⟩⟩, .regular ⟨.polynomial 36,[82, 14],⟨areaIndex (1,5,9),true,(698527/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 83],⟨areaIndex (2,3,5),true,(89801/125000)⟩⟩, .regular ⟨.polynomial 38,[84, 16],⟨areaIndex (2,5,9),true,(698527/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[5, 118, 106],⟨areaIndex (0,1,9),true,(344189/1000000)⟩⟩, .regular ⟨.polynomial 40,[127, 125, 8],⟨areaIndex (0,3,4),true,(63533/200000)⟩⟩,
   .regular ⟨.polynomial 41,[15, 16, 87],⟨areaIndex (0,5,7),true,(309737/1000000)⟩⟩, .regular ⟨.polynomial 42,[16, 52, 9],⟨areaIndex (0,5,9),true,(182449/500000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 117, 107],⟨areaIndex (1,2,3),true,(300429/1000000)⟩⟩, .regular ⟨.polynomial 44,[108, 105, 29],⟨areaIndex (2,3,4),true,(83719/250000)⟩⟩,
   .regular ⟨.polynomial 45,[109, 101, 25],⟨areaIndex (2,3,8),true,(152279/500000)⟩⟩, .regular ⟨.polynomial 46,[2, 105, 38, 110, 37],⟨areaIndex (1,2,7),true,(121021/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(121021/1000000)⟩, ⟨areaIndex (2,3,8),true,(152279/500000)⟩, ⟨areaIndex (2,3,4),true,(83719/250000)⟩,
   ⟨areaIndex (1,2,3),true,(300429/1000000)⟩, ⟨areaIndex (0,5,9),true,(182449/500000)⟩, ⟨areaIndex (0,5,7),true,(309737/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(63533/200000)⟩, ⟨areaIndex (0,1,9),true,(344189/1000000)⟩, ⟨areaIndex (2,5,9),true,(698527/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(89801/125000)⟩, ⟨areaIndex (1,5,9),true,(698527/1000000)⟩, ⟨areaIndex (1,4,9),true,(698527/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 4,[111, 8, 110, 106, 38],⟨areaIndex (2,7,9),true,(100231/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 101, 111, 103, 38],⟨areaIndex (3,5,9),true,(104661/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[140, 10, 6, 41, 77],⟨areaIndex (0,2,5),true,(85793/500000)⟩⟩, .regular ⟨.polynomial 48,[42, 17, 13, 108, 75],⟨areaIndex (1,5,8),true,(58047/500000)⟩⟩,
   .regular ⟨.polynomial 7,[113, 2, 12, 106, 42],⟨areaIndex (4,5,9),true,(51909/500000)⟩⟩, .regular ⟨.polynomial 8,[14, 98, 110, 33, 38],⟨areaIndex (3,5,8),true,(74043/500000)⟩⟩,
   .regular ⟨.polynomial 10,[10, 120, 132, 16, 94],⟨areaIndex (5,7,9),true,(18491/125000)⟩⟩, .regular ⟨.polynomial 11,[127, 2, 17, 107, 83],⟨areaIndex (3,5,9),true,(26283/250000)⟩⟩,
   .regular ⟨.polynomial 13,[11, 29, 17, 20, 47, 142, 86],⟨areaIndex (0,2,8),true,(36501/250000)⟩⟩, .regular ⟨.polynomial 14,[109, 21, 20, 143, 129, 141, 88],⟨areaIndex (0,8,9),true,(3553/31250)⟩⟩,
   .regular ⟨.polynomial 15,[103, 21, 35, 129, 3, 128, 45],⟨areaIndex (5,8,9),true,(28327/200000)⟩⟩, .regular ⟨.polynomial 49,[16, 121, 137, 20, 15, 122, 98],⟨areaIndex (5,7,9),true,(150539/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(150539/1000000)⟩, ⟨areaIndex (5,8,9),true,(28327/200000)⟩, ⟨areaIndex (0,8,9),true,(3553/31250)⟩,
   ⟨areaIndex (0,2,8),true,(36501/250000)⟩, ⟨areaIndex (3,5,9),true,(26283/250000)⟩, ⟨areaIndex (5,7,9),true,(18491/125000)⟩,
   ⟨areaIndex (3,5,8),true,(74043/500000)⟩, ⟨areaIndex (4,5,9),true,(51909/500000)⟩, ⟨areaIndex (1,5,8),true,(58047/500000)⟩,
   ⟨areaIndex (0,2,5),true,(85793/500000)⟩, ⟨areaIndex (3,5,9),true,(104661/1000000)⟩, ⟨areaIndex (2,7,9),true,(100231/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[150, 11, 16, 12, 19, 118, 87],⟨areaIndex (0,2,7),true,(38457/250000)⟩⟩, .regular ⟨.polynomial 18,[151, 33, 23, 147, 20, 7, 94],⟨areaIndex (1,3,8),true,(145691/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[148, 35, 8],⟨areaIndex (0,3,5),true,(361541/1000000)⟩⟩, .regular ⟨.polynomial 23,[147, 5, 33],⟨areaIndex (0,4,9),true,(19501/50000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 137, 127],⟨areaIndex (1,2,3),true,(307021/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 135, 32],⟨areaIndex (1,3,4),true,(92589/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 42, 111],⟨areaIndex (1,5,7),true,(325991/1000000)⟩⟩, .regular ⟨.polynomial 30,[122, 18, 44],⟨areaIndex (2,8,9),true,(72977/250000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (1,2,5),true,(307021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[109, 135, 147, 34, 18, 0, 93],⟨areaIndex (2,5,7),false,(568853/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[110, 136, 148, 35, 28, 4, 122],⟨areaIndex (3,4,7),true,(81417/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[111, 137, 149, 36, 7, 34],⟨areaIndex (4,7,9),true,(151423/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(151423/1000000)⟩, ⟨areaIndex (3,4,7),true,(81417/500000)⟩, ⟨areaIndex (2,5,7),false,(568853/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(307021/1000000)⟩, ⟨areaIndex (2,8,9),true,(72977/250000)⟩, ⟨areaIndex (1,5,7),true,(325991/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(92589/250000)⟩, ⟨areaIndex (1,2,3),true,(307021/1000000)⟩, ⟨areaIndex (0,4,9),true,(19501/50000)⟩,
   ⟨areaIndex (0,3,5),true,(361541/1000000)⟩, ⟨areaIndex (1,3,8),true,(145691/1000000)⟩, ⟨areaIndex (0,2,7),true,(38457/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[109, 23, 150, 11, 9, 33, 16],⟨areaIndex (3,5,7),true,(112173/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[110, 24, 151, 12, 159, 26, 45],⟨areaIndex (3,7,8),true,(25487/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[110, 41, 158, 160, 152, 124, 2],⟨areaIndex (7,8,9),true,(99613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[110, 21, 48, 161, 40, 148, 8],⟨areaIndex (1,7,8),true,(128893/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[108, 139, 149, 28, 40, 19, 162],⟨areaIndex (0,7,8),true,(51747/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[64, 124, 1, 147, 167, 162, 34],⟨areaIndex (0,5,8),true,(1953/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[64, 123, 2, 26, 41, 25, 6],⟨areaIndex (4,8,9),true,(48041/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[69, 6, 137, 142, 14, 10],⟨areaIndex (1,2,7),true,(62961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[10, 125, 135, 137, 34, 134, 9],⟨areaIndex (3,4,8),true,(3599/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[105, 21, 32, 139, 173, 171, 40],⟨areaIndex (0,1,7),true,(86303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[106, 23, 14, 139, 174, 172, 41],⟨areaIndex (0,1,8),true,(23907/200000)⟩⟩, .regular ⟨.polynomial 35,[130, 8],⟨areaIndex (1,4,9),true,(699463/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(699463/1000000)⟩, ⟨areaIndex (0,1,8),true,(23907/200000)⟩, ⟨areaIndex (0,1,7),true,(86303/500000)⟩,
   ⟨areaIndex (3,4,8),true,(3599/25000)⟩, ⟨areaIndex (1,2,7),true,(62961/500000)⟩, ⟨areaIndex (4,8,9),true,(48041/250000)⟩,
   ⟨areaIndex (0,5,8),true,(1953/15625)⟩, ⟨areaIndex (0,7,8),true,(51747/500000)⟩, ⟨areaIndex (1,7,8),true,(128893/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(99613/1000000)⟩, ⟨areaIndex (3,7,8),true,(25487/200000)⟩, ⟨areaIndex (3,5,7),true,(112173/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 36,[129, 9],⟨areaIndex (1,5,9),true,(699463/1000000)⟩⟩, .regular ⟨.polynomial 37,[11, 130],⟨areaIndex (2,3,5),true,(145457/200000)⟩⟩,
   .regular ⟨.polynomial 38,[131, 11],⟨areaIndex (2,5,9),true,(699463/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 165, 153],⟨areaIndex (0,1,9),true,(179303/500000)⟩⟩,
   .regular ⟨.polynomial 40,[174, 172, 7],⟨areaIndex (0,3,4),true,(8249/25000)⟩⟩, .regular ⟨.polynomial 41,[11, 12, 134],⟨areaIndex (0,5,7),true,(160743/500000)⟩⟩,
   .regular ⟨.polynomial 42,[12, 32, 31],⟨areaIndex (0,5,9),true,(380323/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 164, 154],⟨areaIndex (1,2,3),true,(155961/500000)⟩⟩,
   .regular ⟨.polynomial 44,[155, 152, 21],⟨areaIndex (2,3,4),true,(174417/500000)⟩⟩, .regular ⟨.polynomial 45,[156, 148, 19],⟨areaIndex (2,3,8),true,(62687/200000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 152, 25, 157, 84],⟨areaIndex (1,2,7),true,(12743/100000)⟩⟩, .regular ⟨.polynomial 4,[158, 8, 157, 153, 85],⟨areaIndex (2,7,9),true,(100327/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(100327/1000000)⟩, ⟨areaIndex (1,2,7),true,(12743/100000)⟩, ⟨areaIndex (2,3,8),true,(62687/200000)⟩,
   ⟨areaIndex (2,3,4),true,(174417/500000)⟩, ⟨areaIndex (1,2,3),true,(155961/500000)⟩, ⟨areaIndex (0,5,9),true,(380323/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(160743/500000)⟩, ⟨areaIndex (0,3,4),true,(8249/25000)⟩, ⟨areaIndex (0,1,9),true,(179303/500000)⟩,
   ⟨areaIndex (2,5,9),true,(699463/1000000)⟩, ⟨areaIndex (2,3,5),true,(145457/200000)⟩, ⟨areaIndex (1,5,9),true,(699463/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[10, 148, 158, 150, 85],⟨areaIndex (3,5,9),true,(52903/500000)⟩⟩, .regular ⟨.polynomial 6,[187, 10, 6, 28, 124],⟨areaIndex (0,2,5),true,(46767/250000)⟩⟩,
   .regular ⟨.polynomial 48,[29, 39, 13, 155, 122],⟨areaIndex (1,5,8),true,(24657/200000)⟩⟩, .regular ⟨.polynomial 7,[160, 2, 12, 153, 89],⟨areaIndex (4,5,9),true,(52133/500000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 145, 157, 27, 30],⟨areaIndex (3,5,8),true,(155579/1000000)⟩⟩, .regular ⟨.polynomial 52,[175, 179, 4, 19, 173, 11, 128],⟨areaIndex (0,3,7),true,(169123/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[10, 24, 16, 19, 33, 188, 132],⟨areaIndex (0,2,8),true,(156023/1000000)⟩⟩, .regular ⟨.polynomial 14,[155, 20, 19, 189, 175, 187, 134],⟨areaIndex (0,8,9),true,(57147/500000)⟩⟩,
   .regular ⟨.polynomial 15,[149, 20, 29, 175, 44, 174, 91],⟨areaIndex (5,8,9),true,(142317/1000000)⟩⟩, .regular ⟨.polynomial 49,[15, 167, 183, 19, 14, 168, 144],⟨areaIndex (5,7,9),true,(30887/200000)⟩⟩,
   .regular ⟨.polynomial 50,[196, 10, 15, 11, 18, 164, 133],⟨areaIndex (0,2,7),true,(40601/250000)⟩⟩, .regular ⟨.polynomial 53,[198, 79, 23, 193, 19, 26, 141],⟨areaIndex (1,3,8),true,(152321/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(152321/1000000)⟩, ⟨areaIndex (0,2,7),true,(40601/250000)⟩, ⟨areaIndex (5,7,9),true,(30887/200000)⟩,
   ⟨areaIndex (5,8,9),true,(142317/1000000)⟩, ⟨areaIndex (0,8,9),true,(57147/500000)⟩, ⟨areaIndex (0,2,8),true,(156023/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(169123/1000000)⟩, ⟨areaIndex (3,5,8),true,(155579/1000000)⟩, ⟨areaIndex (4,5,9),true,(52133/500000)⟩,
   ⟨areaIndex (1,5,8),true,(24657/200000)⟩, ⟨areaIndex (0,2,5),true,(46767/250000)⟩, ⟨areaIndex (3,5,9),true,(52903/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 54,[1, 6, 171],⟨areaIndex (0,2,3),true,(424527/1000000)⟩⟩, .regular ⟨.polynomial 22,[195, 31, 8],⟨areaIndex (0,3,5),true,(373571/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[194, 6, 31],⟨areaIndex (0,4,9),true,(199729/500000)⟩⟩, .regular ⟨.polynomial 51,[16, 184, 174],⟨areaIndex (1,2,3),true,(31343/100000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 182, 31],⟨areaIndex (1,3,4),true,(389281/1000000)⟩⟩, .regular ⟨.polynomial 26,[14, 37, 158],⟨areaIndex (1,5,7),true,(172589/500000)⟩⟩,
   .regular ⟨.polynomial 30,[169, 18, 39],⟨areaIndex (2,8,9),true,(14647/50000)⟩⟩, .regular ⟨.polynomial 32,[3],⟨areaIndex (1,2,5),true,(31343/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[156, 182, 194, 34, 18, 0, 140],⟨areaIndex (2,5,7),false,(35363/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[157, 183, 195, 35, 28, 4, 169],⟨areaIndex (3,4,7),true,(20897/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[158, 184, 196, 36, 7, 34],⟨areaIndex (4,7,9),true,(76433/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[156, 23, 197, 12, 9, 33, 22],⟨areaIndex (3,5,7),true,(56949/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(56949/250000)⟩, ⟨areaIndex (4,7,9),true,(76433/500000)⟩, ⟨areaIndex (3,4,7),true,(20897/125000)⟩,
   ⟨areaIndex (2,5,7),false,(35363/62500)⟩, ⟨areaIndex (1,2,5),true,(31343/100000)⟩, ⟨areaIndex (2,8,9),true,(14647/50000)⟩,
   ⟨areaIndex (1,5,7),true,(172589/500000)⟩, ⟨areaIndex (1,3,4),true,(389281/1000000)⟩, ⟨areaIndex (1,2,3),true,(31343/100000)⟩,
   ⟨areaIndex (0,4,9),true,(199729/500000)⟩, ⟨areaIndex (0,3,5),true,(373571/1000000)⟩, ⟨areaIndex (0,2,3),true,(424527/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[157, 24, 198, 13, 206, 26, 92],⟨areaIndex (3,7,8),true,(32241/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[157, 40, 205, 207, 199, 171, 2],⟨areaIndex (7,8,9),true,(1559/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[157, 21, 44, 208, 40, 195, 8],⟨areaIndex (1,7,8),true,(33517/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[155, 186, 196, 28, 40, 20, 209],⟨areaIndex (0,7,8),true,(13197/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[111, 171, 1, 194, 214, 209, 34],⟨areaIndex (0,5,8),true,(63363/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[111, 170, 2, 26, 197, 28, 175],⟨areaIndex (3,8,9),true,(60307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[112, 171, 3, 27, 42, 26, 7],⟨areaIndex (4,8,9),true,(193353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[117, 7, 185, 190, 15, 11],⟨areaIndex (1,2,7),true,(128551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 173, 183, 185, 35, 182, 10],⟨areaIndex (3,4,8),true,(73621/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[153, 23, 33, 187, 221, 219, 41],⟨areaIndex (0,1,7),true,(7087/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[154, 25, 15, 187, 222, 220, 42],⟨areaIndex (0,1,8),true,(60529/500000)⟩⟩, .regular ⟨.polynomial 35,[178, 9],⟨areaIndex (1,4,9),true,(349813/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(349813/500000)⟩, ⟨areaIndex (0,1,8),true,(60529/500000)⟩, ⟨areaIndex (0,1,7),true,(7087/40000)⟩,
   ⟨areaIndex (3,4,8),true,(73621/500000)⟩, ⟨areaIndex (1,2,7),true,(128551/1000000)⟩, ⟨areaIndex (4,8,9),true,(193353/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(60307/500000)⟩, ⟨areaIndex (0,5,8),true,(63363/500000)⟩, ⟨areaIndex (0,7,8),true,(13197/125000)⟩,
   ⟨areaIndex (1,7,8),true,(33517/250000)⟩, ⟨areaIndex (7,8,9),true,(1559/15625)⟩, ⟨areaIndex (3,7,8),true,(32241/250000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 36,[177, 10],⟨areaIndex (1,5,9),true,(349813/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 178],⟨areaIndex (2,3,5),true,(364407/500000)⟩⟩,
   .regular ⟨.polynomial 38,[179, 12],⟨areaIndex (2,5,9),true,(349813/500000)⟩⟩, .regular ⟨.polynomial 39,[5, 213, 201],⟨areaIndex (0,1,9),true,(14527/40000)⟩⟩,
   .regular ⟨.polynomial 40,[222, 220, 7],⟨areaIndex (0,3,4),true,(166621/500000)⟩⟩, .regular ⟨.polynomial 41,[12, 13, 182],⟨areaIndex (0,5,7),true,(162651/500000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 34, 33],⟨areaIndex (0,5,9),true,(383337/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 212, 202],⟨areaIndex (1,2,3),true,(314551/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[203, 200, 22],⟨areaIndex (2,3,4),true,(44147/125000)⟩⟩, .regular ⟨.polynomial 55,[231, 9, 5, 212, 168],⟨areaIndex (0,1,4),true,(21353/200000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 200, 26, 205, 132],⟨areaIndex (1,2,7),true,(2014/15625)⟩⟩, .regular ⟨.polynomial 4,[206, 8, 205, 201, 133],⟨areaIndex (2,7,9),true,(12543/125000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(12543/125000)⟩, ⟨areaIndex (1,2,7),true,(2014/15625)⟩, ⟨areaIndex (0,1,4),true,(21353/200000)⟩,
   ⟨areaIndex (2,3,4),true,(44147/125000)⟩, ⟨areaIndex (1,2,3),true,(314551/1000000)⟩, ⟨areaIndex (0,5,9),true,(383337/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(162651/500000)⟩, ⟨areaIndex (0,3,4),true,(166621/500000)⟩, ⟨areaIndex (0,1,9),true,(14527/40000)⟩,
   ⟨areaIndex (2,5,9),true,(349813/500000)⟩, ⟨areaIndex (2,3,5),true,(364407/500000)⟩, ⟨areaIndex (1,5,9),true,(349813/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 47,[10, 196, 206, 198, 133],⟨areaIndex (3,5,9),true,(106003/1000000)⟩⟩, .regular ⟨.polynomial 6,[235, 10, 6, 29, 172],⟨areaIndex (0,2,5),true,(190563/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 41, 13, 203, 170],⟨areaIndex (1,5,8),true,(3893/31250)⟩⟩, .regular ⟨.polynomial 7,[208, 2, 12, 201, 137],⟨areaIndex (4,5,9),true,(13043/125000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 193, 205, 28, 31],⟨areaIndex (3,5,8),true,(78617/500000)⟩⟩, .regular ⟨.polynomial 56,[207, 235, 194, 40, 206, 47, 184],⟨areaIndex (2,7,8),true,(93001/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[224, 228, 5, 20, 222, 12, 177],⟨areaIndex (0,3,7),true,(2668/15625)⟩⟩, .regular ⟨.polynomial 13,[11, 26, 17, 20, 35, 237, 181],⟨areaIndex (0,2,8),true,(158813/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[204, 21, 20, 238, 224, 236, 183],⟨areaIndex (0,8,9),true,(114469/1000000)⟩⟩, .regular ⟨.polynomial 15,[198, 21, 31, 224, 47, 223, 140],⟨areaIndex (5,8,9),true,(142943/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 216, 232, 20, 15, 217, 193],⟨areaIndex (5,7,9),true,(77669/500000)⟩⟩, .regular ⟨.polynomial 50,[245, 11, 16, 12, 19, 213, 182],⟨areaIndex (0,2,7),true,(164691/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(164691/1000000)⟩, ⟨areaIndex (5,7,9),true,(77669/500000)⟩, ⟨areaIndex (5,8,9),true,(142943/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(114469/1000000)⟩, ⟨areaIndex (0,2,8),true,(158813/1000000)⟩, ⟨areaIndex (0,3,7),true,(2668/15625)⟩,
   ⟨areaIndex (2,7,8),true,(93001/1000000)⟩, ⟨areaIndex (3,5,8),true,(78617/500000)⟩, ⟨areaIndex (4,5,9),true,(13043/125000)⟩,
   ⟨areaIndex (1,5,8),true,(3893/31250)⟩, ⟨areaIndex (0,2,5),true,(190563/1000000)⟩, ⟨areaIndex (3,5,9),true,(106003/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 53,[14, 30, 24, 242, 20, 27, 190],⟨areaIndex (1,3,8),true,(77281/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 6, 220],⟨areaIndex (0,2,3),true,(428443/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[244, 33, 9],⟨areaIndex (0,3,5),true,(1178/3125)⟩⟩, .regular ⟨.polynomial 23,[243, 6, 32],⟨areaIndex (0,4,9),true,(200411/500000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 233, 223],⟨areaIndex (1,2,3),true,(19681/62500)⟩⟩, .regular ⟨.polynomial 25,[4, 231, 32],⟨areaIndex (1,3,4),true,(98701/250000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 39, 207],⟨areaIndex (1,5,7),true,(87911/250000)⟩⟩, .regular ⟨.polynomial 28,[226, 13, 42],⟨areaIndex (2,3,8),true,(62993/200000)⟩⟩,
   .regular ⟨.polynomial 57,[221, 14, 209],⟨areaIndex (2,5,7),true,(279001/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 21, 43],⟨areaIndex (2,8,9),true,(293121/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(19681/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[207, 233, 245, 37, 25, 195],⟨areaIndex (1,4,7),false,(9844/15625)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(9844/15625)⟩, ⟨areaIndex (1,2,5),true,(19681/62500)⟩, ⟨areaIndex (2,8,9),true,(293121/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(279001/1000000)⟩, ⟨areaIndex (2,3,8),true,(62993/200000)⟩, ⟨areaIndex (1,5,7),true,(87911/250000)⟩,
   ⟨areaIndex (1,3,4),true,(98701/250000)⟩, ⟨areaIndex (1,2,3),true,(19681/62500)⟩, ⟨areaIndex (0,4,9),true,(200411/500000)⟩,
   ⟨areaIndex (0,3,5),true,(1178/3125)⟩, ⟨areaIndex (0,2,3),true,(428443/1000000)⟩, ⟨areaIndex (1,3,8),true,(77281/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[208, 234, 246, 38, 22, 1, 192],⟨areaIndex (2,5,7),false,(282559/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[209, 235, 247, 39, 32, 7, 221],⟨areaIndex (3,4,7),true,(168401/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[210, 236, 248, 40, 10, 38],⟨areaIndex (4,7,9),true,(76539/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[208, 27, 249, 15, 12, 37, 26],⟨areaIndex (3,5,7),true,(1429/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[209, 28, 250, 16, 258, 8, 46],⟨areaIndex (3,7,8),true,(129297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[209, 44, 257, 259, 251, 223, 2],⟨areaIndex (7,8,9),true,(499/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[209, 25, 49, 260, 44, 247, 11],⟨areaIndex (1,7,8),true,(135731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[207, 238, 248, 32, 44, 23, 261],⟨areaIndex (0,7,8),true,(53091/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 223, 1, 246, 266, 261, 38],⟨areaIndex (0,5,8),true,(127291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[163, 222, 2, 30, 249, 32, 227],⟨areaIndex (3,8,9),true,(120683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[164, 223, 3, 31, 46, 30, 7],⟨areaIndex (4,8,9),true,(96779/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[169, 7, 14, 242, 18, 12],⟨areaIndex (1,2,7),true,(2018/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(2018/15625)⟩, ⟨areaIndex (4,8,9),true,(96779/500000)⟩, ⟨areaIndex (3,8,9),true,(120683/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(127291/1000000)⟩, ⟨areaIndex (0,7,8),true,(53091/500000)⟩, ⟨areaIndex (1,7,8),true,(135731/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(499/5000)⟩, ⟨areaIndex (3,7,8),true,(129297/1000000)⟩, ⟨areaIndex (3,5,7),true,(1429/6250)⟩,
   ⟨areaIndex (4,7,9),true,(76539/500000)⟩, ⟨areaIndex (3,4,7),true,(168401/1000000)⟩, ⟨areaIndex (2,5,7),false,(282559/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 225, 30, 237, 39, 234, 10],⟨areaIndex (3,4,8),true,(5929/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[205, 26, 37, 16, 273, 271, 45],⟨areaIndex (0,1,7),true,(178623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[206, 28, 16, 239, 274, 272, 46],⟨areaIndex (0,1,8),true,(121541/1000000)⟩⟩, .regular ⟨.polynomial 35,[230, 9],⟨areaIndex (1,4,9),true,(13993/20000)⟩⟩,
   .regular ⟨.polynomial 36,[229, 10],⟨areaIndex (1,5,9),true,(13993/20000)⟩⟩, .regular ⟨.polynomial 37,[12, 230],⟨areaIndex (2,3,5),true,(729147/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[231, 12],⟨areaIndex (2,5,9),true,(13993/20000)⟩⟩, .regular ⟨.polynomial 39,[5, 265, 253],⟨areaIndex (0,1,9),true,(364623/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[274, 272, 7],⟨areaIndex (0,3,4),true,(13369/40000)⟩⟩, .regular ⟨.polynomial 41,[12, 13, 234],⟨areaIndex (0,5,7),true,(326473/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[13, 37, 36],⟨areaIndex (0,5,9),true,(384703/1000000)⟩⟩, .regular ⟨.polynomial 43,[11, 264, 254],⟨areaIndex (1,2,3),true,(19697/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(19697/62500)⟩, ⟨areaIndex (0,5,9),true,(384703/1000000)⟩, ⟨areaIndex (0,5,7),true,(326473/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(13369/40000)⟩, ⟨areaIndex (0,1,9),true,(364623/1000000)⟩, ⟨areaIndex (2,5,9),true,(13993/20000)⟩,
   ⟨areaIndex (2,3,5),true,(729147/1000000)⟩, ⟨areaIndex (1,5,9),true,(13993/20000)⟩, ⟨areaIndex (1,4,9),true,(13993/20000)⟩,
   ⟨areaIndex (0,1,8),true,(121541/1000000)⟩, ⟨areaIndex (0,1,7),true,(178623/1000000)⟩, ⟨areaIndex (3,4,8),true,(5929/40000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 44,[255, 252, 22],⟨areaIndex (2,3,4),true,(354401/1000000)⟩⟩, .regular ⟨.polynomial 55,[283, 9, 5, 264, 220],⟨areaIndex (0,1,4),true,(53463/500000)⟩⟩,
   .regular ⟨.polynomial 46,[2, 29, 27, 257, 184],⟨areaIndex (1,2,7),true,(129231/1000000)⟩⟩, .regular ⟨.polynomial 4,[258, 8, 257, 30, 185],⟨areaIndex (2,7,9),true,(50173/500000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 248, 258, 250, 185],⟨areaIndex (3,5,9),true,(53023/500000)⟩⟩, .regular ⟨.polynomial 6,[287, 10, 6, 30, 224],⟨areaIndex (0,2,5),true,(95793/500000)⟩⟩,
   .regular ⟨.polynomial 48,[31, 44, 13, 255, 222],⟨areaIndex (1,5,8),true,(1563/12500)⟩⟩, .regular ⟨.polynomial 7,[260, 2, 12, 253, 189],⟨areaIndex (4,5,9),true,(104359/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 245, 257, 28, 31],⟨areaIndex (3,5,8),true,(7881/50000)⟩⟩, .regular ⟨.polynomial 56,[36, 287, 246, 43, 258, 50, 236],⟨areaIndex (2,7,8),true,(11699/125000)⟩⟩,
   .regular ⟨.polynomial 52,[276, 280, 5, 20, 274, 12, 229],⟨areaIndex (0,3,7),true,(85627/500000)⟩⟩, .regular ⟨.polynomial 13,[11, 26, 17, 20, 36, 289, 233],⟨areaIndex (0,2,8),true,(39901/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(39901/250000)⟩, ⟨areaIndex (0,3,7),true,(85627/500000)⟩, ⟨areaIndex (2,7,8),true,(11699/125000)⟩,
   ⟨areaIndex (3,5,8),true,(7881/50000)⟩, ⟨areaIndex (4,5,9),true,(104359/1000000)⟩, ⟨areaIndex (1,5,8),true,(1563/12500)⟩,
   ⟨areaIndex (0,2,5),true,(95793/500000)⟩, ⟨areaIndex (3,5,9),true,(53023/500000)⟩, ⟨areaIndex (2,7,9),true,(50173/500000)⟩,
   ⟨areaIndex (1,2,7),true,(129231/1000000)⟩, ⟨areaIndex (0,1,4),true,(53463/500000)⟩, ⟨areaIndex (2,3,4),true,(354401/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[7, 21, 19, 290, 276, 27, 234],⟨areaIndex (0,8,9),true,(57303/500000)⟩⟩, .regular ⟨.polynomial 15,[250, 21, 31, 276, 50, 275, 37],⟨areaIndex (5,8,9),true,(14309/100000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 268, 284, 20, 15, 269, 245],⟨areaIndex (5,7,9),true,(2432/15625)⟩⟩, .regular ⟨.polynomial 50,[297, 11, 16, 12, 19, 42, 234],⟨areaIndex (0,2,7),true,(165421/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[14, 30, 24, 294, 20, 27, 242],⟨areaIndex (1,3,8),true,(38817/250000)⟩⟩, .regular ⟨.polynomial 54,[1, 6, 272],⟨areaIndex (0,2,3),true,(17187/40000)⟩⟩,
   .regular ⟨.polynomial 22,[296, 33, 9],⟨areaIndex (0,3,5),true,(377911/1000000)⟩⟩, .regular ⟨.polynomial 23,[295, 6, 32],⟨areaIndex (0,4,9),true,(100291/250000)⟩⟩,
   .regular ⟨.polynomial 51,[17, 285, 275],⟨areaIndex (1,2,3),true,(315231/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 283, 32],⟨areaIndex (1,3,4),true,(396493/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 39, 259],⟨areaIndex (1,5,7),true,(353771/1000000)⟩⟩, .regular ⟨.polynomial 28,[278, 13, 42],⟨areaIndex (2,3,8),true,(315889/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(315889/1000000)⟩, ⟨areaIndex (1,5,7),true,(353771/1000000)⟩, ⟨areaIndex (1,3,4),true,(396493/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(315231/1000000)⟩, ⟨areaIndex (0,4,9),true,(100291/250000)⟩, ⟨areaIndex (0,3,5),true,(377911/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(17187/40000)⟩, ⟨areaIndex (1,3,8),true,(38817/250000)⟩, ⟨areaIndex (0,2,7),true,(165421/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(2432/15625)⟩, ⟨areaIndex (5,8,9),true,(14309/100000)⟩, ⟨areaIndex (0,8,9),true,(57303/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 57,[273, 14, 261],⟨areaIndex (2,5,7),true,(34949/125000)⟩⟩, .regular ⟨.polynomial 30,[15, 21, 43],⟨areaIndex (2,8,9),true,(146869/500000)⟩⟩,
   .regular ⟨.polynomial 32,[5],⟨areaIndex (1,2,5),true,(315231/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[259, 285, 297, 37, 25, 247],⟨areaIndex (1,4,7),false,(314997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[260, 286, 298, 38, 22, 1, 244],⟨areaIndex (2,5,7),false,(564929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[261, 287, 299, 39, 32, 7, 273],⟨areaIndex (3,4,7),true,(168773/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[262, 288, 300, 40, 10, 38],⟨areaIndex (4,7,9),true,(153129/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[260, 27, 301, 15, 12, 37, 26],⟨areaIndex (3,5,7),true,(114427/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[261, 28, 302, 16, 310, 8, 46],⟨areaIndex (3,7,8),true,(64733/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[261, 44, 309, 311, 303, 275, 2],⟨areaIndex (7,8,9),true,(49903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[261, 25, 49, 312, 44, 299, 11],⟨areaIndex (1,7,8),true,(136257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[259, 290, 300, 32, 44, 23, 313],⟨areaIndex (0,7,8),true,(2659/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(2659/25000)⟩, ⟨areaIndex (1,7,8),true,(136257/1000000)⟩, ⟨areaIndex (7,8,9),true,(49903/500000)⟩,
   ⟨areaIndex (3,7,8),true,(64733/500000)⟩, ⟨areaIndex (3,5,7),true,(114427/500000)⟩, ⟨areaIndex (4,7,9),true,(153129/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(168773/1000000)⟩, ⟨areaIndex (2,5,7),false,(564929/1000000)⟩, ⟨areaIndex (1,4,7),false,(314997/500000)⟩,
   ⟨areaIndex (1,2,5),true,(315231/1000000)⟩, ⟨areaIndex (2,8,9),true,(146869/500000)⟩, ⟨areaIndex (2,5,7),true,(34949/125000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 275, 1, 298, 318, 313, 38],⟨areaIndex (0,5,8),true,(25493/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[215, 274, 2, 30, 301, 32, 279],⟨areaIndex (3,8,9),true,(60351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[216, 275, 3, 31, 46, 30, 7],⟨areaIndex (4,8,9),true,(96807/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[221, 7, 14, 294, 18, 12],⟨areaIndex (1,2,7),true,(25899/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[222, 8, 15, 295, 294, 45],⟨areaIndex (2,7,9),true,(100407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 278, 31, 290, 40, 287, 11],⟨areaIndex (3,4,8),true,(74253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[258, 27, 1, 17, 326, 324, 46],⟨areaIndex (0,1,7),true,(2801/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[259, 29, 17, 292, 327, 325, 47],⟨areaIndex (0,1,8),true,(60847/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[260, 30, 18, 293, 17, 51],⟨areaIndex (1,5,8),true,(125147/1000000)⟩⟩, .regular ⟨.polynomial 35,[284, 11],⟨areaIndex (1,4,9),true,(87457/125000)⟩⟩,
   .regular ⟨.polynomial 36,[283, 12],⟨areaIndex (1,5,9),true,(87457/125000)⟩⟩, .regular ⟨.polynomial 37,[14, 284],⟨areaIndex (2,3,5),true,(182329/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(182329/250000)⟩, ⟨areaIndex (1,5,9),true,(87457/125000)⟩, ⟨areaIndex (1,4,9),true,(87457/125000)⟩,
   ⟨areaIndex (1,5,8),true,(125147/1000000)⟩, ⟨areaIndex (0,1,8),true,(60847/500000)⟩, ⟨areaIndex (0,1,7),true,(2801/15625)⟩,
   ⟨areaIndex (3,4,8),true,(74253/500000)⟩, ⟨areaIndex (2,7,9),true,(100407/1000000)⟩, ⟨areaIndex (1,2,7),true,(25899/200000)⟩,
   ⟨areaIndex (4,8,9),true,(96807/500000)⟩, ⟨areaIndex (3,8,9),true,(60351/500000)⟩, ⟨areaIndex (0,5,8),true,(25493/200000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[285, 14],⟨areaIndex (2,5,9),true,(87457/125000)⟩⟩, .regular ⟨.polynomial 39,[6, 319, 307],⟨areaIndex (0,1,9),true,(22829/62500)⟩⟩,
   .regular ⟨.polynomial 40,[328, 326, 8],⟨areaIndex (0,3,4),true,(167253/500000)⟩⟩, .regular ⟨.polynomial 41,[14, 15, 288],⟨areaIndex (0,5,7),true,(13073/40000)⟩⟩,
   .regular ⟨.polynomial 42,[15, 39, 38],⟨areaIndex (0,5,9),true,(385161/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 318, 308],⟨areaIndex (1,2,3),true,(63099/200000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 19, 291],⟨areaIndex (1,5,7),true,(88601/250000)⟩⟩, .regular ⟨.polynomial 44,[310, 307, 25],⟨areaIndex (2,3,4),true,(354773/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[338, 10, 6, 319, 275],⟨areaIndex (0,1,4),true,(106997/1000000)⟩⟩, .regular ⟨.polynomial 46,[3, 32, 30, 312, 239],⟨areaIndex (1,2,7),true,(129577/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[313, 9, 312, 33, 240],⟨areaIndex (2,7,9),true,(12551/125000)⟩⟩, .regular ⟨.polynomial 47,[11, 303, 313, 305, 240],⟨areaIndex (3,5,9),true,(26517/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(26517/250000)⟩, ⟨areaIndex (2,7,9),true,(12551/125000)⟩, ⟨areaIndex (1,2,7),true,(129577/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(106997/1000000)⟩, ⟨areaIndex (2,3,4),true,(354773/1000000)⟩, ⟨areaIndex (1,5,7),true,(88601/250000)⟩,
   ⟨areaIndex (1,2,3),true,(63099/200000)⟩, ⟨areaIndex (0,5,9),true,(385161/1000000)⟩, ⟨areaIndex (0,5,7),true,(13073/40000)⟩,
   ⟨areaIndex (0,3,4),true,(167253/500000)⟩, ⟨areaIndex (0,1,9),true,(22829/62500)⟩, ⟨areaIndex (2,5,9),true,(87457/125000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 6,[342, 11, 7, 33, 279],⟨areaIndex (0,2,5),true,(47967/250000)⟩⟩, .regular ⟨.polynomial 7,[314, 1, 12, 307, 243],⟨areaIndex (4,5,9),true,(104367/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[14, 299, 311, 30, 33],⟨areaIndex (3,5,8),true,(19717/125000)⟩⟩, .regular ⟨.polynomial 56,[38, 341, 300, 45, 312, 52, 290],⟨areaIndex (2,7,8),true,(1173/12500)⟩⟩,
   .regular ⟨.polynomial 52,[330, 334, 4, 21, 328, 12, 283],⟨areaIndex (0,3,7),true,(171429/1000000)⟩⟩, .regular ⟨.polynomial 13,[11, 28, 17, 21, 38, 343, 287],⟨areaIndex (0,2,8),true,(39967/250000)⟩⟩,
   .regular ⟨.polynomial 58,[6, 22, 19, 344, 330, 29, 288],⟨areaIndex (0,8,9),true,(4587/40000)⟩⟩, .regular ⟨.polynomial 15,[304, 21, 33, 330, 52, 329, 39],⟨areaIndex (5,8,9),true,(143143/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[16, 322, 338, 20, 15, 323, 299],⟨areaIndex (5,7,9),true,(77877/500000)⟩⟩, .regular ⟨.polynomial 50,[351, 10, 16, 11, 19, 44, 288],⟨areaIndex (0,2,7),true,(166031/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[13, 32, 24, 348, 20, 28, 296],⟨areaIndex (1,3,8),true,(77757/500000)⟩⟩, .regular ⟨.polynomial 54,[1, 6, 326],⟨areaIndex (0,2,3),true,(21523/50000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(21523/50000)⟩, ⟨areaIndex (1,3,8),true,(77757/500000)⟩, ⟨areaIndex (0,2,7),true,(166031/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(77877/500000)⟩, ⟨areaIndex (5,8,9),true,(143143/1000000)⟩, ⟨areaIndex (0,8,9),true,(4587/40000)⟩,
   ⟨areaIndex (0,2,8),true,(39967/250000)⟩, ⟨areaIndex (0,3,7),true,(171429/1000000)⟩, ⟨areaIndex (2,7,8),true,(1173/12500)⟩,
   ⟨areaIndex (3,5,8),true,(19717/125000)⟩, ⟨areaIndex (4,5,9),true,(104367/1000000)⟩, ⟨areaIndex (0,2,5),true,(47967/250000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 22,[350, 35, 9],⟨areaIndex (0,3,5),true,(378201/1000000)⟩⟩, .regular ⟨.polynomial 23,[349, 6, 34],⟨areaIndex (0,4,9),true,(401289/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[16, 339, 329],⟨areaIndex (1,2,3),true,(315577/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 337, 33],⟨areaIndex (1,3,4),true,(19851/50000)⟩⟩,
   .regular ⟨.polynomial 28,[331, 12, 43],⟨areaIndex (2,3,8),true,(158153/500000)⟩⟩, .regular ⟨.polynomial 57,[326, 13, 314],⟨areaIndex (2,5,7),true,(1749/6250)⟩⟩,
   .regular ⟨.polynomial 30,[14, 19, 44],⟨areaIndex (2,8,9),true,(147027/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(315577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[312, 338, 350, 37, 23, 300],⟨areaIndex (1,4,7),false,(19687/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[313, 339, 351, 38, 20, 1, 297],⟨areaIndex (2,5,7),false,(564841/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[314, 340, 352, 39, 31, 6, 326],⟨areaIndex (3,4,7),true,(33777/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[315, 341, 353, 40, 9, 37],⟨areaIndex (4,7,9),true,(153147/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(153147/1000000)⟩, ⟨areaIndex (3,4,7),true,(33777/200000)⟩, ⟨areaIndex (2,5,7),false,(564841/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(19687/31250)⟩, ⟨areaIndex (1,2,5),true,(315577/1000000)⟩, ⟨areaIndex (2,8,9),true,(147027/500000)⟩,
   ⟨areaIndex (2,5,7),true,(1749/6250)⟩, ⟨areaIndex (2,3,8),true,(158153/500000)⟩, ⟨areaIndex (1,3,4),true,(19851/50000)⟩,
   ⟨areaIndex (1,2,3),true,(315577/1000000)⟩, ⟨areaIndex (0,4,9),true,(401289/1000000)⟩, ⟨areaIndex (0,3,5),true,(378201/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[313, 25, 354, 14, 11, 36, 24],⟨areaIndex (3,5,7),true,(228959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[314, 26, 355, 15, 363, 8, 47],⟨areaIndex (3,7,8),true,(129551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[314, 44, 362, 364, 356, 328, 2],⟨areaIndex (7,8,9),true,(3119/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[314, 24, 50, 365, 44, 352, 32],⟨areaIndex (1,7,8),true,(136451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[312, 343, 353, 30, 44, 22, 366],⟨areaIndex (0,7,8),true,(106419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 328, 1, 351, 371, 366, 37],⟨areaIndex (0,5,8),true,(127517/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[268, 327, 2, 45, 354, 30, 332],⟨areaIndex (3,8,9),true,(12071/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,4,9, true⟩,[269, 328, 3, 46, 45, 29, 7],⟨areaIndex (4,8,9),true,(193631/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[274, 7, 14, 347, 17, 12],⟨areaIndex (1,2,7),true,(32431/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[275, 8, 15, 348, 347, 44],⟨areaIndex (2,7,9),true,(100433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[12, 331, 30, 343, 38, 340, 11],⟨areaIndex (3,4,8),true,(74297/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[311, 26, 1, 17, 379, 377, 45],⟨areaIndex (0,1,7),true,(35909/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(35909/200000)⟩, ⟨areaIndex (3,4,8),true,(74297/500000)⟩, ⟨areaIndex (2,7,9),true,(100433/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(32431/250000)⟩, ⟨areaIndex (4,8,9),true,(193631/1000000)⟩, ⟨areaIndex (3,8,9),true,(12071/100000)⟩,
   ⟨areaIndex (0,5,8),true,(127517/1000000)⟩, ⟨areaIndex (0,7,8),true,(106419/1000000)⟩, ⟨areaIndex (1,7,8),true,(136451/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(3119/31250)⟩, ⟨areaIndex (3,7,8),true,(129551/1000000)⟩, ⟨areaIndex (3,5,7),true,(228959/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[312, 28, 17, 345, 380, 378, 46],⟨areaIndex (0,1,8),true,(121761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[313, 29, 18, 346, 17, 50],⟨areaIndex (1,5,8),true,(125223/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[337, 11],⟨areaIndex (1,4,9),true,(349829/500000)⟩⟩, .regular ⟨.polynomial 36,[336, 12],⟨areaIndex (1,5,9),true,(349829/500000)⟩⟩,
   .regular ⟨.polynomial 37,[14, 337],⟨areaIndex (2,3,5),true,(729401/1000000)⟩⟩, .regular ⟨.polynomial 38,[338, 14],⟨areaIndex (2,5,9),true,(349829/500000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 372, 360],⟨areaIndex (0,1,9),true,(73109/200000)⟩⟩, .regular ⟨.polynomial 40,[381, 379, 8],⟨areaIndex (0,3,4),true,(167297/500000)⟩⟩,
   .regular ⟨.polynomial 41,[14, 15, 341],⟨areaIndex (0,5,7),true,(40867/125000)⟩⟩, .regular ⟨.polynomial 42,[15, 38, 37],⟨areaIndex (0,5,9),true,(77067/200000)⟩⟩,
   .regular ⟨.polynomial 43,[13, 371, 361],⟨areaIndex (1,2,3),true,(78931/250000)⟩⟩, .regular ⟨.polynomial 59,[9, 19, 344],⟨areaIndex (1,5,7),true,(177337/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(177337/500000)⟩, ⟨areaIndex (1,2,3),true,(78931/250000)⟩, ⟨areaIndex (0,5,9),true,(77067/200000)⟩,
   ⟨areaIndex (0,5,7),true,(40867/125000)⟩, ⟨areaIndex (0,3,4),true,(167297/500000)⟩, ⟨areaIndex (0,1,9),true,(73109/200000)⟩,
   ⟨areaIndex (2,5,9),true,(349829/500000)⟩, ⟨areaIndex (2,3,5),true,(729401/1000000)⟩, ⟨areaIndex (1,5,9),true,(349829/500000)⟩,
   ⟨areaIndex (1,4,9),true,(349829/500000)⟩, ⟨areaIndex (1,5,8),true,(125223/1000000)⟩, ⟨areaIndex (0,1,8),true,(121761/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 44,[363, 360, 25],⟨areaIndex (2,3,4),true,(70977/200000)⟩⟩, .regular ⟨.polynomial 55,[391, 10, 6, 372, 328],⟨areaIndex (0,1,4),true,(26757/250000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 32, 30, 365, 292],⟨areaIndex (1,2,7),true,(129769/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 355, 365, 357, 292],⟨areaIndex (3,5,9),true,(106079/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[394, 10, 6, 32, 331],⟨areaIndex (0,2,5),true,(96031/500000)⟩⟩, .regular ⟨.polynomial 8,[12, 350, 362, 28, 31],⟨areaIndex (3,5,8),true,(4931/31250)⟩⟩,
   .regular ⟨.polynomial 56,[36, 392, 351, 42, 363, 49, 341],⟨areaIndex (2,7,8),true,(93969/1000000)⟩⟩, .regular ⟨.polynomial 52,[381, 385, 3, 19, 379, 10, 334],⟨areaIndex (0,3,7),true,(171493/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 26, 15, 19, 36, 394, 338],⟨areaIndex (0,2,8),true,(160007/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 20, 17, 395, 381, 27, 339],⟨areaIndex (0,8,9),true,(57349/500000)⟩⟩,
   .regular ⟨.polynomial 15,[355, 19, 31, 381, 49, 380, 37],⟨areaIndex (5,8,9),true,(71581/500000)⟩⟩, .regular ⟨.polynomial 49,[14, 373, 389, 18, 13, 374, 350],⟨areaIndex (5,7,9),true,(77897/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(77897/500000)⟩, ⟨areaIndex (5,8,9),true,(71581/500000)⟩, ⟨areaIndex (0,8,9),true,(57349/500000)⟩,
   ⟨areaIndex (0,2,8),true,(160007/1000000)⟩, ⟨areaIndex (0,3,7),true,(171493/1000000)⟩, ⟨areaIndex (2,7,8),true,(93969/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(4931/31250)⟩, ⟨areaIndex (0,2,5),true,(96031/500000)⟩, ⟨areaIndex (3,5,9),true,(106079/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129769/1000000)⟩, ⟨areaIndex (0,1,4),true,(26757/250000)⟩, ⟨areaIndex (2,3,4),true,(70977/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 50,[402, 26, 14, 9, 17, 42, 339],⟨areaIndex (0,2,7),true,(166307/1000000)⟩⟩, .regular ⟨.polynomial 53,[11, 30, 22, 399, 18, 26, 347],⟨areaIndex (1,3,8),true,(77803/500000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 6, 377],⟨areaIndex (0,2,3),true,(1077/2500)⟩⟩, .regular ⟨.polynomial 22,[401, 33, 9],⟨areaIndex (0,3,5),true,(378309/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[400, 6, 32],⟨areaIndex (0,4,9),true,(401329/1000000)⟩⟩, .regular ⟨.polynomial 51,[14, 390, 380],⟨areaIndex (1,2,3),true,(315769/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[4, 388, 31],⟨areaIndex (1,3,4),true,(993/2500)⟩⟩, .regular ⟨.polynomial 28,[382, 12, 41],⟨areaIndex (2,3,8),true,(7913/25000)⟩⟩,
   .regular ⟨.polynomial 57,[377, 13, 365],⟨areaIndex (2,5,7),true,(279969/1000000)⟩⟩, .regular ⟨.polynomial 30,[14, 35, 42],⟨areaIndex (2,8,9),true,(29421/100000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(315769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[363, 389, 401, 35, 21, 351],⟨areaIndex (1,4,7),false,(629979/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(629979/1000000)⟩, ⟨areaIndex (1,2,5),true,(315769/1000000)⟩, ⟨areaIndex (2,8,9),true,(29421/100000)⟩,
   ⟨areaIndex (2,5,7),true,(279969/1000000)⟩, ⟨areaIndex (2,3,8),true,(7913/25000)⟩, ⟨areaIndex (1,3,4),true,(993/2500)⟩,
   ⟨areaIndex (1,2,3),true,(315769/1000000)⟩, ⟨areaIndex (0,4,9),true,(401329/1000000)⟩, ⟨areaIndex (0,3,5),true,(378309/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(1077/2500)⟩, ⟨areaIndex (1,3,8),true,(77803/500000)⟩, ⟨areaIndex (0,2,7),true,(166307/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[364, 390, 402, 36, 19, 1, 348],⟨areaIndex (2,5,7),false,(141197/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[365, 391, 403, 37, 29, 6, 377],⟨areaIndex (3,4,7),true,(168923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,4,9, true⟩,[366, 392, 404, 38, 9, 35],⟨areaIndex (4,7,9),true,(153153/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[364, 41, 405, 14, 11, 34, 23],⟨areaIndex (3,5,7),true,(229003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[365, 42, 406, 15, 414, 8, 45],⟨areaIndex (3,7,8),true,(129593/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[365, 42, 413, 415, 407, 379, 2],⟨areaIndex (7,8,9),true,(99809/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[365, 24, 48, 416, 42, 403, 30],⟨areaIndex (1,7,8),true,(17067/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[363, 394, 404, 28, 42, 22, 417],⟨areaIndex (0,7,8),true,(6653/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[8, 379, 1, 402, 422, 417, 35],⟨areaIndex (0,5,8),true,(63767/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[319, 378, 2, 43, 405, 29, 383],⟨areaIndex (3,8,9),true,(60357/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[324, 6, 13, 397, 16, 11],⟨areaIndex (1,2,7),true,(129847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[325, 7, 14, 398, 397, 41],⟨areaIndex (2,7,9),true,(50223/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(50223/500000)⟩, ⟨areaIndex (1,2,7),true,(129847/1000000)⟩, ⟨areaIndex (3,8,9),true,(60357/500000)⟩,
   ⟨areaIndex (0,5,8),true,(63767/500000)⟩, ⟨areaIndex (0,7,8),true,(6653/62500)⟩, ⟨areaIndex (1,7,8),true,(17067/125000)⟩,
   ⟨areaIndex (7,8,9),true,(99809/1000000)⟩, ⟨areaIndex (3,7,8),true,(129593/1000000)⟩, ⟨areaIndex (3,5,7),true,(229003/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(153153/1000000)⟩, ⟨areaIndex (3,4,7),true,(168923/1000000)⟩, ⟨areaIndex (2,5,7),false,(141197/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[11, 381, 29, 393, 35, 390, 10],⟨areaIndex (3,4,8),true,(9289/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[361, 25, 1, 16, 429, 427, 42],⟨areaIndex (0,1,7),true,(89837/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[362, 27, 16, 395, 430, 428, 43],⟨areaIndex (0,1,8),true,(121791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[363, 28, 17, 396, 16, 47],⟨areaIndex (1,5,8),true,(125261/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[387, 10],⟨areaIndex (1,4,9),true,(699659/1000000)⟩⟩, .regular ⟨.polynomial 36,[386, 11],⟨areaIndex (1,5,9),true,(699659/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[13, 387],⟨areaIndex (2,3,5),true,(729443/1000000)⟩⟩, .regular ⟨.polynomial 38,[388, 13],⟨areaIndex (2,5,9),true,(699659/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[6, 422, 410],⟨areaIndex (0,1,9),true,(182837/500000)⟩⟩, .regular ⟨.polynomial 40,[431, 429, 8],⟨areaIndex (0,3,4),true,(10457/31250)⟩⟩,
   .regular ⟨.polynomial 41,[13, 14, 391],⟨areaIndex (0,5,7),true,(163491/500000)⟩⟩, .regular ⟨.polynomial 42,[14, 37, 36],⟨areaIndex (0,5,9),true,(192697/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(192697/500000)⟩, ⟨areaIndex (0,5,7),true,(163491/500000)⟩, ⟨areaIndex (0,3,4),true,(10457/31250)⟩,
   ⟨areaIndex (0,1,9),true,(182837/500000)⟩, ⟨areaIndex (2,5,9),true,(699659/1000000)⟩, ⟨areaIndex (2,3,5),true,(729443/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(699659/1000000)⟩, ⟨areaIndex (1,4,9),true,(699659/1000000)⟩, ⟨areaIndex (1,5,8),true,(125261/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(121791/1000000)⟩, ⟨areaIndex (0,1,7),true,(89837/500000)⟩, ⟨areaIndex (3,4,8),true,(9289/62500)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 43,[13, 421, 411],⟨areaIndex (1,2,3),true,(315847/1000000)⟩⟩, .regular ⟨.polynomial 59,[9, 18, 394],⟨areaIndex (1,5,7),true,(354797/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[413, 410, 24],⟨areaIndex (2,3,4),true,(354923/1000000)⟩⟩, .regular ⟨.polynomial 55,[441, 10, 6, 422, 378],⟨areaIndex (0,1,4),true,(53521/500000)⟩⟩,
   .regular ⟨.polynomial 46,[3, 31, 29, 415, 342],⟨areaIndex (1,2,7),true,(129871/1000000)⟩⟩, .regular ⟨.polynomial 47,[10, 405, 415, 407, 342],⟨areaIndex (3,5,9),true,(26521/250000)⟩⟩,
   .regular ⟨.polynomial 6,[444, 10, 6, 31, 381],⟨areaIndex (0,2,5),true,(192157/1000000)⟩⟩, .regular ⟨.polynomial 8,[12, 400, 412, 27, 30],⟨areaIndex (3,5,8),true,(157821/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[35, 442, 401, 41, 413, 48, 391],⟨areaIndex (2,7,8),true,(47013/500000)⟩⟩, .regular ⟨.polynomial 52,[431, 435, 3, 19, 429, 10, 384],⟨areaIndex (0,3,7),true,(85761/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 25, 15, 19, 35, 444, 388],⟨areaIndex (0,2,8),true,(160073/1000000)⟩⟩, .regular ⟨.polynomial 58,[5, 20, 17, 445, 431, 26, 389],⟨areaIndex (0,8,9),true,(114707/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(114707/1000000)⟩, ⟨areaIndex (0,2,8),true,(160073/1000000)⟩, ⟨areaIndex (0,3,7),true,(85761/500000)⟩,
   ⟨areaIndex (2,7,8),true,(47013/500000)⟩, ⟨areaIndex (3,5,8),true,(157821/1000000)⟩, ⟨areaIndex (0,2,5),true,(192157/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(26521/250000)⟩, ⟨areaIndex (1,2,7),true,(129871/1000000)⟩, ⟨areaIndex (0,1,4),true,(53521/500000)⟩,
   ⟨areaIndex (2,3,4),true,(354923/1000000)⟩, ⟨areaIndex (1,5,7),true,(354797/1000000)⟩, ⟨areaIndex (1,2,3),true,(315847/1000000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[405, 19, 30, 431, 48, 430, 36],⟨areaIndex (5,8,9),true,(143169/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 423, 439, 18, 13, 424, 400],⟨areaIndex (5,7,9),true,(15581/100000)⟩⟩,
   .regular ⟨.polynomial 50,[452, 26, 14, 9, 17, 41, 389],⟨areaIndex (0,2,7),true,(83221/500000)⟩⟩, .regular ⟨.polynomial 53,[11, 29, 22, 449, 18, 26, 397],⟨areaIndex (1,3,8),true,(38911/250000)⟩⟩,
   .regular ⟨.polynomial 54,[1, 6, 427],⟨areaIndex (0,2,3),true,(107741/250000)⟩⟩, .regular ⟨.polynomial 22,[451, 32, 9],⟨areaIndex (0,3,5),true,(75671/200000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 439, 429],⟨areaIndex (1,2,3),true,(315871/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 437, 30],⟨areaIndex (1,3,4),true,(99317/250000)⟩⟩,
   .regular ⟨.polynomial 28,[431, 11, 39],⟨areaIndex (2,3,8),true,(316619/1000000)⟩⟩, .regular ⟨.polynomial 57,[426, 12, 414],⟨areaIndex (2,5,7),true,(140013/500000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 34, 40],⟨areaIndex (2,8,9),true,(294281/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(315871/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(315871/1000000)⟩, ⟨areaIndex (2,8,9),true,(294281/1000000)⟩, ⟨areaIndex (2,5,7),true,(140013/500000)⟩,
   ⟨areaIndex (2,3,8),true,(316619/1000000)⟩, ⟨areaIndex (1,3,4),true,(99317/250000)⟩, ⟨areaIndex (1,2,3),true,(315871/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(75671/200000)⟩, ⟨areaIndex (0,2,3),true,(107741/250000)⟩, ⟨areaIndex (1,3,8),true,(38911/250000)⟩,
   ⟨areaIndex (0,2,7),true,(83221/500000)⟩, ⟨areaIndex (5,7,9),true,(15581/100000)⟩, ⟨areaIndex (5,8,9),true,(143169/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[412, 438, 450, 34, 20, 400],⟨areaIndex (1,4,7),false,(314989/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[413, 439, 451, 35, 18, 1, 397],⟨areaIndex (2,5,7),false,(14119/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[414, 440, 452, 36, 28, 6, 426],⟨areaIndex (3,4,7),true,(21117/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[412, 39, 453, 12, 9, 32, 21],⟨areaIndex (3,5,7),true,(7157/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[413, 40, 454, 13, 462, 7, 42],⟨areaIndex (3,7,8),true,(32403/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[412, 21, 44, 463, 39, 450, 27],⟨areaIndex (1,7,8),true,(2134/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[410, 441, 451, 25, 39, 19, 464],⟨areaIndex (0,7,8),true,(106461/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 426, 1, 449, 469, 464, 32],⟨areaIndex (0,5,8),true,(127541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,5), 8,3,9, true⟩,[366, 425, 2, 40, 452, 26, 430],⟨areaIndex (3,8,9),true,(24143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[371, 5, 11, 444, 14, 9],⟨areaIndex (1,2,7),true,(129909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[372, 6, 12, 445, 444, 38],⟨areaIndex (2,7,9),true,(25113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[9, 428, 26, 440, 32, 437, 8],⟨areaIndex (3,4,8),true,(29727/200000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(29727/200000)⟩, ⟨areaIndex (2,7,9),true,(25113/250000)⟩, ⟨areaIndex (1,2,7),true,(129909/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(24143/200000)⟩, ⟨areaIndex (0,5,8),true,(127541/1000000)⟩, ⟨areaIndex (0,7,8),true,(106461/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(2134/15625)⟩, ⟨areaIndex (3,7,8),true,(32403/250000)⟩, ⟨areaIndex (3,5,7),true,(7157/31250)⟩,
   ⟨areaIndex (3,4,7),true,(21117/125000)⟩, ⟨areaIndex (2,5,7),false,(14119/25000)⟩, ⟨areaIndex (1,4,7),false,(314989/500000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[408, 22, 1, 14, 476, 474, 39],⟨areaIndex (0,1,7),true,(179733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[409, 24, 14, 442, 477, 475, 40],⟨areaIndex (0,1,8),true,(24361/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,1,5, true⟩,[410, 25, 15, 443, 14, 44],⟨areaIndex (1,5,8),true,(783/6250)⟩⟩, .regular ⟨.polynomial 37,[10, 432],⟨areaIndex (2,3,5),true,(364731/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 466, 454],⟨areaIndex (0,1,9),true,(365733/1000000)⟩⟩, .regular ⟨.polynomial 40,[475, 473, 5],⟨areaIndex (0,3,4),true,(66927/200000)⟩⟩,
   .regular ⟨.polynomial 41,[10, 11, 435],⟨areaIndex (0,5,7),true,(163501/500000)⟩⟩, .regular ⟨.polynomial 42,[11, 31, 30],⟨areaIndex (0,5,9),true,(385417/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 465, 455],⟨areaIndex (1,2,3),true,(315909/1000000)⟩⟩, .regular ⟨.polynomial 59,[6, 15, 438],⟨areaIndex (1,5,7),true,(44357/125000)⟩⟩,
   .regular ⟨.polynomial 44,[457, 454, 19],⟨areaIndex (2,3,4),true,(44367/125000)⟩⟩, .regular ⟨.polynomial 55,[485, 54, 6, 466, 422],⟨areaIndex (0,1,4),true,(107049/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(107049/1000000)⟩, ⟨areaIndex (2,3,4),true,(44367/125000)⟩, ⟨areaIndex (1,5,7),true,(44357/125000)⟩,
   ⟨areaIndex (1,2,3),true,(315909/1000000)⟩, ⟨areaIndex (0,5,9),true,(385417/1000000)⟩, ⟨areaIndex (0,5,7),true,(163501/500000)⟩,
   ⟨areaIndex (0,3,4),true,(66927/200000)⟩, ⟨areaIndex (0,1,9),true,(365733/1000000)⟩, ⟨areaIndex (2,3,5),true,(364731/500000)⟩,
   ⟨areaIndex (1,5,8),true,(783/6250)⟩, ⟨areaIndex (0,1,8),true,(24361/200000)⟩, ⟨areaIndex (0,1,7),true,(179733/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 46,[3, 26, 24, 459, 386],⟨areaIndex (1,2,7),true,(129921/1000000)⟩⟩, .regular ⟨.polynomial 47,[9, 449, 459, 451, 386],⟨areaIndex (3,5,9),true,(106087/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[488, 54, 6, 26, 425],⟨areaIndex (0,2,5),true,(38441/200000)⟩⟩, .regular ⟨.polynomial 8,[11, 444, 456, 23, 25],⟨areaIndex (3,5,8),true,(31567/200000)⟩⟩,
   .regular ⟨.polynomial 56,[30, 486, 445, 35, 457, 42, 435],⟨areaIndex (2,7,8),true,(23513/250000)⟩⟩, .regular ⟨.polynomial 52,[475, 479, 3, 16, 473, 10, 428],⟨areaIndex (0,3,7),true,(85767/500000)⟩⟩,
   .regular ⟨.polynomial 13,[9, 22, 14, 16, 30, 488, 432],⟨areaIndex (0,2,8),true,(80053/500000)⟩⟩, .regular ⟨.polynomial 58,[5, 17, 61, 489, 475, 23, 433],⟨areaIndex (0,8,9),true,(114711/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[449, 63, 74, 475, 42, 474, 31],⟨areaIndex (5,8,9),true,(35793/250000)⟩⟩, .regular ⟨.polynomial 49,[14, 467, 483, 17, 13, 468, 444],⟨areaIndex (5,7,9),true,(155817/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[496, 23, 14, 9, 17, 36, 433],⟨areaIndex (0,2,7),true,(20813/125000)⟩⟩, .regular ⟨.polynomial 53,[11, 26, 66, 493, 18, 23, 441],⟨areaIndex (1,3,8),true,(155661/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(155661/1000000)⟩, ⟨areaIndex (0,2,7),true,(20813/125000)⟩, ⟨areaIndex (5,7,9),true,(155817/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(35793/250000)⟩, ⟨areaIndex (0,8,9),true,(114711/1000000)⟩, ⟨areaIndex (0,2,8),true,(80053/500000)⟩,
   ⟨areaIndex (0,3,7),true,(85767/500000)⟩, ⟨areaIndex (2,7,8),true,(23513/250000)⟩, ⟨areaIndex (3,5,8),true,(31567/200000)⟩,
   ⟨areaIndex (0,2,5),true,(38441/200000)⟩, ⟨areaIndex (3,5,9),true,(106087/1000000)⟩, ⟨areaIndex (1,2,7),true,(129921/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 54,[1, 6, 471],⟨areaIndex (0,2,3),true,(215519/500000)⟩⟩, .regular ⟨.polynomial 22,[495, 29, 9],⟨areaIndex (0,3,5),true,(47297/125000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 483, 473],⟨areaIndex (1,2,3),true,(315921/1000000)⟩⟩, .regular ⟨.polynomial 25,[3, 481, 27],⟨areaIndex (1,3,4),true,(24831/62500)⟩⟩,
   .regular ⟨.polynomial 28,[475, 11, 35],⟨areaIndex (2,3,8),true,(39583/125000)⟩⟩, .regular ⟨.polynomial 57,[470, 12, 458],⟨areaIndex (2,5,7),true,(70013/250000)⟩⟩,
   .regular ⟨.polynomial 30,[13, 31, 84],⟨areaIndex (2,8,9),true,(294313/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (1,2,5),true,(315921/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[456, 482, 494, 31, 20, 444],⟨areaIndex (1,4,7),false,(629977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,2,5, false⟩,[457, 483, 495, 32, 18, 1, 441],⟨areaIndex (2,5,7),false,(564747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[458, 484, 496, 33, 28, 6, 470],⟨areaIndex (3,4,7),true,(84471/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[456, 36, 497, 12, 9, 31, 21],⟨areaIndex (3,5,7),true,(114517/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(114517/500000)⟩, ⟨areaIndex (3,4,7),true,(84471/500000)⟩, ⟨areaIndex (2,5,7),false,(564747/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(629977/1000000)⟩, ⟨areaIndex (1,2,5),true,(315921/1000000)⟩, ⟨areaIndex (2,8,9),true,(294313/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(70013/250000)⟩, ⟨areaIndex (2,3,8),true,(39583/125000)⟩, ⟨areaIndex (1,3,4),true,(24831/62500)⟩,
   ⟨areaIndex (1,2,3),true,(315921/1000000)⟩, ⟨areaIndex (0,3,5),true,(47297/125000)⟩, ⟨areaIndex (0,2,3),true,(215519/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[457, 37, 498, 13, 506, 7, 39],⟨areaIndex (3,7,8),true,(129621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,7, false⟩,[456, 21, 41, 507, 36, 494, 27],⟨areaIndex (1,7,8),true,(68297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[454, 485, 495, 25, 36, 19, 508],⟨areaIndex (0,7,8),true,(26617/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 470, 1, 493, 513, 508, 32],⟨areaIndex (0,5,8),true,(15943/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[414, 4, 10, 487, 13, 8],⟨areaIndex (1,2,7),true,(129939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[415, 5, 11, 488, 487, 81],⟨areaIndex (2,7,9),true,(20091/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,4, false⟩,[8, 471, 25, 483, 31, 480, 7],⟨areaIndex (3,4,8),true,(929/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[451, 21, 1, 13, 519, 517, 38],⟨areaIndex (0,1,7),true,(179759/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,0,1, false⟩,[452, 23, 13, 485, 520, 518, 39],⟨areaIndex (0,1,8),true,(121811/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 474],⟨areaIndex (2,3,5),true,(729471/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[2, 508, 496],⟨areaIndex (0,1,9),true,(365759/1000000)⟩⟩, .regular ⟨.polynomial 41,[7, 8, 476],⟨areaIndex (0,5,7),true,(81753/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(81753/250000)⟩, ⟨areaIndex (0,1,9),true,(365759/1000000)⟩, ⟨areaIndex (2,3,5),true,(729471/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(121811/1000000)⟩, ⟨areaIndex (0,1,7),true,(179759/1000000)⟩, ⟨areaIndex (3,4,8),true,(929/6250)⟩,
   ⟨areaIndex (2,7,9),true,(20091/200000)⟩, ⟨areaIndex (1,2,7),true,(129939/1000000)⟩, ⟨areaIndex (0,5,8),true,(15943/125000)⟩,
   ⟨areaIndex (0,7,8),true,(26617/250000)⟩, ⟨areaIndex (1,7,8),true,(68297/500000)⟩, ⟨areaIndex (3,7,8),true,(129621/1000000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 42,[8, 28, 27],⟨areaIndex (0,5,9),true,(385427/1000000)⟩⟩, .regular ⟨.polynomial 43,[8, 506, 496],⟨areaIndex (1,2,3),true,(315939/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[0, 20, 18, 497, 424],⟨areaIndex (1,2,7),true,(16243/125000)⟩⟩, .regular ⟨.polynomial 47,[5, 487, 497, 489, 424],⟨areaIndex (3,5,9),true,(13261/125000)⟩⟩,
   .regular ⟨.polynomial 8,[6, 481, 493, 16, 18],⟨areaIndex (3,5,8),true,(78921/500000)⟩⟩, .regular ⟨.polynomial 56,[23, 523, 482, 28, 494, 35, 472],⟨areaIndex (2,7,8),true,(5879/62500)⟩⟩,
   .regular ⟨.polynomial 13,[4, 14, 8, 9, 22, 524, 468],⟨areaIndex (0,2,8),true,(160121/1000000)⟩⟩, .regular ⟨.polynomial 58,[3, 10, 97, 525, 511, 15, 469],⟨areaIndex (0,8,9),true,(14339/125000)⟩⟩,
   .regular ⟨.polynomial 15,[485, 99, 110, 511, 34, 510, 23],⟨areaIndex (5,8,9),true,(143173/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 503, 519, 11, 8, 504, 480],⟨areaIndex (5,7,9),true,(7791/50000)⟩⟩,
   .regular ⟨.polynomial 50,[532, 16, 9, 7, 11, 28, 469],⟨areaIndex (0,2,7),true,(41633/250000)⟩⟩, .regular ⟨.polynomial 22,[529, 19, 6],⟨areaIndex (0,3,5),true,(189193/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(189193/500000)⟩, ⟨areaIndex (0,2,7),true,(41633/250000)⟩, ⟨areaIndex (5,7,9),true,(7791/50000)⟩,
   ⟨areaIndex (5,8,9),true,(143173/1000000)⟩, ⟨areaIndex (0,8,9),true,(14339/125000)⟩, ⟨areaIndex (0,2,8),true,(160121/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(5879/62500)⟩, ⟨areaIndex (3,5,8),true,(78921/500000)⟩, ⟨areaIndex (3,5,9),true,(13261/125000)⟩,
   ⟨areaIndex (1,2,7),true,(16243/125000)⟩, ⟨areaIndex (1,2,3),true,(315939/1000000)⟩, ⟨areaIndex (0,5,9),true,(385427/1000000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 24,[20, 4, 3],⟨areaIndex (0,5,9),true,(385429/1000000)⟩⟩, .regular ⟨.polynomial 51,[10, 518, 508],⟨areaIndex (1,2,3),true,(39493/125000)⟩⟩,
   .regular ⟨.polynomial 57,[503, 8, 491],⟨areaIndex (2,5,7),true,(4376/15625)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (1,2,5),true,(39493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[485, 22, 526, 5, 4, 18, 12],⟨areaIndex (3,5,7),true,(229039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[485, 22, 533, 535, 18, 521, 108],⟨areaIndex (1,8,9),true,(68463/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[482, 513, 523, 15, 21, 11, 536],⟨areaIndex (0,7,8),true,(106471/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[441, 2, 4, 514, 5, 3],⟨areaIndex (1,2,7),true,(4061/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[442, 3, 5, 515, 514, 108],⟨areaIndex (2,7,9),true,(12557/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[443, 4, 6, 516, 443],⟨areaIndex (3,5,7),false,(33371/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[478, 12, 1, 7, 546, 544, 23],⟨areaIndex (0,1,7),true,(179771/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(179771/1000000)⟩, ⟨areaIndex (3,5,7),false,(33371/62500)⟩, ⟨areaIndex (2,7,9),true,(12557/125000)⟩,
   ⟨areaIndex (1,2,7),true,(4061/31250)⟩, ⟨areaIndex (0,7,8),true,(106471/1000000)⟩, ⟨areaIndex (1,8,9),true,(68463/200000)⟩,
   ⟨areaIndex (3,5,7),true,(229039/1000000)⟩, ⟨areaIndex (1,2,5),true,(39493/125000)⟩, ⟨areaIndex (2,5,7),true,(4376/15625)⟩,
   ⟨areaIndex (1,2,3),true,(39493/125000)⟩, ⟨areaIndex (0,5,9),true,(385429/1000000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(179771/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(365759/1000000)⟩, ⟨areaIndex (0,3,5),false,(872633/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(81753/250000)⟩, ⟨areaIndex (0,5,9),true,(385429/1000000)⟩, ⟨areaIndex (0,7,8),true,(106471/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(39493/125000)⟩, ⟨areaIndex (1,2,7),true,(4061/31250)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(699659/1000000)⟩, ⟨areaIndex (1,5,9),true,(699659/1000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,8,9),true,(68463/200000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(4376/15625)⟩, ⟨areaIndex (2,5,9),true,(699659/1000000)⟩, ⟨areaIndex (3,5,7),false,(33371/62500)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(143173/1000000)⟩]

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
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmpmmmppmmStage0
