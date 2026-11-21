module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmpmpppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((50011/100000),(168467/200000)), ((4651/25000),(589857/1000000)), ((93/250),(879679/1000000)), ((50011/100000),(907/1000)), ((87883/250000),(781741/1000000)), ((26311/40000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((226503/500000),(879679/1000000)), ((134069/1000000),(292983/500000)), ((9777/50000),(648701/1000000)), ((296657/1000000),(197821/250000)), ((71/100),(1)), ((134069/1000000),(576859/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(159951787503/250000000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(161641119/250000000)⟩,
   ⟨areaIndex (1,8,9),false,(32139993457/50000000000)⟩, ⟨areaIndex (1,3,5),false,(24567457/25000000)⟩, ⟨areaIndex (1,3,4),false,(18279894897/25000000000)⟩,
   ⟨areaIndex (0,3,9),false,(772931/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179843888507/200000000000)⟩,
   ⟨areaIndex (0,1,9),false,(4955911531/6250000000)⟩, ⟨areaIndex (0,1,4),false,(37574380457/50000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩,
   ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87883/250000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(21422743647/200000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(17737954361/50000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (159951787503/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (241351/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (161641119/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (32139993457/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (24567457/25000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (18279894897/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (772931/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (179843888507/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (4955911531/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (37574380457/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (176095620581/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (87883/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (21422743647/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (17737954361/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,7⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 3 1 2 4 8

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 0 3 1 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 0 3 2 5 8 9

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 0 9 2 3 4 7

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 3 0 2 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 1 3 0 5 7 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 5 8 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 0 3 8 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 2 4 0 1 3 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 1 3 8

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 4 7 0 1 2 3

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 8 9 0 2 3 5

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (0,1,3,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,4,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,8,9)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,3,4,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,3,4,7)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (2,5,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms29 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation36 : Relation := .fan (0,1,3) 8

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,1,4) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (0,1,9) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (0,2,4) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (0,3,7) 8

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .fan (0,3,9) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,4,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,3,4) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (1,3,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,4) 7

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,4,5) 8

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (2,5,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .fan (2,8,9) 7

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (3,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (4,5,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (4,5,9) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨0,1,5,8,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 3 1 2 4 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 3 1 5 7 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 0 3 2 4 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 4 0 3 7 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 1 7 2 3 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 3 4 5 7 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 4 3 5 8 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 7 1 2 3 5

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 5 9 2 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,3,7,8)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,8,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (1,3,7,8)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (2,4,5,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,4,7,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (4,5,8,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def terms71 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause71 : Clause := [(terms71.index facts).getD []]

theorem clause71_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause71).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms71 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms71,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation72 : Relation := .fan (0,2,9) 7

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .fan (1,4,5) 8

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (3,5,7) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨7,2,3,4,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 0 3 2 5 7 8

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 0 8 3 4 5 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 1 4 0 3 5 8

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .six 1 7 0 2 3 9

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,4,7,8)

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (3,5,7,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def terms86 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation87 : Relation := .fan (1,3,5) 7

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .fan (2,3,5) 7

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 2 4 1 3 5 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 2 7 0 3 4 5

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 5 7 0 1 3 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def terms93 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause93 : Clause := [(terms93.index facts).getD []]

theorem clause93_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause93).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms93 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms93,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms94 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hbox hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   clause71_holds S hs,
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   clause86_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   clause93_holds S hs,
   clause94_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 59, 40],⟨areaIndex (0,1,7),false,(508479/1000000)⟩⟩, .regular ⟨.polynomial 1,[66, 57, 65, 61, 11],⟨areaIndex (0,3,5),true,(99141/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[68, 32, 65, 45, 9],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 3,[66, 43, 62, 0, 14],⟨areaIndex (2,3,7),true,(106721/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[69, 34, 61, 1, 12],⟨areaIndex (1,3,9),true,(104497/1000000)⟩⟩, .regular ⟨.polynomial 5,[3, 44, 63, 46, 16],⟨areaIndex (3,5,8),true,(52359/500000)⟩⟩,
   .regular ⟨.polynomial 6,[53, 64, 44, 69, 50, 66, 17],⟨areaIndex (2,4,8),true,(2361/25000)⟩⟩, .regular ⟨.polynomial 7,[20, 72, 40, 5, 43, 65, 13],⟨areaIndex (1,5,8),true,(76429/500000)⟩⟩,
   .regular ⟨.polynomial 8,[21, 71, 33, 6, 35, 66, 14],⟨areaIndex (2,5,8),true,(76429/500000)⟩⟩, .regular ⟨.polynomial 9,[41, 57, 37, 66, 5, 62, 16],⟨areaIndex (3,4,7),true,(58839/500000)⟩⟩,
   .regular ⟨.polynomial 10,[72, 50, 38, 75, 65, 7, 15],⟨areaIndex (0,2,7),true,(173631/1000000)⟩⟩, .regular ⟨.polynomial 11,[63, 6, 59, 52, 61, 51, 22],⟨areaIndex (5,7,9),true,(94163/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(94163/1000000)⟩, ⟨areaIndex (0,2,7),true,(173631/1000000)⟩, ⟨areaIndex (3,4,7),true,(58839/500000)⟩,
   ⟨areaIndex (2,5,8),true,(76429/500000)⟩, ⟨areaIndex (1,5,8),true,(76429/500000)⟩, ⟨areaIndex (2,4,8),true,(2361/25000)⟩,
   ⟨areaIndex (3,5,8),true,(52359/500000)⟩, ⟨areaIndex (1,3,9),true,(104497/1000000)⟩, ⟨areaIndex (2,3,7),true,(106721/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(52731/500000)⟩, ⟨areaIndex (0,3,5),true,(99141/1000000)⟩, ⟨areaIndex (0,1,7),false,(508479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[63, 7, 25, 77, 62, 51, 16],⟨areaIndex (0,8,9),true,(101971/1000000)⟩⟩, .regular ⟨.polynomial 13,[42, 53, 32, 10, 41, 54, 18],⟨areaIndex (2,5,7),true,(8661/50000)⟩⟩,
   .regular ⟨.polynomial 14,[72, 51, 1, 56, 71, 52, 24],⟨areaIndex (3,8,9),true,(106913/1000000)⟩⟩, .regular ⟨.polynomial 15,[80, 43, 55, 77, 74, 62, 17],⟨areaIndex (0,1,7),true,(190981/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[81, 7, 55, 77, 74, 62, 17],⟨areaIndex (0,1,8),true,(3643/25000)⟩⟩, .regular ⟨.polynomial 17,[83, 7, 14, 72, 82, 45, 25],⟨areaIndex (1,4,7),true,(116667/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[81, 31, 16, 43, 79, 3, 19],⟨areaIndex (0,8,9),true,(21161/200000)⟩⟩, .regular ⟨.polynomial 19,[30, 3, 59],⟨areaIndex (0,3,7),false,(298249/500000)⟩⟩,
   .regular ⟨.polynomial 20,[3, 74, 58],⟨areaIndex (0,1,4),true,(8293/25000)⟩⟩, .regular ⟨.polynomial 21,[10, 69, 47],⟨areaIndex (0,2,9),true,(359631/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[76, 3, 36],⟨areaIndex (0,4,9),true,(58361/200000)⟩⟩, .regular ⟨.polynomial 23,[63, 5, 13],⟨areaIndex (1,3,4),true,(65469/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(65469/200000)⟩, ⟨areaIndex (0,4,9),true,(58361/200000)⟩, ⟨areaIndex (0,2,9),true,(359631/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(8293/25000)⟩, ⟨areaIndex (0,3,7),false,(298249/500000)⟩, ⟨areaIndex (0,8,9),true,(21161/200000)⟩,
   ⟨areaIndex (1,4,7),true,(116667/1000000)⟩, ⟨areaIndex (0,1,8),true,(3643/25000)⟩, ⟨areaIndex (0,1,7),true,(190981/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(106913/1000000)⟩, ⟨areaIndex (2,5,7),true,(8661/50000)⟩, ⟨areaIndex (0,8,9),true,(101971/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[62, 16, 42],⟨areaIndex (1,4,5),true,(169429/500000)⟩⟩, .regular ⟨.polynomial 25,[21, 53, 15],⟨areaIndex (2,3,4),true,(317399/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[12, 52, 14],⟨areaIndex (2,5,9),true,(360383/1000000)⟩⟩, .regular ⟨.polynomial 27,[21, 12, 40],⟨areaIndex (3,5,9),true,(304631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[4],⟨areaIndex (0,1,4),false,(134531/200000)⟩⟩, .regular ⟨.polynomial 28,[8],⟨areaIndex (1,3,4),false,(16707/25000)⟩⟩,
   .regular ⟨.polynomial 29,[47],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(639617/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[29],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 31,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 31,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (2,4,5),false,(682601/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(682601/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (4,5,9),false,(639617/1000000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (1,3,4),false,(16707/25000)⟩, ⟨areaIndex (0,1,4),false,(134531/200000)⟩, ⟨areaIndex (3,5,9),true,(304631/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(360383/1000000)⟩, ⟨areaIndex (2,3,4),true,(317399/1000000)⟩, ⟨areaIndex (1,4,5),true,(169429/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[47, 76, 95, 20, 14, 79, 66],⟨areaIndex (2,7,9),true,(60581/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[8, 75, 91, 20, 8],⟨areaIndex (0,1,8),false,(97331/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 76, 92, 21, 27, 83, 66],⟨areaIndex (2,7,8),true,(104147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[46, 2, 87, 28, 99, 13, 61],⟨areaIndex (3,4,7),true,(62767/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[47, 3, 88, 29, 91, 31, 53],⟨areaIndex (5,7,8),true,(101021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,1,2, false⟩,[21, 62, 90, 99, 107, 38, 86],⟨areaIndex (1,2,8),true,(47471/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[22, 63, 91, 100, 98, 66, 61],⟨areaIndex (4,5,8),true,(121999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[13, 3, 25, 83, 107, 41, 99],⟨areaIndex (0,5,7),true,(11759/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[47, 56, 78, 79, 20, 67, 66],⟨areaIndex (3,4,7),true,(15863/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[47, 0, 73, 41, 111, 110, 24],⟨areaIndex (0,1,7),true,(6839/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[48, 1, 74, 42, 13, 87, 21],⟨areaIndex (1,5,7),true,(228639/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[49, 2, 75, 43, 13, 71],⟨areaIndex (3,5,7),false,(305741/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(305741/500000)⟩, ⟨areaIndex (1,5,7),true,(228639/1000000)⟩, ⟨areaIndex (0,1,7),true,(6839/31250)⟩,
   ⟨areaIndex (3,4,7),true,(15863/125000)⟩, ⟨areaIndex (0,5,7),true,(11759/125000)⟩, ⟨areaIndex (4,5,8),true,(121999/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(47471/500000)⟩, ⟨areaIndex (5,7,8),true,(101021/1000000)⟩, ⟨areaIndex (3,4,7),true,(62767/500000)⟩,
   ⟨areaIndex (2,7,8),true,(104147/1000000)⟩, ⟨areaIndex (0,1,8),false,(97331/200000)⟩, ⟨areaIndex (2,7,9),true,(60581/500000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[50, 3, 76, 44, 12, 13],⟨areaIndex (4,5,7),false,(515763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[13, 6, 40, 42, 49, 18],⟨areaIndex (2,8,9),false,(573957/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[50, 65, 13, 78, 8, 88, 83],⟨areaIndex (1,7,8),true,(60159/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[1, 63, 14, 12, 25, 74, 73],⟨areaIndex (3,4,7),true,(1617/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[4, 11, 73, 46, 117, 116, 6],⟨areaIndex (0,1,8),true,(213841/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 12, 74, 47, 116, 114, 42],⟨areaIndex (0,2,8),true,(206097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 13, 75, 48, 51, 21, 99],⟨areaIndex (1,2,8),true,(48477/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[6, 14, 71, 12, 77, 27, 75],⟨areaIndex (3,8,9),true,(3279/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 69, 70, 13, 111, 12, 104],⟨areaIndex (0,7,8),true,(601/5000)⟩⟩, .regular ⟨.polynomial 33,[0, 6],⟨areaIndex (0,1,3),true,(93421/125000)⟩⟩,
   .regular ⟨.polynomial 34,[1, 19],⟨areaIndex (0,2,3),true,(731197/1000000)⟩⟩, .regular ⟨.polynomial 35,[8, 18],⟨areaIndex (1,3,5),true,(728189/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(728189/1000000)⟩, ⟨areaIndex (0,2,3),true,(731197/1000000)⟩, ⟨areaIndex (0,1,3),true,(93421/125000)⟩,
   ⟨areaIndex (0,7,8),true,(601/5000)⟩, ⟨areaIndex (3,8,9),true,(3279/25000)⟩, ⟨areaIndex (1,2,8),true,(48477/500000)⟩,
   ⟨areaIndex (0,2,8),true,(206097/1000000)⟩, ⟨areaIndex (0,1,8),true,(213841/1000000)⟩, ⟨areaIndex (3,4,7),true,(1617/12500)⟩,
   ⟨areaIndex (1,7,8),true,(60159/500000)⟩, ⟨areaIndex (2,8,9),false,(573957/1000000)⟩, ⟨areaIndex (4,5,7),false,(515763/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 0,[71, 14, 100],⟨areaIndex (0,3,7),false,(568631/1000000)⟩⟩, .regular ⟨.polynomial 36,[72, 8, 119],⟨areaIndex (1,3,8),false,(286819/500000)⟩⟩,
   .regular ⟨.polynomial 37,[9, 116, 100],⟨areaIndex (0,1,4),true,(399841/1000000)⟩⟩, .regular ⟨.polynomial 38,[17, 111, 97],⟨areaIndex (0,1,9),true,(25303/62500)⟩⟩,
   .regular ⟨.polynomial 39,[10, 118, 57],⟨areaIndex (0,2,4),true,(393537/1000000)⟩⟩, .regular ⟨.polynomial 40,[123, 8, 86],⟨areaIndex (0,3,7),true,(1531/5000)⟩⟩,
   .regular ⟨.polynomial 41,[124, 47, 10],⟨areaIndex (0,3,9),true,(65993/200000)⟩⟩, .regular ⟨.polynomial 42,[121, 10, 83],⟨areaIndex (0,4,7),true,(1531/5000)⟩⟩,
   .regular ⟨.polynomial 43,[108, 50, 16],⟨areaIndex (1,3,4),true,(339027/1000000)⟩⟩, .regular ⟨.polynomial 44,[109, 18, 90],⟨areaIndex (1,3,8),true,(153159/500000)⟩⟩,
   .regular ⟨.polynomial 45,[66, 98, 18],⟨areaIndex (2,3,4),true,(329081/1000000)⟩⟩, .regular ⟨.polynomial 46,[64, 62, 28],⟨areaIndex (2,4,5),true,(369297/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(369297/1000000)⟩, ⟨areaIndex (2,3,4),true,(329081/1000000)⟩, ⟨areaIndex (1,3,8),true,(153159/500000)⟩,
   ⟨areaIndex (1,3,4),true,(339027/1000000)⟩, ⟨areaIndex (0,4,7),true,(1531/5000)⟩, ⟨areaIndex (0,3,9),true,(65993/200000)⟩,
   ⟨areaIndex (0,3,7),true,(1531/5000)⟩, ⟨areaIndex (0,2,4),true,(393537/1000000)⟩, ⟨areaIndex (0,1,9),true,(25303/62500)⟩,
   ⟨areaIndex (0,1,4),true,(399841/1000000)⟩, ⟨areaIndex (1,3,8),false,(286819/500000)⟩, ⟨areaIndex (0,3,7),false,(568631/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 47,[100, 35, 87],⟨areaIndex (2,4,9),true,(153581/500000)⟩⟩, .regular ⟨.polynomial 48,[59, 36, 61],⟨areaIndex (2,5,9),true,(77709/200000)⟩⟩,
   .regular ⟨.polynomial 49,[35, 37, 86],⟨areaIndex (2,8,9),true,(318309/1000000)⟩⟩, .regular ⟨.polynomial 50,[69, 19, 88],⟨areaIndex (3,5,9),true,(164439/500000)⟩⟩,
   .regular ⟨.polynomial 51,[33, 92, 35],⟨areaIndex (4,5,7),true,(15801/50000)⟩⟩, .regular ⟨.polynomial 52,[34, 91, 90],⟨areaIndex (4,5,9),true,(307999/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[20, 134, 142, 138, 49],⟨areaIndex (0,3,5),true,(118139/1000000)⟩⟩, .regular ⟨.polynomial 53,[143, 60, 15, 130, 41],⟨areaIndex (0,5,9),true,(48793/500000)⟩⟩,
   .regular ⟨.polynomial 54,[146, 62, 17, 125, 79],⟨areaIndex (1,2,4),true,(23617/250000)⟩⟩, .regular ⟨.polynomial 2,[147, 111, 22, 124, 88],⟨areaIndex (1,2,3),true,(110447/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[23, 122, 16, 0, 93],⟨areaIndex (2,3,7),true,(115641/1000000)⟩⟩, .regular ⟨.polynomial 4,[25, 113, 16, 1, 91],⟨areaIndex (1,3,9),true,(117823/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(117823/1000000)⟩, ⟨areaIndex (2,3,7),true,(115641/1000000)⟩, ⟨areaIndex (1,2,3),true,(110447/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(23617/250000)⟩, ⟨areaIndex (0,5,9),true,(48793/500000)⟩, ⟨areaIndex (0,3,5),true,(118139/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(307999/1000000)⟩, ⟨areaIndex (4,5,7),true,(15801/50000)⟩, ⟨areaIndex (3,5,9),true,(164439/500000)⟩,
   ⟨areaIndex (2,8,9),true,(318309/1000000)⟩, ⟨areaIndex (2,5,9),true,(77709/200000)⟩, ⟨areaIndex (2,4,9),true,(153581/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 5,[5, 14, 142, 24, 95],⟨areaIndex (3,5,8),true,(23603/200000)⟩⟩, .regular ⟨.polynomial 55,[26, 109, 6, 14, 51],⟨areaIndex (0,3,4),true,(117837/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[5, 20, 114, 28, 131, 0, 94],⟨areaIndex (1,4,7),true,(2433/20000)⟩⟩, .regular ⟨.polynomial 6,[6, 145, 125, 28, 32, 1, 98],⟨areaIndex (2,4,8),true,(50093/500000)⟩⟩,
   .regular ⟨.polynomial 57,[41, 146, 47, 30, 37, 9, 27],⟨areaIndex (1,5,8),true,(97583/500000)⟩⟩, .regular ⟨.polynomial 58,[1, 22, 14, 3, 16, 147, 97],⟨areaIndex (4,8,9),true,(55121/500000)⟩⟩,
   .regular ⟨.polynomial 8,[103, 31, 15, 11, 16, 148, 96],⟨areaIndex (2,5,8),true,(9169/50000)⟩⟩, .regular ⟨.polynomial 9,[20, 139, 119, 24, 8, 68, 98],⟨areaIndex (3,4,7),true,(136939/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 132, 120, 34, 24, 10, 62],⟨areaIndex (0,2,7),true,(209377/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 9, 141, 33, 13, 133, 104],⟨areaIndex (5,7,9),true,(9981/100000)⟩⟩,
   .regular ⟨.polynomial 13,[22, 134, 17, 12, 122, 34, 64],⟨areaIndex (2,5,7),true,(102479/500000)⟩⟩, .regular ⟨.polynomial 59,[29, 133, 38, 26, 153, 8, 66],⟨areaIndex (3,7,8),true,(14967/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14967/125000)⟩, ⟨areaIndex (2,5,7),true,(102479/500000)⟩, ⟨areaIndex (5,7,9),true,(9981/100000)⟩,
   ⟨areaIndex (0,2,7),true,(209377/1000000)⟩, ⟨areaIndex (3,4,7),true,(136939/1000000)⟩, ⟨areaIndex (2,5,8),true,(9169/50000)⟩,
   ⟨areaIndex (4,8,9),true,(55121/500000)⟩, ⟨areaIndex (1,5,8),true,(97583/500000)⟩, ⟨areaIndex (2,4,8),true,(50093/500000)⟩,
   ⟨areaIndex (1,4,7),true,(2433/20000)⟩, ⟨areaIndex (0,3,4),true,(117837/1000000)⟩, ⟨areaIndex (3,5,8),true,(23603/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 60,[20, 141, 22, 136, 126, 49, 62],⟨areaIndex (1,7,9),true,(19401/200000)⟩⟩, .regular ⟨.polynomial 61,[20, 127, 3, 26, 19, 14, 63],⟨areaIndex (4,7,9),true,(53943/500000)⟩⟩,
   .regular ⟨.polynomial 62,[13, 25, 111, 27, 22, 10, 62],⟨areaIndex (3,8,9),true,(14621/100000)⟩⟩, .regular ⟨.polynomial 63,[17, 22, 39, 127, 66, 7, 65],⟨areaIndex (1,4,7),true,(12907/100000)⟩⟩,
   .regular ⟨.polynomial 64,[29, 6, 128, 24, 17, 22, 69],⟨areaIndex (3,4,7),true,(4293/31250)⟩⟩, .regular ⟨.polynomial 18,[42, 114, 22, 26, 162, 2, 67],⟨areaIndex (0,8,9),true,(65713/500000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 150, 65],⟨areaIndex (0,2,9),true,(423539/1000000)⟩⟩, .regular ⟨.polynomial 65,[161, 46, 7],⟨areaIndex (0,3,7),true,(41617/125000)⟩⟩,
   .regular ⟨.polynomial 66,[162, 2, 5],⟨areaIndex (0,3,9),true,(92659/250000)⟩⟩, .regular ⟨.polynomial 23,[145, 5, 4],⟨areaIndex (1,3,4),true,(179723/500000)⟩⟩,
   .regular ⟨.polynomial 67,[146, 55, 10],⟨areaIndex (1,3,8),true,(166527/500000)⟩⟩, .regular ⟨.polynomial 24,[145, 18, 64],⟨areaIndex (1,4,5),true,(82033/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(82033/200000)⟩, ⟨areaIndex (1,3,8),true,(166527/500000)⟩, ⟨areaIndex (1,3,4),true,(179723/500000)⟩,
   ⟨areaIndex (0,3,9),true,(92659/250000)⟩, ⟨areaIndex (0,3,7),true,(41617/125000)⟩, ⟨areaIndex (0,2,9),true,(423539/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(65713/500000)⟩, ⟨areaIndex (3,4,7),true,(4293/31250)⟩, ⟨areaIndex (1,4,7),true,(12907/100000)⟩,
   ⟨areaIndex (3,8,9),true,(14621/100000)⟩, ⟨areaIndex (4,7,9),true,(53943/500000)⟩, ⟨areaIndex (1,7,9),true,(19401/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 25,[25, 136, 7],⟨areaIndex (2,3,4),true,(346017/1000000)⟩⟩, .regular ⟨.polynomial 68,[21, 18, 66],⟨areaIndex (2,4,5),true,(81113/200000)⟩⟩,
   .regular ⟨.polynomial 69,[138, 73, 12],⟨areaIndex (2,4,9),true,(5032/15625)⟩⟩, .regular ⟨.polynomial 26,[16, 74, 17],⟨areaIndex (2,5,9),true,(42593/100000)⟩⟩,
   .regular ⟨.polynomial 70,[69, 22, 125],⟨areaIndex (4,5,9),true,(325241/1000000)⟩⟩, .regular ⟨.polynomial 28,[7],⟨areaIndex (0,1,4),false,(320277/500000)⟩⟩,
   .regular ⟨.polynomial 28,[51],⟨areaIndex (1,3,4),false,(600159/1000000)⟩⟩, .regular ⟨.polynomial 29,[2],⟨areaIndex (2,5,9),false,(674759/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (4,5,9),false,(57407/100000)⟩⟩, .regular ⟨.polynomial 30,[35],⟨areaIndex (1,2,5),true,(110447/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[9],⟨areaIndex (2,4,5),false,(653983/1000000)⟩⟩, .regular ⟨.polynomial 32,[9],⟨areaIndex (2,3,4),false,(118887/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(118887/200000)⟩, ⟨areaIndex (2,4,5),false,(653983/1000000)⟩, ⟨areaIndex (1,2,5),true,(110447/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(57407/100000)⟩, ⟨areaIndex (2,5,9),false,(674759/1000000)⟩, ⟨areaIndex (1,3,4),false,(600159/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(320277/500000)⟩, ⟨areaIndex (4,5,9),true,(325241/1000000)⟩, ⟨areaIndex (2,5,9),true,(42593/100000)⟩,
   ⟨areaIndex (2,4,9),true,(5032/15625)⟩, ⟨areaIndex (2,4,5),true,(81113/200000)⟩, ⟨areaIndex (2,3,4),true,(346017/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[131, 160, 16, 74, 57, 5],⟨areaIndex (1,4,7),false,(66899/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[132, 161, 17, 75, 62, 39],⟨areaIndex (2,3,7),true,(23799/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[133, 162, 18, 76, 183, 4, 88],⟨areaIndex (2,5,7),false,(52081/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[134, 163, 19, 77, 20, 166, 153],⟨areaIndex (2,7,9),true,(15989/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[135, 164, 20, 78, 38, 18],⟨areaIndex (3,4,7),true,(37091/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,1, true⟩,[136, 18, 183, 72, 136],⟨areaIndex (0,1,8),false,(18177/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[137, 19, 184, 73, 47, 66],⟨areaIndex (3,5,8),true,(60801/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[138, 20, 185, 74, 22, 43],⟨areaIndex (3,8,9),true,(152643/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[14, 166, 182, 75, 35, 173, 156],⟨areaIndex (2,7,8),true,(13737/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[136, 5, 177, 36, 180, 38, 142],⟨areaIndex (5,7,8),true,(105111/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[69, 34, 73, 188, 186, 154, 53],⟨areaIndex (4,5,8),true,(5179/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[16, 6, 31, 171, 195, 52, 187],⟨areaIndex (0,5,7),true,(49203/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(49203/500000)⟩, ⟨areaIndex (4,5,8),true,(5179/40000)⟩, ⟨areaIndex (5,7,8),true,(105111/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(13737/125000)⟩, ⟨areaIndex (3,8,9),true,(152643/1000000)⟩, ⟨areaIndex (3,5,8),true,(60801/500000)⟩,
   ⟨areaIndex (0,1,8),false,(18177/40000)⟩, ⟨areaIndex (3,4,7),true,(37091/250000)⟩, ⟨areaIndex (2,7,9),true,(15989/125000)⟩,
   ⟨areaIndex (2,5,7),false,(52081/125000)⟩, ⟨areaIndex (2,3,7),true,(23799/200000)⟩, ⟨areaIndex (1,4,7),false,(66899/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[70, 36, 81, 172, 175, 162, 57],⟨areaIndex (2,7,9),true,(129527/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[13, 8, 161, 11, 199, 75, 70],⟨areaIndex (0,1,7),true,(321/1250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 162, 12, 16, 74, 26],⟨areaIndex (1,5,7),true,(267091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 163, 13, 80, 28, 173],⟨areaIndex (1,7,8),true,(131543/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[16, 11, 164, 14, 102, 160],⟨areaIndex (3,5,7),false,(282459/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[18, 6, 46, 49, 26, 24],⟨areaIndex (4,8,9),true,(113583/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[22, 44, 5, 43, 27, 25],⟨areaIndex (4,7,9),true,(11007/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[2, 9, 43, 12, 81, 203, 5],⟨areaIndex (0,1,8),true,(250013/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[3, 10, 44, 13, 81, 201, 47],⟨areaIndex (0,2,8),true,(59199/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[4, 11, 45, 14, 59, 23, 186],⟨areaIndex (1,2,8),true,(12493/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 155, 4, 11, 74, 10, 190],⟨areaIndex (0,7,8),true,(4019/31250)⟩⟩, .regular ⟨.polynomial 33,[0, 7],⟨areaIndex (0,1,3),true,(767001/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(767001/1000000)⟩, ⟨areaIndex (0,7,8),true,(4019/31250)⟩, ⟨areaIndex (1,2,8),true,(12493/125000)⟩,
   ⟨areaIndex (0,2,8),true,(59199/250000)⟩, ⟨areaIndex (0,1,8),true,(250013/1000000)⟩, ⟨areaIndex (4,7,9),true,(11007/100000)⟩,
   ⟨areaIndex (4,8,9),true,(113583/1000000)⟩, ⟨areaIndex (3,5,7),false,(282459/500000)⟩, ⟨areaIndex (1,7,8),true,(131543/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(267091/1000000)⟩, ⟨areaIndex (0,1,7),true,(321/1250)⟩, ⟨areaIndex (2,7,9),true,(129527/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 34,[1, 15],⟨areaIndex (0,2,3),true,(372677/500000)⟩⟩, .regular ⟨.polynomial 35,[9, 15],⟨areaIndex (1,3,5),true,(46469/62500)⟩⟩,
   .regular ⟨.polynomial 71,[17, 16],⟨areaIndex (2,3,5),true,(721857/1000000)⟩⟩, .regular ⟨.polynomial 0,[158, 13, 187],⟨areaIndex (0,3,7),false,(530679/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[14, 196, 51],⟨areaIndex (0,1,9),true,(89361/200000)⟩⟩, .regular ⟨.polynomial 39,[8, 203, 61],⟨areaIndex (0,2,4),true,(214991/500000)⟩⟩,
   .regular ⟨.polynomial 72,[57, 198, 17],⟨areaIndex (0,2,9),true,(13497/31250)⟩⟩, .regular ⟨.polynomial 40,[209, 8, 55],⟨areaIndex (0,3,7),true,(10667/31250)⟩⟩,
   .regular ⟨.polynomial 41,[210, 50, 24],⟨areaIndex (0,3,9),true,(377069/1000000)⟩⟩, .regular ⟨.polynomial 42,[207, 10, 169],⟨areaIndex (0,4,7),true,(19663/62500)⟩⟩,
   .regular ⟨.polynomial 43,[194, 54, 29],⟨areaIndex (1,3,4),true,(185217/500000)⟩⟩, .regular ⟨.polynomial 73,[193, 66, 24],⟨areaIndex (1,4,5),true,(417641/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(417641/1000000)⟩, ⟨areaIndex (1,3,4),true,(185217/500000)⟩, ⟨areaIndex (0,4,7),true,(19663/62500)⟩,
   ⟨areaIndex (0,3,9),true,(377069/1000000)⟩, ⟨areaIndex (0,3,7),true,(10667/31250)⟩, ⟨areaIndex (0,2,9),true,(13497/31250)⟩,
   ⟨areaIndex (0,2,4),true,(214991/500000)⟩, ⟨areaIndex (0,1,9),true,(89361/200000)⟩, ⟨areaIndex (0,3,7),false,(530679/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(721857/1000000)⟩, ⟨areaIndex (1,3,5),true,(46469/62500)⟩, ⟨areaIndex (0,2,3),true,(372677/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 45,[34, 184, 31],⟨areaIndex (2,3,4),true,(360359/1000000)⟩⟩, .regular ⟨.polynomial 46,[69, 66, 26],⟨areaIndex (2,4,5),true,(413041/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[186, 25, 19],⟨areaIndex (2,4,9),true,(332597/1000000)⟩⟩, .regular ⟨.polynomial 49,[30, 26, 171],⟨areaIndex (2,8,9),true,(332423/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[33, 64, 30],⟨areaIndex (3,5,7),true,(346449/1000000)⟩⟩, .regular ⟨.polynomial 51,[30, 177, 31],⟨areaIndex (4,5,7),true,(163793/500000)⟩⟩,
   .regular ⟨.polynomial 1,[18, 218, 226, 76, 48],⟨areaIndex (0,3,5),true,(64233/500000)⟩⟩, .regular ⟨.polynomial 53,[227, 61, 14, 214, 37],⟨areaIndex (0,5,9),true,(118337/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[46, 194, 207, 17, 48],⟨areaIndex (1,2,3),true,(114713/1000000)⟩⟩, .regular ⟨.polynomial 76,[47, 193, 210, 7, 42],⟨areaIndex (1,2,4),true,(116847/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 206, 14, 1, 177],⟨areaIndex (2,3,7),true,(123199/1000000)⟩⟩, .regular ⟨.polynomial 4,[23, 197, 14, 2, 175],⟨areaIndex (1,3,9),true,(31857/250000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(31857/250000)⟩, ⟨areaIndex (2,3,7),true,(123199/1000000)⟩, ⟨areaIndex (1,2,4),true,(116847/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(114713/1000000)⟩, ⟨areaIndex (0,5,9),true,(118337/1000000)⟩, ⟨areaIndex (0,3,5),true,(64233/500000)⟩,
   ⟨areaIndex (4,5,7),true,(163793/500000)⟩, ⟨areaIndex (3,5,7),true,(346449/1000000)⟩, ⟨areaIndex (2,8,9),true,(332423/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(332597/1000000)⟩, ⟨areaIndex (2,4,5),true,(413041/1000000)⟩, ⟨areaIndex (2,3,4),true,(360359/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[23, 192, 5, 11, 134],⟨areaIndex (0,3,4),true,(63733/500000)⟩⟩, .regular ⟨.polynomial 77,[214, 7, 34, 197, 48],⟨areaIndex (2,5,7),true,(206673/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[3, 8, 198, 9, 47],⟨areaIndex (3,4,7),true,(34839/200000)⟩⟩, .regular ⟨.polynomial 79,[199, 77, 38, 9, 48],⟨areaIndex (4,7,9),true,(62059/500000)⟩⟩,
   .regular ⟨.polynomial 56,[6, 20, 200, 28, 217, 3, 180],⟨areaIndex (1,4,7),true,(136863/1000000)⟩⟩, .regular ⟨.polynomial 6,[7, 231, 211, 28, 31, 4, 184],⟨areaIndex (2,4,8),true,(52769/500000)⟩⟩,
   .regular ⟨.polynomial 57,[39, 232, 44, 30, 38, 11, 26],⟨areaIndex (1,5,8),true,(230569/1000000)⟩⟩, .regular ⟨.polynomial 58,[1, 22, 15, 6, 16, 233, 183],⟨areaIndex (4,8,9),true,(62887/500000)⟩⟩,
   .regular ⟨.polynomial 80,[6, 234, 46, 31, 47, 13, 28],⟨areaIndex (2,5,8),true,(210453/1000000)⟩⟩, .regular ⟨.polynomial 81,[201, 34, 15, 235, 6, 228, 40],⟨areaIndex (0,4,8),true,(51889/500000)⟩⟩,
   .regular ⟨.polynomial 10,[28, 218, 206, 34, 24, 13, 63],⟨areaIndex (0,2,7),true,(15351/62500)⟩⟩, .regular ⟨.polynomial 11,[47, 11, 227, 33, 15, 219, 190],⟨areaIndex (5,7,9),true,(105273/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(105273/1000000)⟩, ⟨areaIndex (0,2,7),true,(15351/62500)⟩, ⟨areaIndex (0,4,8),true,(51889/500000)⟩,
   ⟨areaIndex (2,5,8),true,(210453/1000000)⟩, ⟨areaIndex (4,8,9),true,(62887/500000)⟩, ⟨areaIndex (1,5,8),true,(230569/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(52769/500000)⟩, ⟨areaIndex (1,4,7),true,(136863/1000000)⟩, ⟨areaIndex (4,7,9),true,(62059/500000)⟩,
   ⟨areaIndex (3,4,7),true,(34839/200000)⟩, ⟨areaIndex (2,5,7),true,(206673/1000000)⟩, ⟨areaIndex (0,3,4),true,(63733/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 13,[22, 220, 18, 15, 208, 34, 65],⟨areaIndex (2,5,7),true,(241831/1000000)⟩⟩, .regular ⟨.polynomial 82,[18, 219, 232, 26, 239, 25, 67],⟨areaIndex (3,5,8),true,(133069/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[30, 220, 39, 27, 240, 9, 68],⟨areaIndex (3,7,8),true,(143803/1000000)⟩⟩, .regular ⟨.polynomial 83,[213, 49, 30, 228, 32, 223, 191],⟨areaIndex (1,7,9),true,(4409/40000)⟩⟩,
   .regular ⟨.polynomial 63,[19, 22, 38, 212, 66, 13, 150],⟨areaIndex (1,4,7),true,(138879/1000000)⟩⟩, .regular ⟨.polynomial 20,[45, 7, 223],⟨areaIndex (0,1,4),true,(446791/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[244, 43, 3],⟨areaIndex (0,3,7),true,(365411/1000000)⟩⟩, .regular ⟨.polynomial 84,[9, 44, 203],⟨areaIndex (0,4,7),true,(162693/500000)⟩⟩,
   .regular ⟨.polynomial 23,[228, 3, 17],⟨areaIndex (1,3,4),true,(203037/500000)⟩⟩, .regular ⟨.polynomial 67,[229, 53, 6],⟨areaIndex (1,3,8),true,(184173/500000)⟩⟩,
   .regular ⟨.polynomial 24,[228, 15, 59],⟨areaIndex (1,4,5),true,(113261/250000)⟩⟩, .regular ⟨.polynomial 25,[24, 219, 20],⟨areaIndex (2,3,4),true,(195197/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(195197/500000)⟩, ⟨areaIndex (1,4,5),true,(113261/250000)⟩, ⟨areaIndex (1,3,8),true,(184173/500000)⟩,
   ⟨areaIndex (1,3,4),true,(203037/500000)⟩, ⟨areaIndex (0,4,7),true,(162693/500000)⟩, ⟨areaIndex (0,3,7),true,(365411/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(446791/1000000)⟩, ⟨areaIndex (1,4,7),true,(138879/1000000)⟩, ⟨areaIndex (1,7,9),true,(4409/40000)⟩,
   ⟨areaIndex (3,7,8),true,(143803/1000000)⟩, ⟨areaIndex (3,5,8),true,(133069/1000000)⟩, ⟨areaIndex (2,5,7),true,(241831/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 68,[18, 15, 61],⟨areaIndex (2,4,5),true,(222733/500000)⟩⟩, .regular ⟨.polynomial 69,[221, 60, 21],⟨areaIndex (2,4,9),true,(69329/200000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 61, 14],⟨areaIndex (2,5,9),true,(476631/1000000)⟩⟩, .regular ⟨.polynomial 85,[13, 12, 65],⟨areaIndex (3,5,7),true,(381983/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[65, 20, 209],⟨areaIndex (4,5,9),true,(348249/1000000)⟩⟩, .regular ⟨.polynomial 86,[28],⟨areaIndex (0,1,3),false,(436267/500000)⟩⟩,
   .regular ⟨.polynomial 86,[54],⟨areaIndex (0,3,4),false,(232999/1000000)⟩⟩, .regular ⟨.polynomial 28,[10],⟨areaIndex (0,1,4),false,(296963/500000)⟩⟩,
   .regular ⟨.polynomial 28,[14],⟨areaIndex (1,3,4),false,(553209/1000000)⟩⟩, .regular ⟨.polynomial 29,[4],⟨areaIndex (2,5,9),false,(651751/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[7],⟨areaIndex (4,5,9),false,(523369/1000000)⟩⟩, .regular ⟨.polynomial 30,[38],⟨areaIndex (1,2,5),true,(114713/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(114713/1000000)⟩, ⟨areaIndex (4,5,9),false,(523369/1000000)⟩, ⟨areaIndex (2,5,9),false,(651751/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(553209/1000000)⟩, ⟨areaIndex (0,1,4),false,(296963/500000)⟩, ⟨areaIndex (0,3,4),false,(232999/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(436267/500000)⟩, ⟨areaIndex (4,5,9),true,(348249/1000000)⟩, ⟨areaIndex (3,5,7),true,(381983/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(476631/1000000)⟩, ⟨areaIndex (2,4,9),true,(69329/200000)⟩, ⟨areaIndex (2,4,5),true,(222733/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 32,[12],⟨areaIndex (2,4,5),false,(304803/500000)⟩⟩, .regular ⟨.polynomial 32,[12],⟨areaIndex (2,3,4),false,(277267/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[8, 246, 19, 72, 8],⟨areaIndex (0,1,7),false,(414123/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,3, false⟩,[9, 247, 20, 73, 9],⟨areaIndex (0,3,7),false,(261367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 248, 21, 74, 8, 9],⟨areaIndex (0,4,7),false,(106099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,3, false⟩,[11, 249, 22, 75, 64, 44],⟨areaIndex (2,3,7),true,(25497/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,5, false⟩,[12, 250, 23, 76, 271, 6, 176],⟨areaIndex (2,5,7),false,(23283/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[13, 251, 24, 77, 42, 22],⟨areaIndex (3,4,7),true,(91823/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[14, 22, 270, 72, 49, 66],⟨areaIndex (3,5,8),true,(133479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[222, 29, 261, 79, 264, 38, 226],⟨areaIndex (5,7,8),true,(54567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[6, 31, 71, 272, 270, 238, 52],⟨areaIndex (4,5,8),true,(26947/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[6, 231, 72, 37, 281, 49, 260],⟨areaIndex (1,2,8),true,(50113/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(50113/500000)⟩, ⟨areaIndex (4,5,8),true,(26947/200000)⟩, ⟨areaIndex (5,7,8),true,(54567/500000)⟩,
   ⟨areaIndex (3,5,8),true,(133479/1000000)⟩, ⟨areaIndex (3,4,7),true,(91823/500000)⟩, ⟨areaIndex (2,5,7),false,(23283/62500)⟩,
   ⟨areaIndex (2,3,7),true,(25497/200000)⟩, ⟨areaIndex (0,4,7),false,(106099/250000)⟩, ⟨areaIndex (0,3,7),false,(261367/500000)⟩,
   ⟨areaIndex (0,1,7),false,(414123/1000000)⟩, ⟨areaIndex (2,3,4),false,(277267/500000)⟩, ⟨areaIndex (2,4,5),false,(304803/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 31, 256, 16, 17],⟨areaIndex (0,4,7),false,(201737/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,5, true⟩,[16, 5, 32, 257, 281, 54, 273],⟨areaIndex (0,5,7),true,(101903/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 6, 246, 8, 14, 72, 27],⟨areaIndex (1,5,7),true,(297947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 7, 247, 9, 3, 29, 257],⟨areaIndex (1,7,8),true,(14157/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 8, 248, 10, 186, 244],⟨areaIndex (3,5,7),false,(524993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,9, true⟩,[16, 6, 44, 47, 27, 24],⟨areaIndex (4,8,9),true,(27381/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[1, 8, 39, 9, 77, 283, 43],⟨areaIndex (0,2,8),true,(267411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 9, 40, 10, 76, 42],⟨areaIndex (2,5,8),true,(105771/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[21, 237, 2, 9, 36, 6, 272],⟨areaIndex (0,7,8),true,(68311/500000)⟩⟩, .regular ⟨.polynomial 33,[0, 5],⟨areaIndex (0,1,3),true,(392521/500000)⟩⟩,
   .regular ⟨.polynomial 39,[3, 48, 52],⟨areaIndex (0,2,4),true,(476727/1000000)⟩⟩, .regular ⟨.polynomial 40,[285, 2, 44],⟨areaIndex (0,3,7),true,(14937/40000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(14937/40000)⟩, ⟨areaIndex (0,2,4),true,(476727/1000000)⟩, ⟨areaIndex (0,1,3),true,(392521/500000)⟩,
   ⟨areaIndex (0,7,8),true,(68311/500000)⟩, ⟨areaIndex (2,5,8),true,(105771/500000)⟩, ⟨areaIndex (0,2,8),true,(267411/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(27381/200000)⟩, ⟨areaIndex (3,5,7),false,(524993/1000000)⟩, ⟨areaIndex (1,7,8),true,(14157/100000)⟩,
   ⟨areaIndex (1,5,7),true,(297947/1000000)⟩, ⟨areaIndex (0,5,7),true,(101903/1000000)⟩, ⟨areaIndex (0,4,7),false,(201737/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 42,[50, 3, 244],⟨areaIndex (0,4,7),true,(1667/5000)⟩⟩, .regular ⟨.polynomial 87,[269, 10, 33],⟨areaIndex (1,3,5),true,(77293/100000)⟩⟩,
   .regular ⟨.polynomial 44,[270, 10, 47],⟨areaIndex (1,3,8),true,(378373/1000000)⟩⟩, .regular ⟨.polynomial 88,[21, 50, 35],⟨areaIndex (2,3,5),true,(751299/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[58, 8, 17],⟨areaIndex (2,4,5),true,(90363/200000)⟩⟩, .regular ⟨.polynomial 74,[20, 50, 19],⟨areaIndex (3,5,7),true,(24151/62500)⟩⟩,
   .regular ⟨.polynomial 51,[19, 250, 20],⟨areaIndex (4,5,7),true,(336869/1000000)⟩⟩, .regular ⟨.polynomial 1,[9, 291, 299, 66, 35],⟨areaIndex (0,3,5),true,(28577/200000)⟩⟩,
   .regular ⟨.polynomial 75,[32, 266, 279, 4, 34],⟨areaIndex (1,2,3),true,(123573/1000000)⟩⟩, .regular ⟨.polynomial 76,[33, 265, 282, 4, 26],⟨areaIndex (1,2,4),true,(141431/1000000)⟩⟩,
   .regular ⟨.polynomial 89,[59, 278, 10, 283, 31],⟨areaIndex (2,3,7),true,(69509/500000)⟩⟩, .regular ⟨.polynomial 77,[284, 4, 20, 267, 28],⟨areaIndex (1,4,7),true,(158479/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(158479/1000000)⟩, ⟨areaIndex (2,3,7),true,(69509/500000)⟩, ⟨areaIndex (1,2,4),true,(141431/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(123573/1000000)⟩, ⟨areaIndex (0,3,5),true,(28577/200000)⟩, ⟨areaIndex (4,5,7),true,(336869/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(24151/62500)⟩, ⟨areaIndex (2,4,5),true,(90363/200000)⟩, ⟨areaIndex (2,3,5),true,(751299/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(378373/1000000)⟩, ⟨areaIndex (1,3,5),true,(77293/100000)⟩, ⟨areaIndex (0,4,7),true,(1667/5000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 78,[1, 5, 268, 6, 29],⟨areaIndex (3,4,7),true,(111089/500000)⟩⟩, .regular ⟨.polynomial 81,[265, 16, 6, 299, 0, 292, 20],⟨areaIndex (0,4,8),true,(61617/500000)⟩⟩,
   .regular ⟨.polynomial 10,[15, 282, 270, 16, 13, 5, 41],⟨areaIndex (0,2,7),true,(286589/1000000)⟩⟩, .regular ⟨.polynomial 13,[10, 283, 8, 6, 271, 13, 32],⟨areaIndex (1,3,4),true,(52187/125000)⟩⟩,
   .regular ⟨.polynomial 59,[16, 282, 19, 0, 302, 4, 44],⟨areaIndex (3,7,8),true,(7173/40000)⟩⟩, .regular ⟨.polynomial 90,[15, 273, 11, 7, 285, 12, 39],⟨areaIndex (1,5,7),true,(303953/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[270, 3, 302, 7, 10, 274, 35],⟨areaIndex (0,3,4),true,(141921/1000000)⟩⟩, .regular ⟨.polynomial 92,[21, 33, 16, 29, 305, 1, 26],⟨areaIndex (0,1,8),true,(290479/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[0, 6, 286],⟨areaIndex (0,1,4),true,(506713/1000000)⟩⟩, .regular ⟨.polynomial 65,[307, 24, 4],⟨areaIndex (0,3,7),true,(408947/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[8, 25, 266],⟨areaIndex (0,4,7),true,(44107/125000)⟩⟩, .regular ⟨.polynomial 23,[291, 11, 10],⟨areaIndex (1,3,4),true,(473657/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(473657/1000000)⟩, ⟨areaIndex (0,4,7),true,(44107/125000)⟩, ⟨areaIndex (0,3,7),true,(408947/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(506713/1000000)⟩, ⟨areaIndex (0,1,8),true,(290479/1000000)⟩, ⟨areaIndex (0,3,4),true,(141921/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(303953/1000000)⟩, ⟨areaIndex (3,7,8),true,(7173/40000)⟩, ⟨areaIndex (1,3,4),true,(52187/125000)⟩,
   ⟨areaIndex (0,2,7),true,(286589/1000000)⟩, ⟨areaIndex (0,4,8),true,(61617/500000)⟩, ⟨areaIndex (3,4,7),true,(111089/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 86,[5],⟨areaIndex (0,1,3),false,(858079/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (0,1,4),false,(526343/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[5],⟨areaIndex (1,3,4),false,(493287/1000000)⟩⟩, .support 93 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [6, 38] ⟨areaIndex (0,1,7),true,(19179/62500)⟩,
   .support 94 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [5, 2] ⟨areaIndex (1,4,7),true,(42827/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,1,4, false⟩,[4, 297, 7, 1, 8, 2],⟨areaIndex (1,4,7),false,(149813/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(149813/1000000)⟩, ⟨areaIndex (1,4,7),true,(42827/250000)⟩, ⟨areaIndex (0,1,7),true,(19179/62500)⟩,
   ⟨areaIndex (1,3,4),false,(493287/1000000)⟩, ⟨areaIndex (0,1,4),false,(526343/1000000)⟩, ⟨areaIndex (0,1,3),false,(858079/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
  have hb0 := seeds_hold S hbox hs
  have hb1 := replayFast_sound hs hx hr hb0 steps0_checked
  have hb2 := replayFast_sound hs hx hr hb1 steps1_checked
  have hb3 := replayFast_sound hs hx hr hb2 steps2_checked
  have hb4 := replayFast_sound hs hx hr hb3 steps3_checked
  have hb5 := replayFast_sound hs hx hr hb4 steps4_checked
  have hb6 := replayFast_sound hs hx hr hb5 steps5_checked
  have hb7 := replayFast_sound hs hx hr hb6 steps6_checked
  have hb8 := replayFast_sound hs hx hr hb7 steps7_checked
  have hb9 := replayFast_sound hs hx hr hb8 steps8_checked
  have hb10 := replayFast_sound hs hx hr hb9 steps9_checked
  have hb11 := replayFast_sound hs hx hr hb10 steps10_checked
  have hb12 := replayFast_sound hs hx hr hb11 steps11_checked
  have hb13 := replayFast_sound hs hx hr hb12 steps12_checked
  have hb14 := replayFast_sound hs hx hr hb13 steps13_checked
  have hb15 := replayFast_sound hs hx hr hb14 steps14_checked
  have hb16 := replayFast_sound hs hx hr hb15 steps15_checked
  have hb17 := replayFast_sound hs hx hr hb16 steps16_checked
  have hb18 := replayFast_sound hs hx hr hb17 steps17_checked
  have hb19 := replayFast_sound hs hx hr hb18 steps18_checked
  have hb20 := replayFast_sound hs hx hr hb19 steps19_checked
  have hb21 := replayFast_sound hs hx hr hb20 steps20_checked
  have hb22 := replayFast_sound hs hx hr hb21 steps21_checked
  exact false_of_endpoints (l := 1) (u := 0)
    (index := areaIndex (1,4,7)) (low := (42827/250000))
    (high := (149813/1000000)) hb22
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmpppmStage0
