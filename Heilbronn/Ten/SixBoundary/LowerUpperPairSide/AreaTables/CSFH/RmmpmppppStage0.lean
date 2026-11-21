module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmpmpppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmppppStage0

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
   Bracket.fact (1,4,8) true, Bracket.fact (5,8,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,4,7) false, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(210647887/250000000)⟩, ⟨areaIndex (2,4,9),false,(159951787503/250000000000)⟩, ⟨areaIndex (2,3,9),false,(121350167/250000000)⟩,
   ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(161641119/250000000)⟩, ⟨areaIndex (1,5,9),false,(23031971209/25000000000)⟩,
   ⟨areaIndex (1,3,5),false,(24567457/25000000)⟩, ⟨areaIndex (1,3,4),false,(18279894897/25000000000)⟩, ⟨areaIndex (0,5,9),false,(49989/100000)⟩,
   ⟨areaIndex (0,3,9),false,(772931/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,3),false,(179843888507/200000000000)⟩,
   ⟨areaIndex (0,1,4),false,(37574380457/50000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(37186900503/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(87883/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,9),true,(347/500)⟩, ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(2948965003/10000000000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(21422743647/200000000000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(17737954361/50000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (210647887/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (159951787503/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (121350167/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (23031971209/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (49989/100000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (37186900503/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (87883/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2948965003/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,3) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,3,5) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 3 1 2 5 7

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 0 3 1 5 7 8

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 1 3 0 2 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 3 2 4 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 2 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 4 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 4 0 3 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 5 2 4 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 7 2 3 5 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 0 1 3 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 4 1 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 2 5 1 3 7 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 7 0 1 3 8

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 5 9 1 2 3 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 1 2 4 7

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 5 9 1 2 4 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 5 9 2 3 4 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 1 2 5 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 2 3 4 5

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,1,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (1,3,4,7)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (1,3,7,8)

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .affine (1,4,5,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (1,7,8,9)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,4,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,4,7,9)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (3,5,7,8)

def clause38 : Clause := [(relation38.index facts true).getD []]

def terms39 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[(0,3,9),(0,5,9)]), ((1023/1000),[(0,3,9)]), ((1023/1000),[(3,5,9)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms47 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (0,2,4) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,3,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (1,3,4) 7

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (1,4,5) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (1,4,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .fan (2,3,4) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (2,3,8) 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .fan (2,4,5) 8

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .fan (2,4,9) 7

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (3,5,7) 8

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (4,5,7) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 0 3 1 2 4 8

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 0 3 2 5 7 8

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 8 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 1 4 0 3 5 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 2 4 3 5 7 8

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 4 5 7 8 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 4 7 1 2 5 9

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .six 5 7 0 2 3 8

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 0 2 3 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,3,7,8)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,4,7,8)

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (1,4,7,9)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .affine (2,3,7,8)

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .affine (2,4,5,8)

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .affine (5,7,8,9)

def clause80 : Clause := [(relation80.index facts false).getD []]

def terms81 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms82 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation83 : Relation := .fan (5,7,9) 8

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,5,7,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms86 : SignedPoly := [((1),[(5,7,9),(4,5,7)]), ((-1023/1000),[(5,7,9)]), ((1023/1000),[(4,7,9)])]

def clause86 : Clause := [(terms86.index facts).getD []]

theorem clause86_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause86).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms86 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 7) (b := 9) (c := 3) (d := 4) (e := 5) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms86,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation87 : Relation := .fan (0,3,7) 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,0,1,2,3⟩

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .six 2 4 0 5 7 8

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .six 5 8 2 3 4 7

def clause93 : Clause := [(relation93.index facts true).getD []]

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
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   clause39_holds S hbox hs,
   clause40_holds S hbox hs,
   clause41_holds S hbox hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   clause81_holds S hbox hs,
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hs,
   clause86_holds S hs,
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),
   clause94_holds S hs,List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 63, 41],⟨areaIndex (0,3,7),false,(694479/1000000)⟩⟩, .regular ⟨.polynomial 1,[4, 34, 30],⟨areaIndex (3,5,7),false,(194851/250000)⟩⟩,
   .regular ⟨.polynomial 2,[67, 57, 66, 61, 14],⟨areaIndex (0,3,5),true,(99141/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 35, 65, 47, 13],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 32, 64, 48, 14],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[36, 31, 35, 33, 6],⟨areaIndex (2,5,7),true,(75987/500000)⟩⟩,
   .regular ⟨.polynomial 6,[71, 38, 62, 2, 17],⟨areaIndex (1,3,9),true,(104497/1000000)⟩⟩, .regular ⟨.polynomial 7,[4, 47, 64, 49, 20],⟨areaIndex (3,5,8),true,(52359/500000)⟩⟩,
   .regular ⟨.polynomial 8,[72, 36, 58, 3, 13],⟨areaIndex (0,2,5),true,(20399/200000)⟩⟩, .regular ⟨.polynomial 9,[41, 28, 37, 33, 10],⟨areaIndex (3,5,9),true,(61249/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 68, 4, 75, 56, 7, 21],⟨areaIndex (1,5,7),true,(32053/200000)⟩⟩, .regular ⟨.polynomial 11,[0, 68, 28, 76, 46, 8, 10],⟨areaIndex (1,5,8),true,(127673/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(127673/1000000)⟩, ⟨areaIndex (1,5,7),true,(32053/200000)⟩, ⟨areaIndex (3,5,9),true,(61249/500000)⟩,
   ⟨areaIndex (0,2,5),true,(20399/200000)⟩, ⟨areaIndex (3,5,8),true,(52359/500000)⟩, ⟨areaIndex (1,3,9),true,(104497/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(75987/500000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,3,5),true,(99141/1000000)⟩, ⟨areaIndex (3,5,7),false,(194851/250000)⟩, ⟨areaIndex (0,3,7),false,(694479/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[73, 53, 42, 77, 66, 8, 19],⟨areaIndex (0,2,7),true,(173631/1000000)⟩⟩, .regular ⟨.polynomial 13,[44, 54, 34, 9, 43, 55, 20],⟨areaIndex (2,5,7),true,(8661/50000)⟩⟩,
   .regular ⟨.polynomial 14,[0, 7, 30, 10, 42, 55, 20],⟨areaIndex (2,7,9),true,(114039/1000000)⟩⟩, .regular ⟨.polynomial 15,[36, 8, 31, 58, 34, 56, 21],⟨areaIndex (4,7,9),true,(30739/250000)⟩⟩,
   .regular ⟨.polynomial 16,[73, 53, 64, 59, 72, 54, 28],⟨areaIndex (3,8,9),true,(51791/500000)⟩⟩, .regular ⟨.polynomial 17,[47, 53, 1, 12, 2, 56, 18],⟨areaIndex (1,5,7),true,(86853/500000)⟩⟩,
   .regular ⟨.polynomial 18,[8, 64, 46, 59, 50, 0, 21],⟨areaIndex (1,7,9),true,(95389/1000000)⟩⟩, .regular ⟨.polynomial 19,[84, 49, 60, 80, 77, 66, 23],⟨areaIndex (0,1,7),true,(190981/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[36, 67, 1, 51, 56, 50, 21],⟨areaIndex (1,5,7),true,(193841/1000000)⟩⟩, .regular ⟨.polynomial 21,[62, 49, 43, 16, 14, 7, 24],⟨areaIndex (1,7,9),true,(95763/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[87, 39, 62, 74, 79, 1, 20],⟨areaIndex (0,1,8),true,(139229/1000000)⟩⟩, .regular ⟨.polynomial 23,[19, 39, 64, 51, 69, 13, 28],⟨areaIndex (2,3,7),true,(2859/25000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(2859/25000)⟩, ⟨areaIndex (0,1,8),true,(139229/1000000)⟩, ⟨areaIndex (1,7,9),true,(95763/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(193841/1000000)⟩, ⟨areaIndex (0,1,7),true,(190981/1000000)⟩, ⟨areaIndex (1,7,9),true,(95389/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(86853/500000)⟩, ⟨areaIndex (3,8,9),true,(51791/500000)⟩, ⟨areaIndex (4,7,9),true,(30739/250000)⟩,
   ⟨areaIndex (2,7,9),true,(114039/1000000)⟩, ⟨areaIndex (2,5,7),true,(8661/50000)⟩, ⟨areaIndex (0,2,7),true,(173631/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[71, 40, 54, 60, 70, 43, 24],⟨areaIndex (1,4,7),true,(123811/1000000)⟩⟩, .regular ⟨.polynomial 25,[72, 40, 63, 53, 70, 44, 30],⟨areaIndex (2,4,8),true,(4723/50000)⟩⟩,
   .regular ⟨.polynomial 26,[60, 42, 56, 16, 2, 45, 26],⟨areaIndex (3,4,7),true,(31523/250000)⟩⟩, .regular ⟨.polynomial 27,[22, 41, 63, 54, 71, 44, 27],⟨areaIndex (1,7,8),true,(12313/125000)⟩⟩,
   .regular ⟨.polynomial 28,[62, 44, 53, 13, 59, 50, 31],⟨areaIndex (4,7,9),true,(3137/25000)⟩⟩, .regular ⟨.polynomial 29,[42, 9, 70],⟨areaIndex (0,3,7),false,(298249/500000)⟩⟩,
   .regular ⟨.polynomial 30,[7, 83, 68],⟨areaIndex (0,1,4),true,(325229/1000000)⟩⟩, .regular ⟨.polynomial 31,[88, 79, 14],⟨areaIndex (0,3,9),true,(144791/500000)⟩⟩,
   .regular ⟨.polynomial 32,[73, 7, 5],⟨areaIndex (1,3,4),true,(342903/1000000)⟩⟩, .regular ⟨.polynomial 33,[74, 5, 56],⟨areaIndex (1,3,8),true,(35563/125000)⟩⟩,
   .regular ⟨.polynomial 34,[72, 22, 54],⟨areaIndex (1,4,5),true,(313673/1000000)⟩⟩, .regular ⟨.polynomial 35,[7, 13, 49],⟨areaIndex (1,8,9),true,(287267/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(287267/1000000)⟩, ⟨areaIndex (1,4,5),true,(313673/1000000)⟩, ⟨areaIndex (1,3,8),true,(35563/125000)⟩,
   ⟨areaIndex (1,3,4),true,(342903/1000000)⟩, ⟨areaIndex (0,3,9),true,(144791/500000)⟩, ⟨areaIndex (0,1,4),true,(325229/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(298249/500000)⟩, ⟨areaIndex (4,7,9),true,(3137/25000)⟩, ⟨areaIndex (1,7,8),true,(12313/125000)⟩,
   ⟨areaIndex (3,4,7),true,(31523/250000)⟩, ⟨areaIndex (2,4,8),true,(4723/50000)⟩, ⟨areaIndex (1,4,7),true,(123811/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[12, 66, 9],⟨areaIndex (2,3,4),true,(83363/250000)⟩⟩, .regular ⟨.polynomial 37,[67, 22, 8],⟨areaIndex (2,4,9),true,(332519/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[30, 61, 55],⟨areaIndex (3,5,7),true,(145359/500000)⟩⟩, .regular ⟨.polynomial 39,[104],⟨areaIndex (0,3,4),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 40,[7],⟨areaIndex (0,1,4),false,(657097/1000000)⟩⟩, .regular ⟨.polynomial 40,[10],⟨areaIndex (1,3,4),false,(674771/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[70],⟨areaIndex (4,5,9),false,(153/500)⟩⟩, .support 42 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1023/1000)⟩ [11, 51] ⟨areaIndex (3,5,9),true,(148077/1000000)⟩,
   .regular ⟨.polynomial 43,[69],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(166637/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[59, 87, 104, 26, 5, 6],⟨areaIndex (0,4,7),false,(511537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[60, 13, 104, 24, 44, 89],⟨areaIndex (3,5,8),true,(52669/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(52669/500000)⟩, ⟨areaIndex (0,4,7),false,(511537/1000000)⟩, ⟨areaIndex (2,4,5),false,(166637/250000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(148077/1000000)⟩, ⟨areaIndex (4,5,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,4),false,(674771/1000000)⟩, ⟨areaIndex (0,1,4),false,(657097/1000000)⟩, ⟨areaIndex (0,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,5,7),true,(145359/500000)⟩, ⟨areaIndex (2,4,9),true,(332519/1000000)⟩, ⟨areaIndex (2,3,4),true,(83363/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[7, 86, 101, 25, 35, 94, 78],⟨areaIndex (2,7,8),true,(104411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 87, 102, 26, 17, 42, 73],⟨areaIndex (3,8,9),true,(122449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[20, 73, 99, 107, 105, 75, 71],⟨areaIndex (4,5,8),true,(121999/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[60, 1, 99, 108, 61, 53],⟨areaIndex (2,8,9),false,(585399/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,9, true⟩,[5, 70, 101, 105, 20, 76, 74],⟨areaIndex (3,8,9),true,(128739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,1,2, false⟩,[61, 68, 101, 104, 119, 48, 97],⟨areaIndex (1,2,8),true,(47659/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[60, 15, 33, 95, 98, 86, 82],⟨areaIndex (2,7,9),true,(149877/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[60, 71, 33, 34, 22, 80, 79],⟨areaIndex (3,4,7),true,(4217/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[60, 0, 86, 32, 122, 121, 25],⟨areaIndex (0,1,7),true,(220521/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[61, 1, 87, 33, 12, 82],⟨areaIndex (3,5,7),false,(599667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[59, 29, 3, 88, 53, 23, 94],⟨areaIndex (1,5,7),true,(239783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[60, 30, 4, 89, 5, 97, 23],⟨areaIndex (1,7,8),true,(30423/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(30423/250000)⟩, ⟨areaIndex (1,5,7),true,(239783/1000000)⟩, ⟨areaIndex (3,5,7),false,(599667/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(220521/1000000)⟩, ⟨areaIndex (3,4,7),true,(4217/25000)⟩, ⟨areaIndex (2,7,9),true,(149877/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(47659/500000)⟩, ⟨areaIndex (3,8,9),true,(128739/1000000)⟩, ⟨areaIndex (2,8,9),false,(585399/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(121999/1000000)⟩, ⟨areaIndex (3,8,9),true,(122449/1000000)⟩, ⟨areaIndex (2,7,8),true,(104411/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[61, 31, 5, 90, 91, 88],⟨areaIndex (2,5,7),true,(22903/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[62, 32, 6, 91, 15, 18],⟨areaIndex (4,5,7),false,(457999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[63, 33, 7, 92, 62, 81],⟨areaIndex (5,7,9),false,(487891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[63, 79, 8, 2, 63],⟨areaIndex (2,5,7),false,(82743/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[64, 80, 9, 3, 27, 89, 88],⟨areaIndex (3,4,7),true,(86309/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,9, true⟩,[65, 81, 10, 4, 27, 84],⟨areaIndex (4,7,9),true,(68281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 80, 11, 17, 57, 117, 116],⟨areaIndex (0,5,7),true,(127603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[9, 84, 90, 19, 129, 58, 54],⟨areaIndex (0,2,8),true,(20639/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[10, 85, 91, 20, 64, 63, 114],⟨areaIndex (1,2,8),true,(19373/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[7, 86, 87, 18, 4, 30],⟨areaIndex (3,7,8),true,(94083/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[7, 84, 85, 87, 11, 106],⟨areaIndex (1,5,8),true,(88997/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 85, 86, 88, 10, 99],⟨areaIndex (2,5,8),true,(167213/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(167213/1000000)⟩, ⟨areaIndex (1,5,8),true,(88997/500000)⟩, ⟨areaIndex (3,7,8),true,(94083/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(19373/200000)⟩, ⟨areaIndex (0,2,8),true,(20639/100000)⟩, ⟨areaIndex (0,5,7),true,(127603/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(68281/500000)⟩, ⟨areaIndex (3,4,7),true,(86309/500000)⟩, ⟨areaIndex (2,5,7),false,(82743/200000)⟩,
   ⟨areaIndex (5,7,9),false,(487891/1000000)⟩, ⟨areaIndex (4,5,7),false,(457999/1000000)⟩, ⟨areaIndex (2,5,7),true,(22903/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[121, 12],⟨areaIndex (0,1,3),true,(360771/500000)⟩⟩, .regular ⟨.polynomial 46,[122, 24],⟨areaIndex (0,2,3),true,(704261/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 91],⟨areaIndex (1,3,5),true,(360771/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 92],⟨areaIndex (1,5,9),true,(360771/500000)⟩⟩,
   .regular ⟨.polynomial 49,[27, 93],⟨areaIndex (2,5,9),true,(704261/1000000)⟩⟩, .regular ⟨.polynomial 0,[90, 20, 118],⟨areaIndex (0,3,7),false,(283479/500000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 131, 52],⟨areaIndex (0,2,4),true,(7877/20000)⟩⟩, .regular ⟨.polynomial 51,[136, 127, 26],⟨areaIndex (0,3,9),true,(314739/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[121, 55, 15],⟨areaIndex (1,3,4),true,(389429/1000000)⟩⟩, .regular ⟨.polynomial 53,[122, 21, 11],⟨areaIndex (1,3,8),true,(12351/40000)⟩⟩,
   .regular ⟨.polynomial 54,[120, 11, 31],⟨areaIndex (1,4,5),true,(392993/1000000)⟩⟩, .regular ⟨.polynomial 55,[58, 61, 17],⟨areaIndex (1,4,9),true,(44517/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(44517/125000)⟩, ⟨areaIndex (1,4,5),true,(392993/1000000)⟩, ⟨areaIndex (1,3,8),true,(12351/40000)⟩,
   ⟨areaIndex (1,3,4),true,(389429/1000000)⟩, ⟨areaIndex (0,3,9),true,(314739/1000000)⟩, ⟨areaIndex (0,2,4),true,(7877/20000)⟩,
   ⟨areaIndex (0,3,7),false,(283479/500000)⟩, ⟨areaIndex (2,5,9),true,(704261/1000000)⟩, ⟨areaIndex (1,5,9),true,(360771/500000)⟩,
   ⟨areaIndex (1,3,5),true,(360771/500000)⟩, ⟨areaIndex (0,2,3),true,(704261/1000000)⟩, ⟨areaIndex (0,1,3),true,(360771/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[60, 114, 19],⟨areaIndex (2,3,4),true,(189989/500000)⟩⟩, .regular ⟨.polynomial 57,[61, 36, 15],⟨areaIndex (2,3,8),true,(156427/500000)⟩⟩,
   .regular ⟨.polynomial 58,[60, 14, 35],⟨areaIndex (2,4,5),true,(47959/125000)⟩⟩, .regular ⟨.polynomial 59,[117, 32, 21],⟨areaIndex (2,4,9),true,(379439/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[40, 18, 105],⟨areaIndex (3,5,7),true,(292421/1000000)⟩⟩, .regular ⟨.polynomial 61,[38, 107, 106],⟨areaIndex (4,5,7),true,(307999/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[17, 145, 154, 149, 49],⟨areaIndex (0,3,5),true,(733/6250)⟩⟩, .regular ⟨.polynomial 3,[157, 123, 17, 135, 101],⟨areaIndex (1,2,3),true,(106837/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[158, 15, 83, 136, 102],⟨areaIndex (1,2,5),true,(54021/500000)⟩⟩, .regular ⟨.polynomial 62,[0, 123, 139, 6, 29],⟨areaIndex (1,2,4),true,(110533/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[7, 39, 124, 17, 95],⟨areaIndex (2,5,7),true,(38449/200000)⟩⟩, .regular ⟨.polynomial 63,[21, 120, 4, 10, 50],⟨areaIndex (0,3,4),true,(24269/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(24269/200000)⟩, ⟨areaIndex (2,5,7),true,(38449/200000)⟩, ⟨areaIndex (1,2,4),true,(110533/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(54021/500000)⟩, ⟨areaIndex (1,2,3),true,(106837/1000000)⟩, ⟨areaIndex (0,3,5),true,(733/6250)⟩,
   ⟨areaIndex (4,5,7),true,(307999/1000000)⟩, ⟨areaIndex (3,5,7),true,(292421/1000000)⟩, ⟨areaIndex (2,4,9),true,(379439/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(47959/125000)⟩, ⟨areaIndex (2,3,8),true,(156427/500000)⟩, ⟨areaIndex (2,3,4),true,(189989/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 8,[160, 19, 146, 3, 101],⟨areaIndex (0,2,5),true,(25953/250000)⟩⟩, .regular ⟨.polynomial 64,[152, 53, 147, 122, 54],⟨areaIndex (0,3,5),true,(129797/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[128, 114, 43, 8, 34],⟨areaIndex (4,7,9),true,(21787/125000)⟩⟩, .regular ⟨.polynomial 66,[5, 156, 137, 25, 30, 3, 112],⟨areaIndex (2,4,8),true,(99411/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[41, 157, 117, 27, 40, 2, 22],⟨areaIndex (1,5,8),true,(46387/250000)⟩⟩, .regular ⟨.polynomial 67,[6, 158, 118, 27, 52, 3, 23],⟨areaIndex (2,5,8),true,(2137/12500)⟩⟩,
   .regular ⟨.polynomial 68,[17, 153, 127, 34, 15, 159, 57],⟨areaIndex (0,4,8),true,(99463/1000000)⟩⟩, .regular ⟨.polynomial 12,[24, 144, 133, 30, 157, 11, 61],⟨areaIndex (0,2,7),true,(98951/500000)⟩⟩,
   .regular ⟨.polynomial 13,[17, 145, 14, 12, 134, 29, 62],⟨areaIndex (2,5,7),true,(201091/1000000)⟩⟩, .regular ⟨.polynomial 69,[7, 143, 156, 24, 162, 22, 64],⟨areaIndex (3,5,8),true,(129107/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[163, 22, 154, 25, 26, 144, 65],⟨areaIndex (3,8,9),true,(75033/500000)⟩⟩, .regular ⟨.polynomial 18,[63, 153, 30, 148, 139, 48, 62],⟨areaIndex (1,7,9),true,(111981/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(111981/1000000)⟩, ⟨areaIndex (3,8,9),true,(75033/500000)⟩, ⟨areaIndex (3,5,8),true,(129107/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(201091/1000000)⟩, ⟨areaIndex (0,2,7),true,(98951/500000)⟩, ⟨areaIndex (0,4,8),true,(99463/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(2137/12500)⟩, ⟨areaIndex (1,5,8),true,(46387/250000)⟩, ⟨areaIndex (2,4,8),true,(99411/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(21787/125000)⟩, ⟨areaIndex (0,3,5),true,(129797/1000000)⟩, ⟨areaIndex (0,2,5),true,(25953/250000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 70,[19, 8, 125, 23, 2, 138, 62],⟨areaIndex (3,7,8),true,(57321/500000)⟩⟩, .regular ⟨.polynomial 71,[126, 21, 124, 139, 125, 9, 63],⟨areaIndex (7,8,9),true,(107527/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[17, 11, 34, 140, 154, 20, 110],⟨areaIndex (1,4,7),true,(135983/1000000)⟩⟩, .regular ⟨.polynomial 22,[38, 128, 29, 44, 168, 52, 53],⟨areaIndex (0,1,8),true,(26849/125000)⟩⟩,
   .regular ⟨.polynomial 73,[38, 129, 26, 45, 169, 7, 54],⟨areaIndex (0,2,8),true,(206979/1000000)⟩⟩, .regular ⟨.polynomial 23,[21, 129, 154, 36, 159, 69, 118],⟨areaIndex (2,3,7),true,(23679/200000)⟩⟩,
   .regular ⟨.polynomial 74,[40, 131, 16, 65, 17, 5, 69],⟨areaIndex (0,7,8),true,(4011/40000)⟩⟩, .regular ⟨.polynomial 30,[3, 12, 153],⟨areaIndex (0,1,4),true,(81451/200000)⟩⟩,
   .regular ⟨.polynomial 75,[173, 1, 7],⟨areaIndex (0,3,7),true,(307917/1000000)⟩⟩, .regular ⟨.polynomial 31,[174, 165, 10],⟨areaIndex (0,3,9),true,(168033/500000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 3, 136],⟨areaIndex (0,4,7),true,(146369/500000)⟩⟩, .regular ⟨.polynomial 32,[160, 8, 54],⟨areaIndex (1,3,4),true,(401601/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(401601/1000000)⟩, ⟨areaIndex (0,4,7),true,(146369/500000)⟩, ⟨areaIndex (0,3,9),true,(168033/500000)⟩,
   ⟨areaIndex (0,3,7),true,(307917/1000000)⟩, ⟨areaIndex (0,1,4),true,(81451/200000)⟩, ⟨areaIndex (0,7,8),true,(4011/40000)⟩,
   ⟨areaIndex (2,3,7),true,(23679/200000)⟩, ⟨areaIndex (0,2,8),true,(206979/1000000)⟩, ⟨areaIndex (0,1,8),true,(26849/125000)⟩,
   ⟨areaIndex (1,4,7),true,(135983/1000000)⟩, ⟨areaIndex (7,8,9),true,(107527/1000000)⟩, ⟨areaIndex (3,7,8),true,(57321/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 34,[158, 19, 69],⟨areaIndex (1,4,5),true,(400547/1000000)⟩⟩, .regular ⟨.polynomial 77,[10, 13, 22],⟨areaIndex (1,4,9),true,(21113/50000)⟩⟩,
   .regular ⟨.polynomial 35,[62, 14, 12],⟨areaIndex (1,8,9),true,(853/2500)⟩⟩, .regular ⟨.polynomial 36,[9, 153, 58],⟨areaIndex (2,3,4),true,(384013/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 75, 15],⟨areaIndex (2,3,8),true,(42181/125000)⟩⟩, .regular ⟨.polynomial 79,[25, 23, 74],⟨areaIndex (2,4,5),true,(39237/100000)⟩⟩,
   .regular ⟨.polynomial 37,[156, 71, 27],⟨areaIndex (2,4,9),true,(417173/1000000)⟩⟩, .regular ⟨.polynomial 38,[21, 18, 144],⟨areaIndex (3,5,7),true,(336749/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[145, 143, 18],⟨areaIndex (5,7,9),true,(293527/1000000)⟩⟩, .regular ⟨.polynomial 39,[33],⟨areaIndex (0,1,3),false,(175731/200000)⟩⟩,
   .regular ⟨.polynomial 39,[57],⟨areaIndex (0,3,4),false,(139229/500000)⟩⟩, .regular ⟨.polynomial 40,[11],⟨areaIndex (0,1,4),false,(598399/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(598399/1000000)⟩, ⟨areaIndex (0,3,4),false,(139229/500000)⟩, ⟨areaIndex (0,1,3),false,(175731/200000)⟩,
   ⟨areaIndex (5,7,9),true,(293527/1000000)⟩, ⟨areaIndex (3,5,7),true,(336749/1000000)⟩, ⟨areaIndex (2,4,9),true,(417173/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(39237/100000)⟩, ⟨areaIndex (2,3,8),true,(42181/125000)⟩, ⟨areaIndex (2,3,4),true,(384013/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(853/2500)⟩, ⟨areaIndex (1,4,9),true,(21113/50000)⟩, ⟨areaIndex (1,4,5),true,(400547/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[16],⟨areaIndex (1,3,4),false,(118549/200000)⟩⟩, .regular ⟨.polynomial 81,[7],⟨areaIndex (2,4,9),false,(60763/100000)⟩⟩,
   .regular ⟨.polynomial 81,[7],⟨areaIndex (2,4,5),false,(582827/1000000)⟩⟩, .regular ⟨.polynomial 41,[58],⟨areaIndex (4,5,9),false,(295739/1000000)⟩⟩,
   .support 42 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1023/1000)⟩ [18, 144] ⟨areaIndex (3,5,9),true,(171847/1000000)⟩, .support 82 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [47, 74] ⟨areaIndex (4,5,9),true,(161107/1000000)⟩,
   .regular ⟨.polynomial 44,[12],⟨areaIndex (2,3,4),false,(60763/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,3, false⟩,[9, 180, 22, 82, 9],⟨areaIndex (0,3,7),false,(282567/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[10, 181, 23, 83, 8, 9],⟨areaIndex (0,4,7),false,(90953/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 179, 38, 29, 37, 187, 171],⟨areaIndex (2,7,8),true,(109303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,2,9, true⟩,[153, 17, 199, 29, 152, 144],⟨areaIndex (2,8,9),false,(57421/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[3, 34, 28, 200, 198, 168, 53],⟨areaIndex (4,5,8),true,(6419/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(6419/50000)⟩, ⟨areaIndex (2,8,9),false,(57421/100000)⟩, ⟨areaIndex (2,7,8),true,(109303/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(90953/200000)⟩, ⟨areaIndex (0,3,7),false,(282567/500000)⟩, ⟨areaIndex (2,3,4),false,(60763/100000)⟩,
   ⟨areaIndex (4,5,9),true,(161107/1000000)⟩, ⟨areaIndex (3,5,9),true,(171847/1000000)⟩, ⟨areaIndex (4,5,9),false,(295739/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(582827/1000000)⟩, ⟨areaIndex (2,4,9),false,(60763/100000)⟩, ⟨areaIndex (1,3,4),false,(118549/200000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[3, 162, 29, 41, 210, 50, 190],⟨areaIndex (1,2,8),true,(48433/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,3, false⟩,[12, 80, 34, 186, 15, 49],⟨areaIndex (0,3,7),false,(65023/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 81, 35, 187, 14, 15],⟨areaIndex (0,4,7),false,(215557/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[153, 19, 88, 188, 191, 179, 70],⟨areaIndex (2,7,9),true,(2357/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[153, 19, 40, 89, 28, 173, 172],⟨areaIndex (3,4,7),true,(95661/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[10, 0, 179, 35, 104, 174],⟨areaIndex (3,5,7),false,(286667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[16, 51, 2, 180, 57, 29, 74],⟨areaIndex (1,5,7),true,(68639/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[17, 52, 3, 181, 6, 189, 28],⟨areaIndex (1,7,8),true,(2064/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[18, 53, 4, 182, 26, 75],⟨areaIndex (2,5,7),true,(102599/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[19, 54, 5, 183, 18, 17],⟨areaIndex (4,5,7),false,(394197/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[20, 55, 6, 184, 154, 16],⟨areaIndex (5,7,9),false,(58057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[155, 26, 7, 2, 155],⟨areaIndex (2,5,7),false,(398217/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(398217/1000000)⟩, ⟨areaIndex (5,7,9),false,(58057/125000)⟩, ⟨areaIndex (4,5,7),false,(394197/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(102599/500000)⟩, ⟨areaIndex (1,7,8),true,(2064/15625)⟩, ⟨areaIndex (1,5,7),true,(68639/250000)⟩,
   ⟨areaIndex (3,5,7),false,(286667/500000)⟩, ⟨areaIndex (3,4,7),true,(95661/500000)⟩, ⟨areaIndex (2,7,9),true,(2357/15625)⟩,
   ⟨areaIndex (0,4,7),false,(215557/500000)⟩, ⟨areaIndex (0,3,7),false,(65023/125000)⟩, ⟨areaIndex (1,2,8),true,(48433/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[156, 27, 8, 3, 32, 181, 180],⟨areaIndex (3,4,7),true,(194377/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[14, 47, 9, 15, 60, 208, 207],⟨areaIndex (0,5,7),true,(13043/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 175, 49, 52, 84, 61, 54],⟨areaIndex (0,2,8),true,(111199/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[5, 176, 177, 15, 65, 66, 205],⟨areaIndex (1,2,8),true,(20137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[6, 177, 178, 16, 3, 32],⟨areaIndex (3,7,8),true,(15663/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[7, 178, 179, 17, 62, 32],⟨areaIndex (7,8,9),true,(11037/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[7, 0, 177, 179, 11, 86],⟨areaIndex (1,5,8),true,(49863/250000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[8, 1, 178, 180, 10, 86],⟨areaIndex (2,5,8),true,(22763/125000)⟩⟩,
   .regular ⟨.polynomial 45,[49, 12],⟨areaIndex (0,1,3),true,(739221/1000000)⟩⟩, .regular ⟨.polynomial 46,[50, 23],⟨areaIndex (0,2,3),true,(179107/250000)⟩⟩,
   .regular ⟨.polynomial 47,[14, 183],⟨areaIndex (1,3,5),true,(365973/500000)⟩⟩, .regular ⟨.polynomial 48,[15, 184],⟨areaIndex (1,5,9),true,(365973/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(365973/500000)⟩, ⟨areaIndex (1,3,5),true,(365973/500000)⟩, ⟨areaIndex (0,2,3),true,(179107/250000)⟩,
   ⟨areaIndex (0,1,3),true,(739221/1000000)⟩, ⟨areaIndex (2,5,8),true,(22763/125000)⟩, ⟨areaIndex (1,5,8),true,(49863/250000)⟩,
   ⟨areaIndex (7,8,9),true,(11037/100000)⟩, ⟨areaIndex (3,7,8),true,(15663/125000)⟩, ⟨areaIndex (1,2,8),true,(20137/200000)⟩,
   ⟨areaIndex (0,2,8),true,(111199/500000)⟩, ⟨areaIndex (0,5,7),true,(13043/100000)⟩, ⟨areaIndex (3,4,7),true,(194377/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 49,[26, 185],⟨areaIndex (2,5,9),true,(709153/1000000)⟩⟩, .regular ⟨.polynomial 50,[10, 66, 69],⟨areaIndex (0,2,4),true,(52659/125000)⟩⟩,
   .regular ⟨.polynomial 52,[211, 59, 13],⟨areaIndex (1,3,4),true,(1323/3125)⟩⟩, .regular ⟨.polynomial 53,[212, 19, 10],⟨areaIndex (1,3,8),true,(219/625)⟩⟩,
   .regular ⟨.polynomial 54,[210, 9, 28],⟨areaIndex (1,4,5),true,(13151/31250)⟩⟩, .regular ⟨.polynomial 56,[59, 203, 16],⟨areaIndex (2,3,4),true,(101443/250000)⟩⟩,
   .regular ⟨.polynomial 58,[74, 10, 30],⟨areaIndex (2,4,5),true,(81979/200000)⟩⟩, .regular ⟨.polynomial 59,[205, 27, 76],⟨areaIndex (2,4,9),true,(13067/31250)⟩⟩,
   .regular ⟨.polynomial 60,[70, 15, 193],⟨areaIndex (3,5,7),true,(347411/1000000)⟩⟩, .regular ⟨.polynomial 61,[33, 195, 194],⟨areaIndex (4,5,7),true,(15719/50000)⟩⟩,
   .regular ⟨.polynomial 83,[195, 193, 16],⟨areaIndex (5,7,9),true,(29637/100000)⟩⟩, .regular ⟨.polynomial 2,[14, 234, 243, 83, 47],⟨areaIndex (0,3,5),true,(8359/62500)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(8359/62500)⟩, ⟨areaIndex (5,7,9),true,(29637/100000)⟩, ⟨areaIndex (4,5,7),true,(15719/50000)⟩,
   ⟨areaIndex (3,5,7),true,(347411/1000000)⟩, ⟨areaIndex (2,4,9),true,(13067/31250)⟩, ⟨areaIndex (2,4,5),true,(81979/200000)⟩,
   ⟨areaIndex (2,3,4),true,(101443/250000)⟩, ⟨areaIndex (1,4,5),true,(13151/31250)⟩, ⟨areaIndex (1,3,8),true,(219/625)⟩,
   ⟨areaIndex (1,3,4),true,(1323/3125)⟩, ⟨areaIndex (0,2,4),true,(52659/125000)⟩, ⟨areaIndex (2,5,9),true,(709153/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 3,[246, 212, 14, 224, 190],⟨areaIndex (1,2,3),true,(27117/250000)⟩⟩, .regular ⟨.polynomial 4,[247, 12, 84, 225, 191],⟨areaIndex (1,2,5),true,(108941/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[0, 212, 228, 7, 26],⟨areaIndex (1,2,4),true,(121169/1000000)⟩⟩, .regular ⟨.polynomial 5,[8, 35, 213, 14, 49],⟨areaIndex (2,5,7),true,(210297/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[18, 209, 4, 10, 139],⟨areaIndex (0,3,4),true,(133293/1000000)⟩⟩, .regular ⟨.polynomial 8,[249, 16, 235, 3, 190],⟨areaIndex (0,2,5),true,(52289/500000)⟩⟩,
   .regular ⟨.polynomial 64,[241, 49, 236, 211, 50],⟨areaIndex (0,3,5),true,(8861/62500)⟩⟩, .regular ⟨.polynomial 66,[4, 244, 225, 21, 27, 2, 57],⟨areaIndex (2,4,8),true,(12991/125000)⟩⟩,
   .regular ⟨.polynomial 11,[37, 245, 205, 23, 36, 1, 42],⟨areaIndex (1,5,8),true,(6789/31250)⟩⟩, .regular ⟨.polynomial 67,[5, 246, 206, 23, 47, 2, 43],⟨areaIndex (2,5,8),true,(195473/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[16, 241, 215, 31, 15, 247, 145],⟨areaIndex (0,4,8),true,(53219/500000)⟩⟩, .regular ⟨.polynomial 12,[21, 232, 221, 26, 72, 10, 58],⟨areaIndex (0,2,7),true,(117823/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(117823/500000)⟩, ⟨areaIndex (0,4,8),true,(53219/500000)⟩, ⟨areaIndex (2,5,8),true,(195473/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(6789/31250)⟩, ⟨areaIndex (2,4,8),true,(12991/125000)⟩, ⟨areaIndex (0,3,5),true,(8861/62500)⟩,
   ⟨areaIndex (0,2,5),true,(52289/500000)⟩, ⟨areaIndex (0,3,4),true,(133293/1000000)⟩, ⟨areaIndex (2,5,7),true,(210297/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(121169/1000000)⟩, ⟨areaIndex (1,2,5),true,(108941/1000000)⟩, ⟨areaIndex (1,2,3),true,(27117/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 13,[17, 233, 14, 11, 222, 25, 59],⟨areaIndex (2,5,7),true,(5917/25000)⟩⟩, .regular ⟨.polynomial 69,[6, 231, 244, 22, 250, 20, 61],⟨areaIndex (3,5,8),true,(153233/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[251, 72, 242, 23, 76, 232, 62],⟨areaIndex (3,8,9),true,(183651/1000000)⟩⟩, .regular ⟨.polynomial 18,[58, 241, 26, 236, 227, 44, 150],⟨areaIndex (1,7,9),true,(23697/200000)⟩⟩,
   .regular ⟨.polynomial 70,[19, 8, 213, 22, 2, 226, 61],⟨areaIndex (3,7,8),true,(37787/250000)⟩⟩, .regular ⟨.polynomial 71,[214, 21, 212, 227, 18, 9, 62],⟨areaIndex (7,8,9),true,(134409/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[33, 215, 26, 40, 255, 47, 48],⟨areaIndex (0,1,8),true,(244157/1000000)⟩⟩, .regular ⟨.polynomial 23,[18, 20, 240, 30, 245, 62, 204],⟨areaIndex (2,3,7),true,(123827/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[17, 21, 230, 32, 246, 62, 200],⟨areaIndex (1,4,7),true,(141189/1000000)⟩⟩, .regular ⟨.polynomial 74,[35, 218, 14, 59, 15, 4, 156],⟨areaIndex (0,7,8),true,(26993/250000)⟩⟩,
   .regular ⟨.polynomial 28,[28, 23, 227, 54, 27, 224, 157],⟨areaIndex (4,7,9),true,(38017/200000)⟩⟩, .regular ⟨.polynomial 30,[4, 12, 241],⟨areaIndex (0,1,4),true,(88719/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(88719/200000)⟩, ⟨areaIndex (4,7,9),true,(38017/200000)⟩, ⟨areaIndex (0,7,8),true,(26993/250000)⟩,
   ⟨areaIndex (1,4,7),true,(141189/1000000)⟩, ⟨areaIndex (2,3,7),true,(123827/1000000)⟩, ⟨areaIndex (0,1,8),true,(244157/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(134409/1000000)⟩, ⟨areaIndex (3,7,8),true,(37787/250000)⟩, ⟨areaIndex (1,7,9),true,(23697/200000)⟩,
   ⟨areaIndex (3,8,9),true,(183651/1000000)⟩, ⟨areaIndex (3,5,8),true,(153233/1000000)⟩, ⟨areaIndex (2,5,7),true,(5917/25000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 75,[261, 2, 7],⟨areaIndex (0,3,7),true,(8803/25000)⟩⟩, .regular ⟨.polynomial 31,[262, 253, 10],⟨areaIndex (0,3,9),true,(369651/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[15, 4, 224],⟨areaIndex (0,4,7),true,(30741/100000)⟩⟩, .regular ⟨.polynomial 32,[248, 6, 50],⟨areaIndex (1,3,4),true,(214283/500000)⟩⟩,
   .regular ⟨.polynomial 34,[246, 19, 64],⟨areaIndex (1,4,5),true,(109657/250000)⟩⟩, .regular ⟨.polynomial 35,[57, 13, 11],⟨areaIndex (1,8,9),true,(38499/100000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 240, 53],⟨areaIndex (2,3,4),true,(102801/250000)⟩⟩, .regular ⟨.polynomial 79,[23, 21, 67],⟨areaIndex (2,4,5),true,(427781/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[242, 64, 9],⟨areaIndex (2,4,9),true,(433933/1000000)⟩⟩, .regular ⟨.polynomial 84,[20, 213, 65],⟨areaIndex (5,7,9),false,(56883/125000)⟩⟩,
   .regular ⟨.polynomial 38,[20, 17, 231],⟨areaIndex (3,5,7),true,(397381/1000000)⟩⟩, .regular ⟨.polynomial 80,[232, 230, 17],⟨areaIndex (5,7,9),true,(320409/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(320409/1000000)⟩, ⟨areaIndex (3,5,7),true,(397381/1000000)⟩, ⟨areaIndex (5,7,9),false,(56883/125000)⟩,
   ⟨areaIndex (2,4,9),true,(433933/1000000)⟩, ⟨areaIndex (2,4,5),true,(427781/1000000)⟩, ⟨areaIndex (2,3,4),true,(102801/250000)⟩,
   ⟨areaIndex (1,8,9),true,(38499/100000)⟩, ⟨areaIndex (1,4,5),true,(109657/250000)⟩, ⟨areaIndex (1,3,4),true,(214283/500000)⟩,
   ⟨areaIndex (0,4,7),true,(30741/100000)⟩, ⟨areaIndex (0,3,9),true,(369651/1000000)⟩, ⟨areaIndex (0,3,7),true,(8803/25000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 39,[31],⟨areaIndex (0,1,3),false,(866707/1000000)⟩⟩, .regular ⟨.polynomial 39,[52],⟨areaIndex (0,3,4),false,(260779/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[10],⟨areaIndex (0,1,4),false,(285717/500000)⟩⟩, .regular ⟨.polynomial 40,[15],⟨areaIndex (1,3,4),false,(111281/200000)⟩⟩,
   .regular ⟨.polynomial 81,[8],⟨areaIndex (2,4,9),false,(572219/1000000)⟩⟩, .regular ⟨.polynomial 81,[8],⟨areaIndex (2,4,5),false,(566067/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[84],⟨areaIndex (2,5,9),false,(838893/1000000)⟩⟩, .regular ⟨.polynomial 41,[54],⟨areaIndex (4,5,9),false,(290847/1000000)⟩⟩,
   .support 85 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [20, 77] ⟨areaIndex (0,1,7),true,(128327/500000)⟩, .support 42 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1023/1000)⟩ [19, 233] ⟨areaIndex (3,5,9),true,(9451/50000)⟩,
   .support 86 ⟨areaIndex (5,7,9), areaIndex (4,5,7), areaIndex (4,7,9), (1023/1000)⟩ [10, 72] ⟨areaIndex (4,7,9),true,(12309/62500)⟩, .support 82 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [49, 13] ⟨areaIndex (4,5,9),true,(174533/1000000)⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(174533/1000000)⟩, ⟨areaIndex (4,7,9),true,(12309/62500)⟩, ⟨areaIndex (3,5,9),true,(9451/50000)⟩,
   ⟨areaIndex (0,1,7),true,(128327/500000)⟩, ⟨areaIndex (4,5,9),false,(290847/1000000)⟩, ⟨areaIndex (2,5,9),false,(838893/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(566067/1000000)⟩, ⟨areaIndex (2,4,9),false,(572219/1000000)⟩, ⟨areaIndex (1,3,4),false,(111281/200000)⟩,
   ⟨areaIndex (0,1,4),false,(285717/500000)⟩, ⟨areaIndex (0,3,4),false,(260779/1000000)⟩, ⟨areaIndex (0,1,3),false,(866707/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 44,[16],⟨areaIndex (2,3,4),false,(572219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[12, 270, 24, 4, 12],⟨areaIndex (0,1,7),false,(421587/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,3, false⟩,[13, 271, 25, 5, 13],⟨areaIndex (0,3,7),false,(517053/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[12, 269, 40, 32, 39, 277, 261],⟨areaIndex (2,7,8),true,(23243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,3), 8,4,5, false⟩,[1, 35, 30, 289, 287, 257, 54],⟨areaIndex (4,5,8),true,(66409/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[13, 76, 32, 274, 14, 15],⟨areaIndex (0,4,7),false,(397093/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[240, 19, 83, 275, 278, 266, 65],⟨areaIndex (2,7,9),true,(151311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[240, 19, 39, 84, 27, 260, 259],⟨areaIndex (3,4,7),true,(41941/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[7, 0, 266, 36, 191, 261],⟨areaIndex (3,5,7),false,(67899/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[15, 4, 47, 49, 15],⟨areaIndex (2,5,8),false,(329321/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,2,9, true⟩,[16, 5, 48, 50, 17, 15],⟨areaIndex (2,8,9),false,(274987/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[18, 12, 4, 269, 57, 30, 71],⟨areaIndex (1,5,7),true,(297373/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(297373/1000000)⟩, ⟨areaIndex (2,8,9),false,(274987/500000)⟩, ⟨areaIndex (2,5,8),false,(329321/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(67899/125000)⟩, ⟨areaIndex (3,4,7),true,(41941/200000)⟩, ⟨areaIndex (2,7,9),true,(151311/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(397093/1000000)⟩, ⟨areaIndex (4,5,8),true,(66409/500000)⟩, ⟨areaIndex (2,7,8),true,(23243/200000)⟩,
   ⟨areaIndex (0,3,7),false,(517053/1000000)⟩, ⟨areaIndex (0,1,7),false,(421587/1000000)⟩, ⟨areaIndex (2,3,4),false,(572219/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 13, 5, 270, 80, 278, 30],⟨areaIndex (1,7,8),true,(1431/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[20, 14, 6, 271, 19, 17],⟨areaIndex (4,5,7),false,(371653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[21, 15, 7, 272, 21],⟨areaIndex (4,7,9),false,(81977/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[22, 16, 8, 273, 20, 15],⟨areaIndex (5,7,9),false,(217287/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[21, 28, 9, 51, 21],⟨areaIndex (2,5,7),false,(367173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[22, 29, 10, 52, 34, 270, 269],⟨areaIndex (3,4,7),true,(42907/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[7, 48, 11, 14, 60, 297, 296],⟨areaIndex (0,5,7),true,(135133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[10, 264, 50, 53, 81, 61, 55],⟨areaIndex (0,2,8),true,(123153/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,7, false⟩,[6, 265, 266, 15, 41, 1],⟨areaIndex (0,7,8),true,(110739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[7, 266, 267, 16, 66, 67, 295],⟨areaIndex (1,2,8),true,(104037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,7, true⟩,[8, 267, 268, 17, 4, 35],⟨areaIndex (3,7,8),true,(153121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[9, 268, 269, 18, 27, 8],⟨areaIndex (4,8,9),false,(236581/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(236581/1000000)⟩, ⟨areaIndex (3,7,8),true,(153121/1000000)⟩, ⟨areaIndex (1,2,8),true,(104037/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(110739/1000000)⟩, ⟨areaIndex (0,2,8),true,(123153/500000)⟩, ⟨areaIndex (0,5,7),true,(135133/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(42907/200000)⟩, ⟨areaIndex (2,5,7),false,(367173/1000000)⟩, ⟨areaIndex (5,7,9),false,(217287/500000)⟩,
   ⟨areaIndex (4,7,9),false,(81977/250000)⟩, ⟨areaIndex (4,5,7),false,(371653/1000000)⟩, ⟨areaIndex (1,7,8),true,(1431/10000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[8, 54, 267, 269, 12, 84],⟨areaIndex (1,5,8),true,(220277/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[9, 55, 268, 270, 60, 84],⟨areaIndex (2,5,8),true,(20241/100000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 13],⟨areaIndex (0,1,3),true,(760689/1000000)⟩⟩, .regular ⟨.polynomial 46,[6, 23],⟨areaIndex (0,2,3),true,(183451/250000)⟩⟩,
   .regular ⟨.polynomial 49,[24, 273],⟨areaIndex (2,5,9),true,(143213/200000)⟩⟩, .regular ⟨.polynomial 50,[9, 66, 69],⟨areaIndex (0,2,4),true,(14271/31250)⟩⟩,
   .regular ⟨.polynomial 87,[315, 9, 7],⟨areaIndex (0,3,7),true,(17843/50000)⟩⟩, .regular ⟨.polynomial 52,[300, 58, 13],⟨areaIndex (1,3,4),true,(112181/250000)⟩⟩,
   .regular ⟨.polynomial 53,[301, 19, 9],⟨areaIndex (1,3,8),true,(389221/1000000)⟩⟩, .regular ⟨.polynomial 54,[299, 8, 28],⟨areaIndex (1,4,5),true,(89219/200000)⟩⟩,
   .regular ⟨.polynomial 56,[62, 292, 16],⟨areaIndex (2,3,4),true,(215681/500000)⟩⟩, .regular ⟨.polynomial 58,[75, 9, 30],⟨areaIndex (2,4,5),true,(109789/250000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(109789/250000)⟩, ⟨areaIndex (2,3,4),true,(215681/500000)⟩, ⟨areaIndex (1,4,5),true,(89219/200000)⟩,
   ⟨areaIndex (1,3,8),true,(389221/1000000)⟩, ⟨areaIndex (1,3,4),true,(112181/250000)⟩, ⟨areaIndex (0,3,7),true,(17843/50000)⟩,
   ⟨areaIndex (0,2,4),true,(14271/31250)⟩, ⟨areaIndex (2,5,9),true,(143213/200000)⟩, ⟨areaIndex (0,2,3),true,(183451/250000)⟩,
   ⟨areaIndex (0,1,3),true,(760689/1000000)⟩, ⟨areaIndex (2,5,8),true,(20241/100000)⟩, ⟨areaIndex (1,5,8),true,(220277/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[70, 13, 281],⟨areaIndex (3,5,7),true,(199677/500000)⟩⟩, .regular ⟨.polynomial 61,[32, 283, 282],⟨areaIndex (4,5,7),true,(159409/500000)⟩⟩,
   .regular ⟨.polynomial 4,[332, 9, 80, 310, 276],⟨areaIndex (1,2,5),true,(10997/100000)⟩⟩, .regular ⟨.polynomial 62,[0, 297, 313, 3, 22],⟨areaIndex (1,2,4),true,(69543/500000)⟩⟩,
   .regular ⟨.polynomial 88,[10, 293, 323, 5, 46],⟨areaIndex (0,3,4),true,(18237/125000)⟩⟩, .regular ⟨.polynomial 64,[324, 43, 319, 294, 45],⟨areaIndex (0,3,5),true,(37413/250000)⟩⟩,
   .regular ⟨.polynomial 89,[78, 311, 11, 316, 40],⟨areaIndex (2,3,7),true,(130703/1000000)⟩⟩, .regular ⟨.polynomial 90,[317, 5, 31, 301, 26],⟨areaIndex (1,4,7),true,(19509/125000)⟩⟩,
   .regular ⟨.polynomial 91,[81, 287, 320, 39, 20],⟨areaIndex (0,5,8),true,(94051/1000000)⟩⟩, .regular ⟨.polynomial 66,[5, 330, 311, 17, 23, 4, 56],⟨areaIndex (2,4,8),true,(13897/125000)⟩⟩,
   .regular ⟨.polynomial 68,[11, 1, 299, 26, 10, 331, 229],⟨areaIndex (0,4,8),true,(57507/500000)⟩⟩, .regular ⟨.polynomial 69,[5, 313, 2, 15, 332, 13, 56],⟨areaIndex (3,5,8),true,(170811/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(170811/1000000)⟩, ⟨areaIndex (0,4,8),true,(57507/500000)⟩, ⟨areaIndex (2,4,8),true,(13897/125000)⟩,
   ⟨areaIndex (0,5,8),true,(94051/1000000)⟩, ⟨areaIndex (1,4,7),true,(19509/125000)⟩, ⟨areaIndex (2,3,7),true,(130703/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37413/250000)⟩, ⟨areaIndex (0,3,4),true,(18237/125000)⟩, ⟨areaIndex (1,2,4),true,(69543/500000)⟩,
   ⟨areaIndex (1,2,5),true,(10997/100000)⟩, ⟨areaIndex (4,5,7),true,(159409/500000)⟩, ⟨areaIndex (3,5,7),true,(199677/500000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 92,[29, 2, 293, 18, 3, 306, 54],⟨areaIndex (0,7,8),true,(117019/1000000)⟩⟩, .regular ⟨.polynomial 70,[12, 3, 294, 14, 1, 307, 55],⟨areaIndex (3,7,8),true,(35473/200000)⟩⟩,
   .regular ⟨.polynomial 22,[23, 295, 17, 31, 335, 38, 41],⟨areaIndex (0,1,8),true,(277979/1000000)⟩⟩, .regular ⟨.polynomial 93,[16, 296, 309, 3, 8, 46, 41],⟨areaIndex (3,4,7),true,(111383/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 5, 318],⟨areaIndex (0,1,4),true,(485993/1000000)⟩⟩, .regular ⟨.polynomial 75,[338, 4, 3],⟨areaIndex (0,3,7),true,(48423/125000)⟩⟩,
   .regular ⟨.polynomial 76,[7, 5, 300],⟨areaIndex (0,4,7),true,(325033/1000000)⟩⟩, .regular ⟨.polynomial 32,[324, 11, 3],⟨areaIndex (1,3,4),true,(235919/500000)⟩⟩,
   .regular ⟨.polynomial 39,[15],⟨areaIndex (0,1,3),false,(106763/125000)⟩⟩, .regular ⟨.polynomial 40,[1],⟨areaIndex (0,1,4),false,(264081/500000)⟩⟩,
   .regular ⟨.polynomial 40,[5],⟨areaIndex (1,3,4),false,(514007/1000000)⟩⟩, .support 85 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [6, 53] ⟨areaIndex (0,1,7),true,(297347/1000000)⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(297347/1000000)⟩, ⟨areaIndex (1,3,4),false,(514007/1000000)⟩, ⟨areaIndex (0,1,4),false,(264081/500000)⟩,
   ⟨areaIndex (0,1,3),false,(106763/125000)⟩, ⟨areaIndex (1,3,4),true,(235919/500000)⟩, ⟨areaIndex (0,4,7),true,(325033/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(48423/125000)⟩, ⟨areaIndex (0,1,4),true,(485993/1000000)⟩, ⟨areaIndex (3,4,7),true,(111383/500000)⟩,
   ⟨areaIndex (0,1,8),true,(277979/1000000)⟩, ⟨areaIndex (3,7,8),true,(35473/200000)⟩, ⟨areaIndex (0,7,8),true,(117019/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.support 94 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [5, 2] ⟨areaIndex (1,4,7),true,(78611/500000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,3,4, false⟩,[4, 330, 7, 1, 20, 5],⟨areaIndex (3,4,7),true,(22989/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,1, true⟩,[4, 328, 15, 11, 4],⟨areaIndex (0,1,8),false,(80037/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,8, false⟩,[4, 1, 2, 332, 0, 348, 16],⟨areaIndex (0,7,8),false,(57521/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(57521/500000)⟩, ⟨areaIndex (0,1,8),false,(80037/250000)⟩, ⟨areaIndex (3,4,7),true,(22989/100000)⟩,
   ⟨areaIndex (1,4,7),true,(78611/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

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
  have hb23 := replayFast_sound hs hx hr hb22 steps22_checked
  have hb24 := replayFast_sound hs hx hr hb23 steps23_checked
  have hb25 := replayFast_sound hs hx hr hb24 steps24_checked
  exact false_of_endpoints (l := 15) (u := 0)
    (index := areaIndex (0,7,8)) (low := (117019/1000000))
    (high := (57521/500000)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmpmppppStage0
