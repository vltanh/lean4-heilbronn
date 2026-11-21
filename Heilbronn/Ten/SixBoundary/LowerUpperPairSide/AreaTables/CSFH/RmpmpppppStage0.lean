module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmppppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppppStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((53829/125000),(881577/1000000)), ((83193/200000),(907/1000)), ((53829/125000),(881577/1000000)), ((83193/200000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((151097/1000000),(788577/1000000)), ((119863/1000000),(311633/500000)), ((21133/200000),(73241/125000)), ((271899/1000000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(172417/250000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,4,7) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(27073784693/31250000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩, ⟨areaIndex (2,3,4),false,(71171/125000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(47039125221/62500000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,4),false,(881577/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(10002339/12500000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,5,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(454853/3125000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,8),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,4),true,(347/500)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (27073784693/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71171/125000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (198034073/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (47039125221/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (10002339/12500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (415356701/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (454853/3125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,4) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (1,3,5) 8

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (1,4,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,4,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,0,1,2,7⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,1,5,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,0,1,3,4⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 0 4 1 2 5 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 4 1 5 7 8

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 7 2 3 5 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 2 5 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 4 0 2 7 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 4 2 3 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 1 4 2 5 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 2 5 0 1 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 2 5 1 3 4 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 7 0 1 2 4

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 5 7 0 1 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 5 7 0 2 4 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 7 8 0 1 2 4

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 9 0 1 3 4

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 7 9 0 1 3 5

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (0,1,3,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,1,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,2,7,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (0,3,4,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,3,7,8)

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .affine (1,4,7,8)

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (2,3,7,8)

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .affine (2,4,5,7)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,4,7,8)

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .affine (2,5,7,9)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (4,5,7,8)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms44 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause44 : Clause := [(terms44.index facts).getD []]

theorem clause44_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause44).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms44 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms44,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms45 : SignedPoly := [((-1),[(0,4,7),(0,3,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(0,3,7)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 7) (c := 9) (d := 3) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms46 : SignedPoly := [((-1),[(0,3,4),(0,4,7)]), ((-1023/1000),[(0,3,4)]), ((1023/1000),[(3,4,7)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 3) (c := 9) (d := 7) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms47 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation49 : Relation := .fan (0,1,3) 7

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (0,1,9) 7

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (0,2,9) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (0,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (1,3,8) 7

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,3,8) 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (2,8,9) 7

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨0,1,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨1,0,2,3,4⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨1,0,3,4,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,0,1,3,9⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,0,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨8,0,2,3,4⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨9,0,2,3,4⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .six 0 7 2 3 4 9

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 0 8 1 3 4 9

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .six 0 9 2 4 7 8

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .six 1 7 0 2 4 9

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 2 7 0 3 4 8

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .six 3 8 0 1 2 5

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 7 8 0 2 4 5

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .six 7 8 1 2 4 5

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .affine (0,1,7,9)

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .affine (0,2,4,8)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (0,4,7,8)

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .affine (0,4,7,9)

def clause78 : Clause := [(relation78.index facts false).getD []]

def terms79 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause79 : Clause := [(terms79.index facts).getD []]

theorem clause79_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause79).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms79 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms79,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms80 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,4)]), ((-1),[(0,7,8)]), ((-1),[(1,7,8)])]

def clause80 : Clause := [(terms80.index facts).getD []]

theorem clause80_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause80).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms80 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms80,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms81 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause81 : Clause := [(terms81.index facts).getD []]

theorem clause81_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause81).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms81 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms81,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms82 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause82 : Clause := [(terms82.index facts).getD []]

theorem clause82_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause82).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms82 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms82,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation83 : Relation := .fan (0,2,3) 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .fan (1,4,8) 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,8,9) 7

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .fan (2,4,8) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨8,1,3,4,9⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .six 0 3 1 2 4 7

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .six 0 3 1 4 7 8

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .six 0 8 2 3 4 9

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .six 1 7 0 2 3 4

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .six 2 8 0 1 4 7

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .six 2 9 0 1 4 7

def clause96 : Clause := [(relation96.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hbox hs,
   clause42_holds S hbox hs,
   clause43_holds S hbox hs,
   clause44_holds S hbox hs,
   clause45_holds S hs,
   clause46_holds S hs,
   clause47_holds S hs,
   clause48_holds S hs,
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   clause79_holds S hs,
   clause80_holds S hs,
   clause81_holds S hs,
   clause82_holds S hs,
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 64, 38],⟨areaIndex (0,4,7),false,(153547/250000)⟩⟩, .regular ⟨.polynomial 1,[10, 54, 38],⟨areaIndex (0,1,8),false,(107047/250000)⟩⟩,
   .regular ⟨.polynomial 1,[11, 65, 55],⟨areaIndex (1,4,8),false,(153547/250000)⟩⟩, .regular ⟨.polynomial 2,[11, 62, 56],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[8, 39, 21],⟨areaIndex (1,3,8),false,(804171/1000000)⟩⟩, .regular ⟨.polynomial 4,[8, 43, 41],⟨areaIndex (4,5,7),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[68, 59, 67, 62, 12],⟨areaIndex (0,2,8),true,(120231/1000000)⟩⟩, .regular ⟨.polynomial 6,[74, 33, 68, 52, 14],⟨areaIndex (1,2,4),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 7,[69, 32, 1, 36, 4],⟨areaIndex (0,2,7),true,(1701/15625)⟩⟩, .regular ⟨.polynomial 8,[38, 33, 37, 34, 5],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 29, 40, 31, 12],⟨areaIndex (3,5,9),true,(128547/1000000)⟩⟩, .regular ⟨.polynomial 10,[72, 49, 65, 3, 20],⟨areaIndex (2,4,7),true,(117429/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(117429/1000000)⟩, ⟨areaIndex (3,5,9),true,(128547/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(1701/15625)⟩, ⟨areaIndex (1,2,4),true,(52731/500000)⟩, ⟨areaIndex (0,2,8),true,(120231/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(695577/1000000)⟩, ⟨areaIndex (1,3,8),false,(804171/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(153547/250000)⟩, ⟨areaIndex (0,1,8),false,(107047/250000)⟩, ⟨areaIndex (0,4,7),false,(153547/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[67, 49, 65, 51, 21],⟨areaIndex (4,5,8),true,(28271/250000)⟩⟩, .regular ⟨.polynomial 12,[69, 50, 66, 54, 11],⟨areaIndex (3,4,8),true,(60597/500000)⟩⟩,
   .regular ⟨.polynomial 13,[61, 68, 4, 80, 60, 69, 22],⟨areaIndex (1,5,7),true,(122077/1000000)⟩⟩, .regular ⟨.polynomial 14,[0, 68, 26, 81, 49, 70, 14],⟨areaIndex (1,5,8),true,(137651/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[6, 69, 27, 77, 40, 71, 15],⟨areaIndex (2,5,8),true,(135099/1000000)⟩⟩, .regular ⟨.polynomial 16,[48, 66, 6, 8, 47, 69, 17],⟨areaIndex (0,3,7),true,(100633/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[29, 66, 42, 61, 1, 60, 13],⟨areaIndex (2,5,7),true,(53319/500000)⟩⟩, .regular ⟨.polynomial 18,[79, 56, 2, 85, 70, 11, 22],⟨areaIndex (0,2,8),true,(146911/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 86, 70, 12, 0, 58, 17],⟨areaIndex (0,2,7),true,(143299/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 59, 39, 13, 2, 65, 24],⟨areaIndex (2,3,7),true,(62097/500000)⟩⟩,
   .regular ⟨.polynomial 21,[33, 14, 46, 61, 5, 60, 19],⟨areaIndex (2,5,7),true,(14151/100000)⟩⟩, .regular ⟨.polynomial 22,[89, 0, 61, 83, 77, 70, 24],⟨areaIndex (0,1,7),true,(150643/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(150643/1000000)⟩, ⟨areaIndex (2,5,7),true,(14151/100000)⟩, ⟨areaIndex (2,3,7),true,(62097/500000)⟩,
   ⟨areaIndex (0,2,7),true,(143299/1000000)⟩, ⟨areaIndex (0,2,8),true,(146911/1000000)⟩, ⟨areaIndex (2,5,7),true,(53319/500000)⟩,
   ⟨areaIndex (0,3,7),true,(100633/1000000)⟩, ⟨areaIndex (2,5,8),true,(135099/1000000)⟩, ⟨areaIndex (1,5,8),true,(137651/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(122077/1000000)⟩, ⟨areaIndex (3,4,8),true,(60597/500000)⟩, ⟨areaIndex (4,5,8),true,(28271/250000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[68, 1, 44, 71, 62, 55, 25],⟨areaIndex (1,3,7),true,(53193/500000)⟩⟩, .regular ⟨.polynomial 24,[92, 38, 17, 77, 91, 2, 33],⟨areaIndex (1,5,7),true,(75979/500000)⟩⟩,
   .regular ⟨.polynomial 25,[92, 37, 63, 78, 79, 0, 20],⟨areaIndex (0,1,8),true,(150409/1000000)⟩⟩, .regular ⟨.polynomial 26,[88, 38, 54, 79, 80, 4, 21],⟨areaIndex (0,2,8),true,(37253/250000)⟩⟩,
   .regular ⟨.polynomial 27,[95, 40, 20, 78, 94, 52, 36],⟨areaIndex (1,7,8),true,(23537/250000)⟩⟩, .regular ⟨.polynomial 28,[73, 78, 87, 62, 95, 44, 39],⟨areaIndex (4,7,9),true,(15653/125000)⟩⟩,
   .regular ⟨.polynomial 29,[73, 79, 87, 63, 95, 45, 40],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 30,[7, 13, 6],⟨areaIndex (0,1,3),true,(178831/500000)⟩⟩,
   .regular ⟨.polynomial 31,[41, 8, 70],⟨areaIndex (0,4,7),false,(111309/200000)⟩⟩, .regular ⟨.polynomial 32,[12, 82, 56],⟨areaIndex (0,2,9),true,(329299/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[90, 87, 20],⟨areaIndex (0,3,4),true,(153597/500000)⟩⟩, .regular ⟨.polynomial 34,[10, 6, 51],⟨areaIndex (1,3,8),true,(146767/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(146767/500000)⟩, ⟨areaIndex (0,3,4),true,(153597/500000)⟩, ⟨areaIndex (0,2,9),true,(329299/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(111309/200000)⟩, ⟨areaIndex (0,1,3),true,(178831/500000)⟩, ⟨areaIndex (5,7,9),true,(5967/50000)⟩,
   ⟨areaIndex (4,7,9),true,(15653/125000)⟩, ⟨areaIndex (1,7,8),true,(23537/250000)⟩, ⟨areaIndex (0,2,8),true,(37253/250000)⟩,
   ⟨areaIndex (0,1,8),true,(150409/1000000)⟩, ⟨areaIndex (1,5,7),true,(75979/500000)⟩, ⟨areaIndex (1,3,7),true,(53193/500000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[74, 7, 48],⟨areaIndex (1,4,8),true,(70037/250000)⟩⟩, .regular ⟨.polynomial 36,[15, 61, 53],⟨areaIndex (2,3,8),true,(155097/500000)⟩⟩,
   .regular ⟨.polynomial 37,[39, 26, 15],⟨areaIndex (4,5,7),false,(311319/500000)⟩⟩, .regular ⟨.polynomial 38,[27, 63, 51],⟨areaIndex (2,4,8),true,(303429/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 63, 9],⟨areaIndex (2,5,9),true,(7077/20000)⟩⟩, .regular ⟨.polynomial 40,[28, 53, 52],⟨areaIndex (4,5,7),true,(74771/250000)⟩⟩,
   .regular ⟨.polynomial 41,[7],⟨areaIndex (0,1,3),false,(346403/500000)⟩⟩, .regular ⟨.polynomial 41,[11],⟨areaIndex (0,3,4),false,(321169/500000)⟩⟩,
   .regular ⟨.polynomial 42,[110],⟨areaIndex (1,3,4),false,(153/500)⟩⟩, .regular ⟨.polynomial 43,[74],⟨areaIndex (2,4,9),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 44,[5],⟨areaIndex (4,5,9),false,(12923/20000)⟩⟩, .support 45 ⟨areaIndex (0,4,7), areaIndex (0,3,4), areaIndex (0,3,7), (1023/1000)⟩ [101, 3] ⟨areaIndex (0,3,7),true,(12977/125000)⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(12977/125000)⟩, ⟨areaIndex (4,5,9),false,(12923/20000)⟩, ⟨areaIndex (2,4,9),false,(153/500)⟩,
   ⟨areaIndex (1,3,4),false,(153/500)⟩, ⟨areaIndex (0,3,4),false,(321169/500000)⟩, ⟨areaIndex (0,1,3),false,(346403/500000)⟩,
   ⟨areaIndex (4,5,7),true,(74771/250000)⟩, ⟨areaIndex (2,5,9),true,(7077/20000)⟩, ⟨areaIndex (2,4,8),true,(303429/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(311319/500000)⟩, ⟨areaIndex (2,3,8),true,(155097/500000)⟩, ⟨areaIndex (1,4,8),true,(70037/250000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.support 46 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [13, 15] ⟨areaIndex (3,4,7),true,(14007/100000)⟩, .regular ⟨.polynomial 47,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 47,[81],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 48,[80],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 27, 4, 28, 18, 97, 82],⟨areaIndex (2,7,9),true,(25857/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[62, 16, 106, 26, 120, 61],⟨areaIndex (0,2,8),false,(459667/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[63, 17, 107, 27, 19, 98],⟨areaIndex (3,4,8),true,(62233/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[64, 18, 108, 28, 110, 94],⟨areaIndex (4,5,8),true,(56609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,2,9, true⟩,[64, 16, 109, 28, 63, 10],⟨areaIndex (2,8,9),false,(111041/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[64, 4, 106, 36, 113, 19, 71],⟨areaIndex (3,7,8),true,(24421/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[14, 3, 111, 114, 15, 13],⟨areaIndex (1,3,8),false,(33531/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[15, 4, 112, 115, 67, 91],⟨areaIndex (2,4,8),false,(152289/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(152289/250000)⟩, ⟨areaIndex (1,3,8),false,(33531/62500)⟩, ⟨areaIndex (3,7,8),true,(24421/200000)⟩,
   ⟨areaIndex (2,8,9),false,(111041/200000)⟩, ⟨areaIndex (4,5,8),true,(56609/500000)⟩, ⟨areaIndex (3,4,8),true,(62233/500000)⟩,
   ⟨areaIndex (0,2,8),false,(459667/1000000)⟩, ⟨areaIndex (2,7,9),true,(25857/200000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,4,7),true,(14007/100000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 5, 113, 116, 109, 75, 30],⟨areaIndex (7,8,9),true,(19533/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,3,4, true⟩,[65, 78, 45, 25, 16, 10],⟨areaIndex (3,4,8),false,(263461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[3, 4, 33, 37, 107, 92, 84],⟨areaIndex (2,7,9),true,(129883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,3,4, true⟩,[4, 5, 34, 38, 18, 1],⟨areaIndex (3,4,7),false,(121933/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[67, 22, 38, 102, 112, 96, 95],⟨areaIndex (2,3,7),true,(160783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[15, 82, 48, 27, 19, 84, 18],⟨areaIndex (4,8,9),false,(20047/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[67, 24, 43, 54, 96, 85, 55],⟨areaIndex (3,7,9),true,(48867/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[68, 11, 50, 27, 134, 133, 132],⟨areaIndex (0,1,8),true,(185101/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[8, 80, 92, 56, 135, 134, 0],⟨areaIndex (0,1,7),true,(202509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[9, 81, 93, 57, 116, 108, 53],⟨areaIndex (1,5,7),true,(96681/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[13, 9, 7, 94, 24, 4],⟨areaIndex (4,7,9),false,(382893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,1, false⟩,[32, 82, 83, 15, 137, 136, 2],⟨areaIndex (0,1,8),true,(5067/25000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(5067/25000)⟩, ⟨areaIndex (4,7,9),false,(382893/1000000)⟩, ⟨areaIndex (1,5,7),true,(96681/500000)⟩,
   ⟨areaIndex (0,1,7),true,(202509/1000000)⟩, ⟨areaIndex (0,1,8),true,(185101/1000000)⟩, ⟨areaIndex (3,7,9),true,(48867/500000)⟩,
   ⟨areaIndex (4,8,9),false,(20047/40000)⟩, ⟨areaIndex (2,3,7),true,(160783/1000000)⟩, ⟨areaIndex (3,4,7),false,(121933/500000)⟩,
   ⟨areaIndex (2,7,9),true,(129883/1000000)⟩, ⟨areaIndex (3,4,8),false,(263461/1000000)⟩, ⟨areaIndex (7,8,9),true,(19533/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[33, 83, 84, 16, 133, 132, 51],⟨areaIndex (0,2,8),true,(95957/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[34, 84, 85, 17, 22, 9],⟨areaIndex (3,4,8),false,(248997/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[31, 5, 49],⟨areaIndex (0,3,7),false,(383911/1000000)⟩⟩, .regular ⟨.polynomial 0,[84, 6, 113],⟨areaIndex (0,4,7),false,(504679/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[85, 4, 129],⟨areaIndex (1,4,8),false,(126127/250000)⟩⟩, .regular ⟨.polynomial 50,[8, 126, 110],⟨areaIndex (0,1,9),true,(388509/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[86, 5, 131],⟨areaIndex (2,4,8),false,(596663/1000000)⟩⟩, .regular ⟨.polynomial 51,[58, 128, 16],⟨areaIndex (0,2,9),true,(183091/500000)⟩⟩,
   .regular ⟨.polynomial 52,[136, 133, 25],⟨areaIndex (0,3,4),true,(155233/500000)⟩⟩, .regular ⟨.polynomial 53,[56, 52, 23],⟨areaIndex (1,3,8),true,(322639/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 106, 24],⟨areaIndex (2,3,8),true,(23493/62500)⟩⟩, .regular ⟨.polynomial 55,[107, 20, 22],⟨areaIndex (2,8,9),true,(80137/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(80137/250000)⟩, ⟨areaIndex (2,3,8),true,(23493/62500)⟩, ⟨areaIndex (1,3,8),true,(322639/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(155233/500000)⟩, ⟨areaIndex (0,2,9),true,(183091/500000)⟩, ⟨areaIndex (2,4,8),false,(596663/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(388509/1000000)⟩, ⟨areaIndex (1,4,8),false,(126127/250000)⟩, ⟨areaIndex (0,4,7),false,(504679/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(383911/1000000)⟩, ⟨areaIndex (3,4,8),false,(248997/1000000)⟩, ⟨areaIndex (0,2,8),true,(95957/500000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 56,[41, 92, 151, 3, 150],⟨areaIndex (0,2,3),false,(838457/1000000)⟩⟩, .regular ⟨.polynomial 57,[152, 129, 151, 133, 42],⟨areaIndex (1,2,4),true,(56349/500000)⟩⟩,
   .regular ⟨.polynomial 58,[153, 129, 151, 134, 43],⟨areaIndex (1,2,5),true,(26411/250000)⟩⟩, .regular ⟨.polynomial 59,[153, 127, 9, 131, 44],⟨areaIndex (1,4,9),true,(87391/500000)⟩⟩,
   .regular ⟨.polynomial 60,[149, 118, 8, 120, 3],⟨areaIndex (2,4,9),true,(16087/125000)⟩⟩, .regular ⟨.polynomial 7,[150, 113, 16, 77, 10],⟨areaIndex (0,2,7),true,(72971/500000)⟩⟩,
   .regular ⟨.polynomial 61,[133, 109, 130, 111, 45],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩, .regular ⟨.polynomial 62,[8, 110, 121, 36, 39],⟨areaIndex (3,8,9),true,(38017/250000)⟩⟩,
   .regular ⟨.polynomial 10,[153, 130, 146, 6, 101],⟨areaIndex (2,4,7),true,(7497/62500)⟩⟩, .regular ⟨.polynomial 63,[159, 112, 12, 5, 48],⟨areaIndex (0,4,9),true,(194127/500000)⟩⟩,
   .regular ⟨.polynomial 64,[155, 113, 13, 5, 99],⟨areaIndex (2,3,4),true,(14841/125000)⟩⟩, .regular ⟨.polynomial 12,[151, 58, 148, 13, 21],⟨areaIndex (0,1,8),true,(11257/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(11257/50000)⟩, ⟨areaIndex (2,3,4),true,(14841/125000)⟩, ⟨areaIndex (0,4,9),true,(194127/500000)⟩,
   ⟨areaIndex (2,4,7),true,(7497/62500)⟩, ⟨areaIndex (3,8,9),true,(38017/250000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩,
   ⟨areaIndex (0,2,7),true,(72971/500000)⟩, ⟨areaIndex (2,4,9),true,(16087/125000)⟩, ⟨areaIndex (1,4,9),true,(87391/500000)⟩,
   ⟨areaIndex (1,2,5),true,(26411/250000)⟩, ⟨areaIndex (1,2,4),true,(56349/500000)⟩, ⟨areaIndex (0,2,3),false,(838457/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[152, 56, 149, 13, 22],⟨areaIndex (0,2,8),true,(253723/1000000)⟩⟩, .regular ⟨.polynomial 65,[153, 57, 150, 14, 43],⟨areaIndex (3,4,8),true,(137439/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[18, 117, 4, 128, 52],⟨areaIndex (0,3,9),true,(229289/1000000)⟩⟩, .regular ⟨.polynomial 15,[76, 152, 110, 160, 123, 154, 23],⟨areaIndex (2,5,8),true,(171101/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 149, 119, 10, 130, 154, 25],⟨areaIndex (2,4,9),true,(1317/10000)⟩⟩, .regular ⟨.polynomial 67,[6, 150, 120, 11, 131, 155, 55],⟨areaIndex (0,3,7),true,(165233/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[121, 6, 14, 158, 142, 155, 57],⟨areaIndex (0,8,9),true,(149809/1000000)⟩⟩, .regular ⟨.polynomial 69,[10, 0, 127, 9, 63, 152, 110],⟨areaIndex (4,7,8),true,(59291/500000)⟩⟩,
   .regular ⟨.polynomial 21,[115, 18, 128, 143, 4, 142, 27],⟨areaIndex (2,5,7),true,(36049/200000)⟩⟩, .regular ⟨.polynomial 70,[4, 36, 11, 151, 25, 143, 113],⟨areaIndex (1,7,9),true,(1373/12500)⟩⟩,
   .regular ⟨.polynomial 23,[150, 1, 57, 19, 144, 137, 107],⟨areaIndex (1,3,7),true,(29939/250000)⟩⟩, .regular ⟨.polynomial 71,[26, 131, 160, 42, 163, 14, 33],⟨areaIndex (0,2,7),true,(55203/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(55203/250000)⟩, ⟨areaIndex (1,3,7),true,(29939/250000)⟩, ⟨areaIndex (1,7,9),true,(1373/12500)⟩,
   ⟨areaIndex (2,5,7),true,(36049/200000)⟩, ⟨areaIndex (4,7,8),true,(59291/500000)⟩, ⟨areaIndex (0,8,9),true,(149809/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(165233/1000000)⟩, ⟨areaIndex (2,4,9),true,(1317/10000)⟩, ⟨areaIndex (2,5,8),true,(171101/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(229289/1000000)⟩, ⟨areaIndex (3,4,8),true,(137439/1000000)⟩, ⟨areaIndex (0,2,8),true,(253723/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 72,[175, 125, 21, 164, 173, 25, 49],⟨areaIndex (0,2,5),true,(99593/1000000)⟩⟩, .regular ⟨.polynomial 73,[170, 120, 164, 133, 0, 5, 110],⟨areaIndex (0,7,8),true,(96419/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[24, 121, 149, 134, 23, 6, 111],⟨areaIndex (1,7,8),true,(99311/1000000)⟩⟩, .regular ⟨.polynomial 28,[155, 160, 30, 5, 177, 44, 68],⟨areaIndex (4,7,9),true,(166663/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[155, 161, 169, 6, 177, 45, 69],⟨areaIndex (5,7,9),true,(150513/1000000)⟩⟩, .regular ⟨.polynomial 30,[44, 11, 6],⟨areaIndex (0,1,3),true,(243749/500000)⟩⟩,
   .regular ⟨.polynomial 75,[45, 163, 8],⟨areaIndex (0,1,9),true,(405349/1000000)⟩⟩, .regular ⟨.polynomial 76,[123, 18, 168],⟨areaIndex (2,4,8),false,(267427/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 165, 53],⟨areaIndex (0,2,9),true,(88739/200000)⟩⟩, .regular ⟨.polynomial 33,[173, 170, 19],⟨areaIndex (0,3,4),true,(323439/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[171, 8, 14],⟨areaIndex (0,4,7),true,(308001/1000000)⟩⟩, .regular ⟨.polynomial 78,[43, 168, 48],⟨areaIndex (0,4,9),false,(198643/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,4,9),false,(198643/250000)⟩, ⟨areaIndex (0,4,7),true,(308001/1000000)⟩, ⟨areaIndex (0,3,4),true,(323439/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(88739/200000)⟩, ⟨areaIndex (2,4,8),false,(267427/500000)⟩, ⟨areaIndex (0,1,9),true,(405349/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(243749/500000)⟩, ⟨areaIndex (5,7,9),true,(150513/1000000)⟩, ⟨areaIndex (4,7,9),true,(166663/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(99311/1000000)⟩, ⟨areaIndex (0,7,8),true,(96419/1000000)⟩, ⟨areaIndex (0,2,5),true,(99593/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 35,[158, 9, 16],⟨areaIndex (1,4,8),true,(310893/1000000)⟩⟩, .regular ⟨.polynomial 39,[16, 58, 8],⟨areaIndex (2,5,9),true,(460641/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[66, 18, 133],⟨areaIndex (4,5,7),true,(203/625)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (0,1,3),false,(676561/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[23],⟨areaIndex (2,4,5),false,(8683/10000)⟩⟩, .regular ⟨.polynomial 44,[3],⟨areaIndex (4,5,9),false,(539359/1000000)⟩⟩,
   .support 46 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [8, 50] ⟨areaIndex (3,4,7),true,(40969/250000)⟩, .support 46 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [63, 51] ⟨areaIndex (0,3,4),false,(240657/500000)⟩,
   .support 79 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [44, 12] ⟨areaIndex (2,4,9),true,(38239/250000)⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[5, 22, 27, 60, 12, 174, 159],⟨areaIndex (2,7,9),true,(6203/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,4, false⟩,[139, 168, 11, 61, 191, 44],⟨areaIndex (2,4,7),true,(124037/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[140, 10, 184, 35, 198, 139],⟨areaIndex (0,2,8),false,(212897/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),false,(212897/500000)⟩, ⟨areaIndex (2,4,7),true,(124037/1000000)⟩, ⟨areaIndex (2,7,9),true,(6203/40000)⟩,
   ⟨areaIndex (2,4,9),true,(38239/250000)⟩, ⟨areaIndex (0,3,4),false,(240657/500000)⟩, ⟨areaIndex (3,4,7),true,(40969/250000)⟩,
   ⟨areaIndex (4,5,9),false,(539359/1000000)⟩, ⟨areaIndex (2,4,5),false,(8683/10000)⟩, ⟨areaIndex (0,1,3),false,(676561/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(203/625)⟩, ⟨areaIndex (2,5,9),true,(460641/1000000)⟩, ⟨areaIndex (1,4,8),true,(310893/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,0,9, true⟩,[141, 11, 185, 36, 17, 12],⟨areaIndex (0,8,9),false,(346403/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[142, 12, 186, 37, 15, 177],⟨areaIndex (3,4,8),true,(7129/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,5, false⟩,[143, 13, 187, 38, 189, 173],⟨areaIndex (4,5,8),true,(116791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,3,9, true⟩,[143, 4, 16, 27, 36, 165, 154],⟨areaIndex (3,7,9),true,(4487/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[143, 6, 185, 28, 192, 53, 44],⟨areaIndex (3,7,8),true,(74851/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,0,1, false⟩,[9, 3, 190, 193, 23, 203],⟨areaIndex (0,1,8),true,(22829/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[10, 4, 191, 194, 14, 93],⟨areaIndex (1,3,8),false,(94847/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,4, true⟩,[11, 5, 192, 195, 148, 183],⟨areaIndex (1,4,8),false,(231419/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,2,3, true⟩,[12, 6, 193, 196, 55, 88],⟨areaIndex (2,3,8),false,(8962/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,2,4, true⟩,[13, 7, 194, 197, 149, 46],⟨areaIndex (2,4,8),false,(258979/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[14, 8, 195, 198, 191, 6, 30],⟨areaIndex (7,8,9),true,(55469/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,4, true⟩,[4, 6, 32, 36, 209, 25, 196],⟨areaIndex (0,4,7),true,(165487/500000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(165487/500000)⟩, ⟨areaIndex (7,8,9),true,(55469/500000)⟩, ⟨areaIndex (2,4,8),false,(258979/500000)⟩,
   ⟨areaIndex (2,3,8),false,(8962/15625)⟩, ⟨areaIndex (1,4,8),false,(231419/500000)⟩, ⟨areaIndex (1,3,8),false,(94847/200000)⟩,
   ⟨areaIndex (0,1,8),true,(22829/100000)⟩, ⟨areaIndex (3,7,8),true,(74851/500000)⟩, ⟨areaIndex (3,7,9),true,(4487/40000)⟩,
   ⟨areaIndex (4,5,8),true,(116791/1000000)⟩, ⟨areaIndex (3,4,8),true,(7129/50000)⟩, ⟨areaIndex (0,8,9),false,(346403/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,8), 7,3,4, true⟩,[5, 7, 33, 37, 99, 70],⟨areaIndex (3,4,7),false,(9101/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,4,8, false⟩,[6, 8, 34, 38, 24, 11],⟨areaIndex (4,7,8),true,(127997/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[149, 23, 76, 184, 194, 51, 177],⟨areaIndex (2,3,7),true,(40511/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,0,3, false⟩,[7, 1, 36, 185, 23, 29, 203],⟨areaIndex (0,3,7),false,(307361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[98, 165, 48, 65, 102, 167, 22],⟨areaIndex (4,8,9),false,(19807/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,4,9, false⟩,[8, 12, 173, 2, 103, 168, 0],⟨areaIndex (4,7,9),false,(293303/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[25, 27, 45, 19, 180, 169, 59],⟨areaIndex (3,7,9),true,(56941/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[26, 28, 46, 20, 26],⟨areaIndex (4,5,7),false,(282009/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[10, 6, 176, 21, 219, 218, 14],⟨areaIndex (0,1,7),true,(58327/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 164, 7, 18, 67, 66, 199],⟨areaIndex (1,2,8),true,(99117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[2, 165, 8, 19, 103, 9],⟨areaIndex (3,4,8),false,(47859/200000)⟩⟩, .regular ⟨.polynomial 80,[45, 44],⟨areaIndex (0,1,4),true,(35129/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(35129/50000)⟩, ⟨areaIndex (3,4,8),false,(47859/200000)⟩, ⟨areaIndex (1,2,8),true,(99117/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(58327/250000)⟩, ⟨areaIndex (4,5,7),false,(282009/500000)⟩, ⟨areaIndex (3,7,9),true,(56941/500000)⟩,
   ⟨areaIndex (4,7,9),false,(293303/1000000)⟩, ⟨areaIndex (4,8,9),false,(19807/50000)⟩, ⟨areaIndex (0,3,7),false,(307361/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(40511/250000)⟩, ⟨areaIndex (4,7,8),true,(127997/1000000)⟩, ⟨areaIndex (3,4,7),false,(9101/40000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 81,[45, 167],⟨areaIndex (1,3,5),true,(699161/1000000)⟩⟩, .regular ⟨.polynomial 82,[46, 168],⟨areaIndex (1,4,5),true,(699161/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[50, 56, 11],⟨areaIndex (0,2,3),true,(548089/1000000)⟩⟩, .regular ⟨.polynomial 51,[51, 208, 29],⟨areaIndex (0,2,9),true,(468887/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[216, 213, 26],⟨areaIndex (0,3,4),true,(16429/50000)⟩⟩, .regular ⟨.polynomial 84,[199, 50, 15],⟨areaIndex (1,4,8),true,(80077/250000)⟩⟩,
   .regular ⟨.polynomial 85,[51, 56, 19],⟨areaIndex (1,8,9),true,(320089/1000000)⟩⟩, .regular ⟨.polynomial 54,[16, 187, 26],⟨areaIndex (2,3,8),true,(202373/500000)⟩⟩,
   .regular ⟨.polynomial 86,[33, 188, 18],⟨areaIndex (2,4,8),true,(172517/500000)⟩⟩, .regular ⟨.polynomial 55,[189, 35, 22],⟨areaIndex (2,8,9),true,(359013/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[233, 210, 10, 214, 42],⟨areaIndex (1,2,4),true,(14573/125000)⟩⟩, .regular ⟨.polynomial 58,[234, 10, 232, 215, 43],⟨areaIndex (1,2,5),true,(10889/100000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(10889/100000)⟩, ⟨areaIndex (1,2,4),true,(14573/125000)⟩, ⟨areaIndex (2,8,9),true,(359013/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(172517/500000)⟩, ⟨areaIndex (2,3,8),true,(202373/500000)⟩, ⟨areaIndex (1,8,9),true,(320089/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(80077/250000)⟩, ⟨areaIndex (0,3,4),true,(16429/50000)⟩, ⟨areaIndex (0,2,9),true,(468887/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(548089/1000000)⟩, ⟨areaIndex (1,4,5),true,(699161/1000000)⟩, ⟨areaIndex (1,3,5),true,(699161/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 62,[4, 187, 198, 34, 116],⟨areaIndex (3,8,9),true,(20793/125000)⟩⟩, .regular ⟨.polynomial 87,[198, 188, 40, 190, 43],⟨areaIndex (2,3,4),true,(146037/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[26, 19, 219, 43, 20],⟨areaIndex (0,3,7),true,(18047/100000)⟩⟩, .regular ⟨.polynomial 65,[227, 6, 224, 7, 16],⟨areaIndex (0,2,8),true,(58279/200000)⟩⟩,
   .regular ⟨.polynomial 65,[228, 7, 225, 8, 40],⟨areaIndex (3,4,8),true,(163763/1000000)⟩⟩, .regular ⟨.polynomial 89,[11, 4, 10, 0, 34],⟨areaIndex (4,8,9),true,(44577/200000)⟩⟩,
   .regular ⟨.polynomial 90,[204, 0, 8, 193, 128],⟨areaIndex (3,8,9),true,(176851/1000000)⟩⟩, .regular ⟨.polynomial 91,[8, 4, 213, 16, 221, 14, 51],⟨areaIndex (2,4,7),true,(30321/200000)⟩⟩,
   .regular ⟨.polynomial 92,[214, 232, 65, 15, 14, 5, 52],⟨areaIndex (4,7,8),true,(18307/125000)⟩⟩, .regular ⟨.polynomial 67,[7, 226, 196, 69, 207, 33, 29],⟨areaIndex (2,4,9),true,(26393/125000)⟩⟩,
   .regular ⟨.polynomial 67,[8, 227, 197, 70, 208, 34, 132],⟨areaIndex (0,3,7),true,(212083/1000000)⟩⟩, .regular ⟨.polynomial 93,[198, 7, 1, 235, 209, 232, 46],⟨areaIndex (2,3,4),true,(79943/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(79943/500000)⟩, ⟨areaIndex (0,3,7),true,(212083/1000000)⟩, ⟨areaIndex (2,4,9),true,(26393/125000)⟩,
   ⟨areaIndex (4,7,8),true,(18307/125000)⟩, ⟨areaIndex (2,4,7),true,(30321/200000)⟩, ⟨areaIndex (3,8,9),true,(176851/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(44577/200000)⟩, ⟨areaIndex (3,4,8),true,(163763/1000000)⟩, ⟨areaIndex (0,2,8),true,(58279/200000)⟩,
   ⟨areaIndex (0,3,7),true,(18047/100000)⟩, ⟨areaIndex (2,3,4),true,(146037/1000000)⟩, ⟨areaIndex (3,8,9),true,(20793/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 94,[21, 218, 0, 27, 19, 226, 188],⟨areaIndex (1,3,7),true,(26959/200000)⟩⟩, .regular ⟨.polynomial 71,[20, 205, 234, 34, 237, 5, 26],⟨areaIndex (0,2,7),true,(62399/250000)⟩⟩,
   .regular ⟨.polynomial 95,[26, 206, 220, 10, 38, 28, 40],⟨areaIndex (0,1,7),true,(60451/250000)⟩⟩, .regular ⟨.polynomial 96,[221, 23, 39, 228, 0, 5, 192],⟨areaIndex (2,7,9),true,(78383/500000)⟩⟩,
   .regular ⟨.polynomial 74,[17, 195, 26, 208, 16, 7, 59],⟨areaIndex (1,7,8),true,(105737/1000000)⟩⟩, .regular ⟨.polynomial 30,[2, 6, 4],⟨areaIndex (0,1,3),true,(294341/500000)⟩⟩,
   .regular ⟨.polynomial 31,[195, 3, 224],⟨areaIndex (0,4,7),false,(58173/125000)⟩⟩, .regular ⟨.polynomial 32,[5, 236, 3],⟨areaIndex (0,2,9),true,(249681/500000)⟩⟩,
   .regular ⟨.polynomial 33,[244, 241, 15],⟨areaIndex (0,3,4),true,(349763/1000000)⟩⟩, .regular ⟨.polynomial 38,[13, 213, 12],⟨areaIndex (2,4,8),true,(391061/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[1],⟨areaIndex (0,1,3),false,(650237/1000000)⟩⟩, .regular ⟨.polynomial 41,[5],⟨areaIndex (0,3,4),false,(205659/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),false,(205659/500000)⟩, ⟨areaIndex (0,1,3),false,(650237/1000000)⟩, ⟨areaIndex (2,4,8),true,(391061/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(349763/1000000)⟩, ⟨areaIndex (0,2,9),true,(249681/500000)⟩, ⟨areaIndex (0,4,7),false,(58173/125000)⟩,
   ⟨areaIndex (0,1,3),true,(294341/500000)⟩, ⟨areaIndex (1,7,8),true,(105737/1000000)⟩, ⟨areaIndex (2,7,9),true,(78383/500000)⟩,
   ⟨areaIndex (0,1,7),true,(60451/250000)⟩, ⟨areaIndex (0,2,7),true,(62399/250000)⟩, ⟨areaIndex (1,3,7),true,(26959/200000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 42,[36],⟨areaIndex (1,3,4),false,(14871/50000)⟩⟩, .support 46 ⟨areaIndex (0,3,4), areaIndex (0,4,7), areaIndex (3,4,7), (1023/1000)⟩ [4, 6] ⟨areaIndex (3,4,7),true,(23831/125000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[3, 13, 15, 11, 6, 239, 224],⟨areaIndex (2,7,9),true,(177239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,4, false⟩,[203, 5, 248, 23, 6, 15],⟨areaIndex (3,4,8),true,(172019/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[203, 1, 245, 14, 252, 32, 21],⟨areaIndex (3,7,8),true,(41233/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[5, 1, 250, 253, 6, 4],⟨areaIndex (1,3,8),false,(84689/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,4,7, false⟩,[6, 2, 251, 254, 11, 4],⟨areaIndex (4,7,8),false,(21183/100000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (4,7,8),false,(21183/100000)⟩, ⟨areaIndex (1,3,8),false,(84689/200000)⟩, ⟨areaIndex (3,7,8),true,(41233/250000)⟩,
   ⟨areaIndex (3,4,8),true,(172019/1000000)⟩, ⟨areaIndex (2,7,9),true,(177239/1000000)⟩, ⟨areaIndex (3,4,7),true,(23831/125000)⟩,
   ⟨areaIndex (1,3,4),false,(14871/50000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def zeroTest : BaryTest := ⟨(1,3,8), 7,4,7, false⟩

def zeroInputs : List Endpoint := [⟨areaIndex (1,3,8),false,(84689/200000)⟩, ⟨areaIndex (3,7,8),true,(41233/250000)⟩, ⟨areaIndex (1,7,8),true,(105737/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(26959/200000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(23831/125000)⟩,
   ⟨areaIndex (4,7,8),false,(21183/100000)⟩]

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
  have hsub : zeroInputs.all (state16.contains) = true := by decide +kernel
  have hz : ∀ e ∈ zeroInputs, e.Holds (areaVars W) := fun e he =>
    hb17 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))
  have hc : zeroTest.upperAt facts (scalarBox zeroInputs) = some (-391835437/52930625000) := by decide +kernel
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hz) hc
  norm_num [BaryTest.target,zeroTest,Bracket.eval,sgArea,sarea_self₁₃,sarea_self₂₃] at hh


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpppppStage0
