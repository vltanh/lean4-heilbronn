module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(721/1000)), ((21139/200000),(589857/1000000)), ((93/250),(881577/1000000)), ((83193/200000),(907/1000)), ((21139/200000),(881577/1000000)), ((23551/50000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((72219/250000),(907/1000)), ((119863/1000000),(661359/1000000)), ((21133/200000),(758581/1000000)), ((4883/20000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(119149/157000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true,
   Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false, Bracket.fact (1,4,7) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(35729857/39250000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (1,4,5),false,(881577/1000000)⟩, ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (1,3,4),false,(178861/200000)⟩,
   ⟨areaIndex (0,3,5),false,(880137/1000000)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,1,9),false,(911779913/1226562500)⟩,
   ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,8),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (814107/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (35729857/39250000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (178861/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (880137/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (911779913/1226562500) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .six 0 7 2 3 5 9

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .six 1 3 0 4 7 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 1 3 2 4 5 7

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 3 5 1 2 4 7

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 7 9 0 1 3 5

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 8 9 0 2 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,1,3,7)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (0,4,8,9)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (1,3,4,7)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (1,4,5,8)

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .affine (2,4,5,8)

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .affine (2,4,7,9)

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (2,5,7,9)

def clause16 : Clause := [(relation16.index facts true).getD []]

def terms17 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms18 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause18 : Clause := [(terms18.index facts).getD []]

theorem clause18_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause18).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms18 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms18,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms19 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause19 : Clause := [(terms19.index facts).getD []]

theorem clause19_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause19).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms19 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms19,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms20 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause20 : Clause := [(terms20.index facts).getD []]

theorem clause20_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause20).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms20 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms20,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms21 : SignedPoly := [((880137/1000000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause21 : Clause := [(terms21.index facts).getD []]

theorem clause21_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause21).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms21 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms21,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms22 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause22 : Clause := [(terms22.index facts).getD []]

theorem clause22_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause22).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms22 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms22,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms23 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation26 : Relation := .fan (0,1,3) 7

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .fan (0,1,4) 8

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .fan (0,1,9) 7

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .fan (0,2,4) 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (0,2,9) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (0,4,7) 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .fan (1,3,4) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (1,3,8) 7

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (2,4,5) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,4,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (2,5,9) 7

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,8,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (3,5,9) 8

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (4,5,7) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 1 3 0 2 4 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .six 3 5 2 4 8 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 7 1 2 3 5

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .affine (0,2,7,9)

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .affine (1,4,7,9)

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (2,3,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (2,3,7,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (4,5,8,9)

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .fan (0,2,3) 7

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (0,3,4) 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (0,4,9) 8

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .fan (2,3,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 7 2 3 5 9

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 4 3 5 8 9

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (0,1,7,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .affine (0,3,4,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,5,8,9)

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause66 : Clause := [(relation66.index facts false).getD []]

def terms67 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause67 : Clause := [(terms67.index facts).getD []]

theorem clause67_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause67).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms67 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms67,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms68 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause68 : Clause := [(terms68.index facts).getD []]

theorem clause68_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause68).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms68 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms68,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation69 : Relation := .fan (1,4,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (4,5,9) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .six 5 9 2 3 4 7

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (2,3,8) 7

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .six 4 8 0 1 2 3

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .affine (0,2,4,8)

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 5 9 2 3 7 8

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .affine (1,3,7,8)

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .fan (1,5,9) 7

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .six 5 8 1 3 4 7

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 5 9 0 1 4 8

def clause84 : Clause := [(relation84.index facts false).getD []]

def relation85 : Relation := .affine (0,1,4,8)

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .six 5 8 0 2 3 9

def clause86 : Clause := [(relation86.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   clause17_holds S hbox hs,
   clause18_holds S hbox hs,
   clause19_holds S hbox hs,
   clause20_holds S hbox hs,
   clause21_holds S hbox hs,
   clause22_holds S hs,
   clause23_holds S hs,
   clause24_holds S hs,
   clause25_holds S hs,
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   clause67_holds S hs,
   clause68_holds S hs,
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[62, 18, 56, 31, 2],⟨areaIndex (0,3,9),true,(107507/1000000)⟩⟩, .regular ⟨.polynomial 1,[49, 19, 42, 32, 3],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[43, 12, 39, 21, 2],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 13, 30, 22, 3],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 53, 22, 63, 35, 55, 5],⟨areaIndex (0,3,7),true,(21781/200000)⟩⟩, .regular ⟨.polynomial 5,[59, 3, 54, 47, 57, 45, 14],⟨areaIndex (4,7,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[36, 46, 21, 54, 35, 47, 11],⟨areaIndex (2,5,7),true,(130197/1000000)⟩⟩, .regular ⟨.polynomial 7,[54, 27, 36, 48, 52, 31, 9],⟨areaIndex (1,4,7),true,(10269/100000)⟩⟩,
   .regular ⟨.polynomial 8,[49, 57, 64, 43, 74, 25, 17],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 9,[71, 19, 65, 34, 69, 25, 11],⟨areaIndex (0,8,9),true,(58233/500000)⟩⟩,
   .regular ⟨.polynomial 10,[75, 5, 50],⟨areaIndex (0,1,3),true,(58981/200000)⟩⟩, .regular ⟨.polynomial 11,[64, 1, 22],⟨areaIndex (0,4,9),true,(151233/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(151233/500000)⟩, ⟨areaIndex (0,1,3),true,(58981/200000)⟩, ⟨areaIndex (0,8,9),true,(58233/500000)⟩,
   ⟨areaIndex (5,7,9),true,(5967/50000)⟩, ⟨areaIndex (1,4,7),true,(10269/100000)⟩, ⟨areaIndex (2,5,7),true,(130197/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(93949/1000000)⟩, ⟨areaIndex (0,3,7),true,(21781/200000)⟩, ⟨areaIndex (2,5,8),true,(111151/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (0,3,9),true,(107507/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[52, 4, 35],⟨areaIndex (1,3,4),true,(28869/100000)⟩⟩, .regular ⟨.polynomial 13,[51, 10, 27],⟨areaIndex (1,4,5),true,(297151/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[42, 10, 28],⟨areaIndex (2,4,5),true,(297151/1000000)⟩⟩, .regular ⟨.polynomial 15,[44, 41, 9],⟨areaIndex (2,4,9),true,(279949/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[9, 42, 7],⟨areaIndex (2,5,9),true,(342537/1000000)⟩⟩, .regular ⟨.polynomial 17,[74],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 17,[7],⟨areaIndex (0,3,4),false,(141019/200000)⟩⟩, .regular ⟨.polynomial 18,[6],⟨areaIndex (0,1,4),false,(71131/100000)⟩⟩,
   .regular ⟨.polynomial 18,[87],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,9),false,(702849/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(720051/1000000)⟩⟩, .regular ⟨.polynomial 20,[36],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(721/1000)⟩, ⟨areaIndex (2,4,5),false,(720051/1000000)⟩, ⟨areaIndex (2,4,9),false,(702849/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,1,4),false,(71131/100000)⟩, ⟨areaIndex (0,3,4),false,(141019/200000)⟩,
   ⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (2,5,9),true,(342537/1000000)⟩, ⟨areaIndex (2,4,9),true,(279949/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,4,5),true,(297151/1000000)⟩, ⟨areaIndex (1,3,4),true,(28869/100000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[7],⟨areaIndex (4,5,9),false,(657463/1000000)⟩⟩, .regular ⟨.polynomial 21,[49],⟨areaIndex (3,5,9),false,(787137/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[50],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 22,[60],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(702849/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 69, 24, 94, 87, 72, 60],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[10, 68, 83, 94, 29, 28, 51],⟨areaIndex (3,8,9),true,(5937/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[38, 1, 80, 90, 88, 65, 52],⟨areaIndex (3,4,7),true,(933/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[39, 2, 81, 91, 88, 65, 50],⟨areaIndex (3,5,7),true,(83653/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[40, 3, 82, 92, 88, 65, 2],⟨areaIndex (3,7,8),true,(7387/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[41, 4, 83, 93, 84, 30, 44],⟨areaIndex (5,7,8),true,(11929/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 57, 88, 90, 17, 14],⟨areaIndex (1,3,8),false,(625903/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(625903/1000000)⟩, ⟨areaIndex (5,7,8),true,(11929/125000)⟩, ⟨areaIndex (3,7,8),true,(7387/62500)⟩,
   ⟨areaIndex (3,5,7),true,(83653/250000)⟩, ⟨areaIndex (3,4,7),true,(933/6250)⟩, ⟨areaIndex (3,8,9),true,(5937/62500)⟩,
   ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(702849/1000000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),false,(787137/1000000)⟩, ⟨areaIndex (4,5,9),false,(657463/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[42, 55, 86, 91, 85, 53, 27],⟨areaIndex (7,8,9),true,(95783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,1,5, true⟩,[16, 5, 29, 77, 78, 23],⟨areaIndex (1,5,7),true,(137173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[42, 5, 0, 78, 17, 24],⟨areaIndex (1,4,7),false,(190861/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[43, 6, 1, 79, 87, 72],⟨areaIndex (2,3,7),true,(9661/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 6, 76, 80, 106, 96, 90],⟨areaIndex (0,5,7),true,(30159/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 7, 77, 81, 84, 72, 66],⟨areaIndex (2,7,9),true,(30159/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[45, 56, 39, 80, 87, 71, 35],⟨areaIndex (2,7,8),true,(24231/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 11, 72, 3, 89, 84, 29],⟨areaIndex (1,5,7),true,(40117/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 12, 73, 4, 88, 83, 82],⟨areaIndex (1,7,8),true,(117611/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,2,5, true⟩,[16, 13, 74, 5, 78, 30],⟨areaIndex (2,5,7),true,(132673/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[17, 14, 75, 6, 19, 70],⟨areaIndex (3,5,7),false,(649533/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[18, 15, 76, 7, 24, 19],⟨areaIndex (4,5,7),false,(56629/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(56629/100000)⟩, ⟨areaIndex (3,5,7),false,(649533/1000000)⟩, ⟨areaIndex (2,5,7),true,(132673/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(117611/1000000)⟩, ⟨areaIndex (1,5,7),true,(40117/200000)⟩, ⟨areaIndex (2,7,8),true,(24231/250000)⟩,
   ⟨areaIndex (2,7,9),true,(30159/250000)⟩, ⟨areaIndex (0,5,7),true,(30159/250000)⟩, ⟨areaIndex (2,3,7),true,(9661/100000)⟩,
   ⟨areaIndex (1,4,7),false,(190861/500000)⟩, ⟨areaIndex (1,5,7),true,(137173/1000000)⟩, ⟨areaIndex (7,8,9),true,(95783/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[25, 62, 44, 76, 79, 69, 66],⟨areaIndex (3,8,9),true,(117023/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[27, 43, 7, 78, 117, 116, 112],⟨areaIndex (0,1,7),true,(4673/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[24, 60, 1, 69, 83, 33],⟨areaIndex (2,5,8),true,(61233/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 16, 63, 65, 72, 69, 68],⟨areaIndex (3,8,9),true,(61773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[27, 62, 63, 66, 119, 118, 115],⟨areaIndex (0,1,8),true,(7281/50000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[28, 63, 64, 67, 114, 113, 111],⟨areaIndex (0,2,8),true,(7281/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[29, 64, 65, 68, 108, 13, 103],⟨areaIndex (0,7,8),true,(123219/1000000)⟩⟩, .regular ⟨.polynomial 24,[10, 20],⟨areaIndex (1,3,5),true,(719893/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 21],⟨areaIndex (2,3,5),true,(349603/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 52, 97],⟨areaIndex (0,1,3),true,(351441/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 111, 96],⟨areaIndex (0,1,4),true,(16581/50000)⟩⟩, .regular ⟨.polynomial 28,[9, 108, 94],⟨areaIndex (0,1,9),true,(20971/62500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(20971/62500)⟩, ⟨areaIndex (0,1,4),true,(16581/50000)⟩, ⟨areaIndex (0,1,3),true,(351441/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(349603/500000)⟩, ⟨areaIndex (1,3,5),true,(719893/1000000)⟩, ⟨areaIndex (0,7,8),true,(123219/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(7281/50000)⟩, ⟨areaIndex (0,1,8),true,(7281/50000)⟩, ⟨areaIndex (3,8,9),true,(61773/500000)⟩,
   ⟨areaIndex (2,5,8),true,(61233/500000)⟩, ⟨areaIndex (0,1,7),true,(4673/31250)⟩, ⟨areaIndex (3,8,9),true,(117023/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 29,[6, 113, 88],⟨areaIndex (0,2,4),true,(16581/50000)⟩⟩, .regular ⟨.polynomial 30,[120, 110, 19],⟨areaIndex (0,2,9),true,(76659/250000)⟩⟩,
   .regular ⟨.polynomial 31,[115, 7, 74],⟨areaIndex (0,4,7),true,(309219/1000000)⟩⟩, .regular ⟨.polynomial 32,[103, 55, 31],⟨areaIndex (1,3,4),true,(34497/100000)⟩⟩,
   .regular ⟨.polynomial 33,[104, 19, 30],⟨areaIndex (1,3,8),true,(328803/1000000)⟩⟩, .regular ⟨.polynomial 34,[93, 14, 79],⟨areaIndex (2,4,5),true,(154233/500000)⟩⟩,
   .regular ⟨.polynomial 35,[95, 24, 60],⟨areaIndex (2,4,9),true,(61517/200000)⟩⟩, .regular ⟨.polynomial 36,[21, 25, 58],⟨areaIndex (2,5,9),true,(372649/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[25, 26, 31],⟨areaIndex (2,8,9),true,(313343/1000000)⟩⟩, .regular ⟨.polynomial 38,[88, 17, 79],⟨areaIndex (3,5,9),true,(154773/500000)⟩⟩,
   .regular ⟨.polynomial 39,[84, 82, 35],⟨areaIndex (4,5,7),true,(35179/125000)⟩⟩, .regular ⟨.polynomial 40,[139, 15, 137, 119, 53],⟨areaIndex (1,2,5),true,(104853/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(104853/1000000)⟩, ⟨areaIndex (4,5,7),true,(35179/125000)⟩, ⟨areaIndex (3,5,9),true,(154773/500000)⟩,
   ⟨areaIndex (2,8,9),true,(313343/1000000)⟩, ⟨areaIndex (2,5,9),true,(372649/1000000)⟩, ⟨areaIndex (2,4,9),true,(61517/200000)⟩,
   ⟨areaIndex (2,4,5),true,(154233/500000)⟩, ⟨areaIndex (1,3,8),true,(328803/1000000)⟩, ⟨areaIndex (1,3,4),true,(34497/100000)⟩,
   ⟨areaIndex (0,4,7),true,(309219/1000000)⟩, ⟨areaIndex (0,2,9),true,(76659/250000)⟩, ⟨areaIndex (0,2,4),true,(16581/50000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 41,[132, 103, 10, 15, 48],⟨areaIndex (0,2,3),true,(309363/1000000)⟩⟩, .regular ⟨.polynomial 42,[1, 104, 116, 16, 49],⟨areaIndex (1,2,3),true,(103713/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 41, 114, 17, 78],⟨areaIndex (2,3,7),true,(100719/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 5, 19, 106, 48],⟨areaIndex (1,3,9),true,(10921/100000)⟩⟩,
   .regular ⟨.polynomial 44,[142, 19, 132, 4, 80],⟨areaIndex (0,2,5),true,(5951/62500)⟩⟩, .regular ⟨.polynomial 45,[21, 42, 33, 96, 30],⟨areaIndex (1,5,8),true,(134489/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[21, 88, 10, 97, 52],⟨areaIndex (2,5,8),true,(126639/1000000)⟩⟩, .regular ⟨.polynomial 46,[29, 108, 16, 124, 40],⟨areaIndex (0,2,7),true,(111767/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[23, 129, 10, 0, 111, 39, 56],⟨areaIndex (0,3,7),true,(76867/500000)⟩⟩, .regular ⟨.polynomial 47,[20, 121, 110, 23, 18, 7, 60],⟨areaIndex (0,2,7),true,(66293/500000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 6, 131, 18, 70, 122, 64],⟨areaIndex (4,7,9),true,(32587/250000)⟩⟩, .regular ⟨.polynomial 6,[17, 123, 12, 9, 112, 27, 62],⟨areaIndex (2,5,7),true,(21641/125000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(21641/125000)⟩, ⟨areaIndex (4,7,9),true,(32587/250000)⟩, ⟨areaIndex (0,2,7),true,(66293/500000)⟩,
   ⟨areaIndex (0,3,7),true,(76867/500000)⟩, ⟨areaIndex (0,2,7),true,(111767/1000000)⟩, ⟨areaIndex (2,5,8),true,(126639/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(134489/1000000)⟩, ⟨areaIndex (0,2,5),true,(5951/62500)⟩, ⟨areaIndex (1,3,9),true,(10921/100000)⟩,
   ⟨areaIndex (2,3,7),true,(100719/1000000)⟩, ⟨areaIndex (1,2,3),true,(103713/1000000)⟩, ⟨areaIndex (0,2,3),true,(309363/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 48,[112, 14, 15, 108, 17, 103, 57],⟨areaIndex (4,8,9),true,(47703/500000)⟩⟩, .regular ⟨.polynomial 49,[11, 14, 29, 114, 13, 53, 58],⟨areaIndex (1,4,7),true,(123253/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[30, 135, 142, 121, 152, 103, 68],⟨areaIndex (5,7,9),true,(3521/25000)⟩⟩, .regular ⟨.polynomial 9,[14, 97, 143, 18, 10, 35, 60],⟨areaIndex (0,8,9),true,(141077/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[38, 7, 128],⟨areaIndex (0,1,3),true,(39627/100000)⟩⟩, .regular ⟨.polynomial 50,[7, 138, 47],⟨areaIndex (0,2,9),true,(173111/500000)⟩⟩,
   .regular ⟨.polynomial 11,[143, 2, 5],⟨areaIndex (0,4,9),true,(329483/1000000)⟩⟩, .regular ⟨.polynomial 12,[131, 5, 59],⟨areaIndex (1,3,4),true,(365533/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[130, 14, 106],⟨areaIndex (1,4,5),true,(320489/1000000)⟩⟩, .regular ⟨.polynomial 51,[7, 128, 10],⟨areaIndex (1,4,9),true,(346601/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[19, 123, 62],⟨areaIndex (2,3,4),true,(342999/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 52, 61],⟨areaIndex (2,3,8),true,(63167/200000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(63167/200000)⟩, ⟨areaIndex (2,3,4),true,(342999/1000000)⟩, ⟨areaIndex (1,4,9),true,(346601/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(320489/1000000)⟩, ⟨areaIndex (1,3,4),true,(365533/1000000)⟩, ⟨areaIndex (0,4,9),true,(329483/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(173111/500000)⟩, ⟨areaIndex (0,1,3),true,(39627/100000)⟩, ⟨areaIndex (0,8,9),true,(141077/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(3521/25000)⟩, ⟨areaIndex (1,4,7),true,(123253/1000000)⟩, ⟨areaIndex (4,8,9),true,(47703/500000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 14,[124, 17, 110],⟨areaIndex (2,4,5),true,(312639/1000000)⟩⟩, .regular ⟨.polynomial 15,[126, 55, 14],⟨areaIndex (2,4,9),true,(21499/62500)⟩⟩,
   .regular ⟨.polynomial 16,[14, 56, 11],⟨areaIndex (2,5,9),true,(108651/250000)⟩⟩, .regular ⟨.polynomial 54,[113, 14, 109],⟨areaIndex (4,5,9),true,(140703/500000)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (0,3,4),false,(60373/100000)⟩⟩, .regular ⟨.polynomial 18,[9],⟨areaIndex (0,1,4),false,(634467/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[43],⟨areaIndex (1,3,4),false,(33419/50000)⟩⟩, .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,9),false,(687361/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[6],⟨areaIndex (2,4,5),false,(41001/62500)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,5,9),false,(359297/500000)⟩⟩,
   .regular ⟨.polynomial 20,[7],⟨areaIndex (4,5,9),false,(141349/250000)⟩⟩, .regular ⟨.polynomial 22,[50],⟨areaIndex (3,4,5),false,(150397/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(150397/500000)⟩, ⟨areaIndex (4,5,9),false,(141349/250000)⟩, ⟨areaIndex (2,5,9),false,(359297/500000)⟩,
   ⟨areaIndex (2,4,5),false,(41001/62500)⟩, ⟨areaIndex (2,4,9),false,(687361/1000000)⟩, ⟨areaIndex (1,3,4),false,(33419/50000)⟩,
   ⟨areaIndex (0,1,4),false,(634467/1000000)⟩, ⟨areaIndex (0,3,4),false,(60373/100000)⟩, ⟨areaIndex (4,5,9),true,(140703/500000)⟩,
   ⟨areaIndex (2,5,9),true,(108651/250000)⟩, ⟨areaIndex (2,4,9),true,(21499/62500)⟩, ⟨areaIndex (2,4,5),true,(312639/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 23,[11],⟨areaIndex (2,3,4),false,(687361/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[91, 149, 28, 59, 19, 152, 140],⟨areaIndex (2,7,9),true,(62831/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 148, 163, 57, 167, 18],⟨areaIndex (3,4,8),true,(3779/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 149, 164, 58, 20, 17],⟨areaIndex (4,8,9),true,(991/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[120, 147, 161, 62, 162, 34, 122],⟨areaIndex (5,7,8),true,(9819/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[120, 3, 162, 31, 170, 18, 134],⟨areaIndex (3,4,7),true,(8009/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[121, 4, 163, 32, 170, 57, 44],⟨areaIndex (3,5,7),true,(68229/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[122, 5, 164, 33, 170, 19, 63],⟨areaIndex (3,7,8),true,(16087/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 5, 169, 171, 98, 13],⟨areaIndex (1,3,8),false,(60183/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 6, 170, 172, 166, 134, 34],⟨areaIndex (7,8,9),true,(98753/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[124, 137, 168, 173, 186, 44, 46],⟨areaIndex (1,2,8),true,(11923/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 5, 33, 159, 162, 150, 21],⟨areaIndex (2,7,9),true,(63961/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(63961/500000)⟩, ⟨areaIndex (1,2,8),true,(11923/125000)⟩, ⟨areaIndex (7,8,9),true,(98753/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(60183/100000)⟩, ⟨areaIndex (3,7,8),true,(16087/125000)⟩, ⟨areaIndex (3,5,7),true,(68229/200000)⟩,
   ⟨areaIndex (3,4,7),true,(8009/50000)⟩, ⟨areaIndex (5,7,8),true,(9819/100000)⟩, ⟨areaIndex (4,8,9),true,(991/10000)⟩,
   ⟨areaIndex (3,4,8),true,(3779/40000)⟩, ⟨areaIndex (2,7,9),true,(62831/500000)⟩, ⟨areaIndex (2,3,4),false,(687361/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[124, 5, 76, 160, 46, 63],⟨areaIndex (2,3,7),true,(25351/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 76, 161, 187, 177, 171],⟨areaIndex (0,5,7),true,(32337/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[125, 136, 44, 160, 167, 151, 38],⟨areaIndex (2,7,8),true,(25363/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 152, 2, 51, 67, 30],⟨areaIndex (1,5,7),true,(219879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 153, 3, 5, 59, 162],⟨areaIndex (1,7,8),true,(125459/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 11, 154, 4, 20, 17],⟨areaIndex (4,5,7),false,(20447/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[99, 11, 42, 5, 99],⟨areaIndex (3,5,7),false,(158117/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[23, 44, 7, 156, 195, 68, 67],⟨areaIndex (0,1,7),true,(170223/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 15, 12, 147, 54, 56, 173],⟨areaIndex (1,2,8),true,(3883/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 16, 13, 148, 72, 45],⟨areaIndex (2,5,8),true,(16751/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 17, 142, 144, 151, 60, 147],⟨areaIndex (3,8,9),true,(132397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 141, 19, 145, 72, 197, 71],⟨areaIndex (0,1,8),true,(172143/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(172143/1000000)⟩, ⟨areaIndex (3,8,9),true,(132397/1000000)⟩, ⟨areaIndex (2,5,8),true,(16751/125000)⟩,
   ⟨areaIndex (1,2,8),true,(3883/40000)⟩, ⟨areaIndex (0,1,7),true,(170223/1000000)⟩, ⟨areaIndex (3,5,7),false,(158117/250000)⟩,
   ⟨areaIndex (4,5,7),false,(20447/40000)⟩, ⟨areaIndex (1,7,8),true,(125459/1000000)⟩, ⟨areaIndex (1,5,7),true,(219879/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(25363/250000)⟩, ⟨areaIndex (0,5,7),true,(32337/250000)⟩, ⟨areaIndex (2,3,7),true,(25351/250000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 142, 20, 146, 71, 55, 42],⟨areaIndex (0,2,8),true,(43847/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 143, 21, 147, 70, 11, 182],⟨areaIndex (0,7,8),true,(16867/125000)⟩⟩,
   .regular ⟨.polynomial 24,[9, 21],⟨areaIndex (1,3,5),true,(730499/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 22],⟨areaIndex (2,3,5),true,(176623/250000)⟩⟩,
   .regular ⟨.polynomial 26,[8, 55, 176],⟨areaIndex (0,1,3),true,(416957/1000000)⟩⟩, .regular ⟨.polynomial 27,[5, 190, 175],⟨areaIndex (0,1,4),true,(358143/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[56, 57, 17],⟨areaIndex (0,2,3),true,(96931/250000)⟩⟩, .regular ⟨.polynomial 29,[6, 192, 167],⟨areaIndex (0,2,4),true,(90347/250000)⟩⟩,
   .regular ⟨.polynomial 56,[195, 193, 29],⟨areaIndex (0,3,4),true,(11219/40000)⟩⟩, .regular ⟨.polynomial 31,[194, 7, 153],⟨areaIndex (0,4,7),true,(40117/125000)⟩⟩,
   .regular ⟨.polynomial 57,[195, 54, 30],⟨areaIndex (0,4,9),true,(333177/1000000)⟩⟩, .regular ⟨.polynomial 32,[183, 57, 29],⟨areaIndex (1,3,4),true,(376433/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(376433/1000000)⟩, ⟨areaIndex (0,4,9),true,(333177/1000000)⟩, ⟨areaIndex (0,4,7),true,(40117/125000)⟩,
   ⟨areaIndex (0,3,4),true,(11219/40000)⟩, ⟨areaIndex (0,2,4),true,(90347/250000)⟩, ⟨areaIndex (0,2,3),true,(96931/250000)⟩,
   ⟨areaIndex (0,1,4),true,(358143/1000000)⟩, ⟨areaIndex (0,1,3),true,(416957/1000000)⟩, ⟨areaIndex (2,3,5),true,(176623/250000)⟩,
   ⟨areaIndex (1,3,5),true,(730499/1000000)⟩, ⟨areaIndex (0,7,8),true,(16867/125000)⟩, ⟨areaIndex (0,2,8),true,(43847/250000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 33,[184, 19, 28],⟨areaIndex (1,3,8),true,(69431/200000)⟩⟩, .regular ⟨.polynomial 58,[24, 174, 31],⟨areaIndex (2,3,4),true,(44323/125000)⟩⟩,
   .regular ⟨.polynomial 34,[174, 16, 160],⟨areaIndex (2,4,5),true,(40001/125000)⟩⟩, .regular ⟨.polynomial 35,[176, 27, 64],⟨areaIndex (2,4,9),true,(35127/100000)⟩⟩,
   .regular ⟨.polynomial 36,[64, 28, 61],⟨areaIndex (2,5,9),true,(44189/100000)⟩⟩, .regular ⟨.polynomial 37,[26, 29, 31],⟨areaIndex (2,8,9),true,(328127/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[169, 19, 160],⟨areaIndex (3,5,9),true,(318397/1000000)⟩⟩, .regular ⟨.polynomial 39,[165, 163, 38],⟨areaIndex (4,5,7),true,(28419/100000)⟩⟩,
   .regular ⟨.polynomial 40,[220, 17, 218, 78, 134],⟨areaIndex (1,2,5),true,(53801/500000)⟩⟩, .regular ⟨.polynomial 42,[0, 184, 196, 17, 47],⟨areaIndex (1,2,3),true,(105359/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 39, 194, 18, 158],⟨areaIndex (2,3,7),true,(20531/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 4, 20, 186, 128],⟨areaIndex (1,3,9),true,(111887/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(111887/1000000)⟩, ⟨areaIndex (2,3,7),true,(20531/200000)⟩, ⟨areaIndex (1,2,3),true,(105359/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(53801/500000)⟩, ⟨areaIndex (4,5,7),true,(28419/100000)⟩, ⟨areaIndex (3,5,9),true,(318397/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(328127/1000000)⟩, ⟨areaIndex (2,5,9),true,(44189/100000)⟩, ⟨areaIndex (2,4,9),true,(35127/100000)⟩,
   ⟨areaIndex (2,4,5),true,(40001/125000)⟩, ⟨areaIndex (2,3,4),true,(44323/125000)⟩, ⟨areaIndex (1,3,8),true,(69431/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 59,[15, 194, 209, 12, 54],⟨areaIndex (3,4,8),true,(96289/1000000)⟩⟩, .regular ⟨.polynomial 44,[223, 21, 213, 4, 161],⟨areaIndex (0,2,5),true,(48337/500000)⟩⟩,
   .regular ⟨.polynomial 45,[23, 45, 34, 177, 31],⟨areaIndex (1,5,8),true,(7287/50000)⟩⟩, .regular ⟨.polynomial 3,[23, 169, 10, 178, 133],⟨areaIndex (2,5,8),true,(424/3125)⟩⟩,
   .regular ⟨.polynomial 4,[24, 209, 9, 78, 191, 38, 54],⟨areaIndex (0,3,7),true,(4173/25000)⟩⟩, .regular ⟨.polynomial 47,[21, 201, 190, 24, 19, 7, 58],⟨areaIndex (0,2,7),true,(158891/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[20, 6, 211, 18, 19, 202, 144],⟨areaIndex (4,7,9),true,(70667/500000)⟩⟩, .regular ⟨.polynomial 6,[16, 203, 11, 9, 192, 28, 60],⟨areaIndex (2,5,7),true,(190967/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[13, 209, 15, 204, 195, 40, 137],⟨areaIndex (1,7,9),true,(50251/500000)⟩⟩, .regular ⟨.polynomial 61,[184, 17, 175, 19, 14, 193, 60],⟨areaIndex (3,8,9),true,(72601/500000)⟩⟩,
   .regular ⟨.polynomial 48,[194, 15, 16, 190, 18, 185, 139],⟨areaIndex (4,8,9),true,(102309/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 15, 32, 196, 14, 53, 140],⟨areaIndex (1,4,7),true,(126917/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(126917/1000000)⟩, ⟨areaIndex (4,8,9),true,(102309/1000000)⟩, ⟨areaIndex (3,8,9),true,(72601/500000)⟩,
   ⟨areaIndex (1,7,9),true,(50251/500000)⟩, ⟨areaIndex (2,5,7),true,(190967/1000000)⟩, ⟨areaIndex (4,7,9),true,(70667/500000)⟩,
   ⟨areaIndex (0,2,7),true,(158891/1000000)⟩, ⟨areaIndex (0,3,7),true,(4173/25000)⟩, ⟨areaIndex (2,5,8),true,(424/3125)⟩,
   ⟨areaIndex (1,5,8),true,(7287/50000)⟩, ⟨areaIndex (0,2,5),true,(48337/500000)⟩, ⟨areaIndex (3,4,8),true,(96289/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 8,[33, 217, 224, 3, 234, 185, 150],⟨areaIndex (5,7,9),true,(145111/1000000)⟩⟩, .regular ⟨.polynomial 9,[30, 179, 225, 19, 11, 3, 142],⟨areaIndex (0,8,9),true,(78083/500000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 9, 210],⟨areaIndex (0,1,3),true,(430143/1000000)⟩⟩, .regular ⟨.polynomial 62,[43, 220, 6],⟨areaIndex (0,1,9),true,(14549/40000)⟩⟩,
   .regular ⟨.polynomial 50,[10, 221, 52],⟨areaIndex (0,2,9),true,(379813/1000000)⟩⟩, .regular ⟨.polynomial 63,[228, 226, 16],⟨areaIndex (0,3,4),true,(282289/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[227, 4, 7],⟨areaIndex (0,4,9),true,(14059/40000)⟩⟩, .regular ⟨.polynomial 12,[215, 7, 61],⟨areaIndex (1,3,4),true,(380097/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[214, 17, 190],⟨areaIndex (1,4,5),true,(16587/50000)⟩⟩, .regular ⟨.polynomial 51,[9, 12, 14],⟨areaIndex (1,4,9),true,(368753/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 207, 64],⟨areaIndex (2,3,4),true,(71167/200000)⟩⟩, .regular ⟨.polynomial 53,[24, 56, 63],⟨areaIndex (2,3,8),true,(332803/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(332803/1000000)⟩, ⟨areaIndex (2,3,4),true,(71167/200000)⟩, ⟨areaIndex (1,4,9),true,(368753/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(16587/50000)⟩, ⟨areaIndex (1,3,4),true,(380097/1000000)⟩, ⟨areaIndex (0,4,9),true,(14059/40000)⟩,
   ⟨areaIndex (0,3,4),true,(282289/1000000)⟩, ⟨areaIndex (0,2,9),true,(379813/1000000)⟩, ⟨areaIndex (0,1,9),true,(14549/40000)⟩,
   ⟨areaIndex (0,1,3),true,(430143/1000000)⟩, ⟨areaIndex (0,8,9),true,(78083/500000)⟩, ⟨areaIndex (5,7,9),true,(145111/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 14,[208, 20, 194],⟨areaIndex (2,4,5),true,(4021/12500)⟩⟩, .regular ⟨.polynomial 15,[210, 61, 18],⟨areaIndex (2,4,9),true,(22641/62500)⟩⟩,
   .regular ⟨.polynomial 16,[18, 62, 13],⟨areaIndex (2,5,9),true,(58/125)⟩⟩, .regular ⟨.polynomial 64,[202, 17, 193],⟨areaIndex (3,5,9),true,(165601/500000)⟩⟩,
   .regular ⟨.polynomial 54,[198, 17, 194],⟨areaIndex (4,5,9),true,(288309/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (0,1,3),false,(717711/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (0,3,4),false,(569857/1000000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,4),false,(619903/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[50],⟨areaIndex (1,3,4),false,(641857/1000000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,9),false,(8479/12500)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(39859/62500)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,5,9),false,(711691/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(711691/1000000)⟩, ⟨areaIndex (2,4,5),false,(39859/62500)⟩, ⟨areaIndex (2,4,9),false,(8479/12500)⟩,
   ⟨areaIndex (1,3,4),false,(641857/1000000)⟩, ⟨areaIndex (0,1,4),false,(619903/1000000)⟩, ⟨areaIndex (0,3,4),false,(569857/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(717711/1000000)⟩, ⟨areaIndex (4,5,9),true,(288309/1000000)⟩, ⟨areaIndex (3,5,9),true,(165601/500000)⟩,
   ⟨areaIndex (2,5,9),true,(58/125)⟩, ⟨areaIndex (2,4,9),true,(22641/62500)⟩, ⟨areaIndex (2,4,5),true,(4021/12500)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[9],⟨areaIndex (4,5,9),false,(67/125)⟩⟩, .regular ⟨.polynomial 23,[12],⟨areaIndex (2,3,4),false,(8479/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[8, 234, 33, 66, 21, 237, 225],⟨areaIndex (2,7,9),true,(32541/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[7, 233, 248, 63, 21, 19],⟨areaIndex (3,4,8),true,(99373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[8, 234, 249, 64, 21, 18],⟨areaIndex (4,8,9),true,(108051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[205, 32, 246, 69, 247, 38, 207],⟨areaIndex (5,7,8),true,(49799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[205, 3, 247, 36, 24, 19, 219],⟨areaIndex (3,4,7),true,(163723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[206, 4, 248, 37, 255, 63, 15],⟨areaIndex (3,5,7),true,(174119/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[207, 5, 249, 38, 255, 20, 34],⟨areaIndex (3,7,8),true,(68543/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[14, 5, 254, 256, 15, 12],⟨areaIndex (1,3,8),false,(588203/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[15, 6, 255, 257, 251, 219, 39],⟨areaIndex (7,8,9),true,(12611/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[14, 4, 35, 243, 15, 16],⟨areaIndex (0,4,7),false,(520189/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(520189/1000000)⟩, ⟨areaIndex (7,8,9),true,(12611/125000)⟩, ⟨areaIndex (1,3,8),false,(588203/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(68543/500000)⟩, ⟨areaIndex (3,5,7),true,(174119/500000)⟩, ⟨areaIndex (3,4,7),true,(163723/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(49799/500000)⟩, ⟨areaIndex (4,8,9),true,(108051/1000000)⟩, ⟨areaIndex (3,4,8),true,(99373/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(32541/250000)⟩, ⟨areaIndex (2,3,4),false,(8479/12500)⟩, ⟨areaIndex (4,5,9),false,(67/125)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 5, 36, 244, 247, 235, 22],⟨areaIndex (2,7,9),true,(132013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[209, 5, 81, 245, 51, 69],⟨areaIndex (2,3,7),true,(10341/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 81, 246, 272, 262, 256],⟨areaIndex (0,5,7),true,(2073/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[210, 221, 48, 245, 252, 236, 43],⟨areaIndex (2,7,8),true,(51667/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 237, 2, 55, 73, 31],⟨areaIndex (1,5,7),true,(227173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 238, 3, 80, 64, 247],⟨areaIndex (1,7,8),true,(128829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[183, 10, 46, 4, 183],⟨areaIndex (3,5,7),false,(612623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[21, 48, 6, 240, 279, 73, 39],⟨areaIndex (0,1,7),true,(90859/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 14, 11, 231, 58, 59, 257],⟨areaIndex (1,2,8),true,(24569/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 15, 12, 232, 77, 49],⟨areaIndex (2,5,8),true,(17981/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 224, 17, 228, 76, 280, 42],⟨areaIndex (0,1,8),true,(185977/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 225, 18, 229, 75, 57, 42],⟨areaIndex (0,2,8),true,(19173/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(19173/100000)⟩, ⟨areaIndex (0,1,8),true,(185977/1000000)⟩, ⟨areaIndex (2,5,8),true,(17981/125000)⟩,
   ⟨areaIndex (1,2,8),true,(24569/250000)⟩, ⟨areaIndex (0,1,7),true,(90859/500000)⟩, ⟨areaIndex (3,5,7),false,(612623/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(128829/1000000)⟩, ⟨areaIndex (1,5,7),true,(227173/1000000)⟩, ⟨areaIndex (2,7,8),true,(51667/500000)⟩,
   ⟨areaIndex (0,5,7),true,(2073/15625)⟩, ⟨areaIndex (2,3,7),true,(10341/100000)⟩, ⟨areaIndex (2,7,9),true,(132013/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 226, 19, 230, 74, 9, 265],⟨areaIndex (0,7,8),true,(28109/200000)⟩⟩, .regular ⟨.polynomial 24,[7, 19],⟨areaIndex (1,3,5),true,(735277/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[10, 20],⟨areaIndex (2,3,5),true,(354891/500000)⟩⟩, .regular ⟨.polynomial 26,[7, 58, 259],⟨areaIndex (0,1,3),true,(220819/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 273, 258],⟨areaIndex (0,1,4),true,(371977/1000000)⟩⟩, .regular ⟨.polynomial 55,[59, 60, 15],⟨areaIndex (0,2,3),true,(429221/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 275, 250],⟨areaIndex (0,2,4),true,(37773/100000)⟩⟩, .regular ⟨.polynomial 56,[278, 276, 27],⟨areaIndex (0,3,4),true,(285373/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[277, 7, 236],⟨areaIndex (0,4,7),true,(65309/200000)⟩⟩, .regular ⟨.polynomial 57,[278, 55, 28],⟨areaIndex (0,4,9),true,(357217/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[266, 58, 27],⟨areaIndex (1,3,4),true,(9591/25000)⟩⟩, .regular ⟨.polynomial 33,[267, 17, 26],⟨areaIndex (1,3,8),true,(71783/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(71783/200000)⟩, ⟨areaIndex (1,3,4),true,(9591/25000)⟩, ⟨areaIndex (0,4,9),true,(357217/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(65309/200000)⟩, ⟨areaIndex (0,3,4),true,(285373/1000000)⟩, ⟨areaIndex (0,2,4),true,(37773/100000)⟩,
   ⟨areaIndex (0,2,3),true,(429221/1000000)⟩, ⟨areaIndex (0,1,4),true,(371977/1000000)⟩, ⟨areaIndex (0,1,3),true,(220819/500000)⟩,
   ⟨areaIndex (2,3,5),true,(354891/500000)⟩, ⟨areaIndex (1,3,5),true,(735277/1000000)⟩, ⟨areaIndex (0,7,8),true,(28109/200000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 58,[22, 257, 29],⟨areaIndex (2,3,4),true,(360133/1000000)⟩⟩, .regular ⟨.polynomial 34,[257, 15, 243],⟨areaIndex (2,4,5),true,(41231/125000)⟩⟩,
   .regular ⟨.polynomial 35,[259, 25, 67],⟨areaIndex (2,4,9),true,(366347/1000000)⟩⟩, .regular ⟨.polynomial 36,[67, 26, 62],⟨areaIndex (2,5,9),true,(468091/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[24, 27, 29],⟨areaIndex (2,8,9),true,(67247/200000)⟩⟩, .regular ⟨.polynomial 39,[247, 245, 35],⟨areaIndex (4,5,7),true,(142799/500000)⟩⟩,
   .regular ⟨.polynomial 40,[302, 16, 300, 80, 48],⟨areaIndex (1,2,5),true,(1702/15625)⟩⟩, .regular ⟨.polynomial 42,[0, 266, 278, 16, 43],⟨areaIndex (1,2,3),true,(13373/125000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 36, 276, 17, 240],⟨areaIndex (2,3,7),true,(10429/100000)⟩⟩, .regular ⟨.polynomial 1,[1, 53, 19, 268, 210],⟨areaIndex (1,3,9),true,(57229/500000)⟩⟩,
   .regular ⟨.polynomial 59,[14, 276, 291, 11, 50],⟨areaIndex (3,4,8),true,(100367/1000000)⟩⟩, .regular ⟨.polynomial 65,[292, 61, 13, 277, 51],⟨areaIndex (4,8,9),true,(6807/62500)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(6807/62500)⟩, ⟨areaIndex (3,4,8),true,(100367/1000000)⟩, ⟨areaIndex (1,3,9),true,(57229/500000)⟩,
   ⟨areaIndex (2,3,7),true,(10429/100000)⟩, ⟨areaIndex (1,2,3),true,(13373/125000)⟩, ⟨areaIndex (1,2,5),true,(1702/15625)⟩,
   ⟨areaIndex (4,5,7),true,(142799/500000)⟩, ⟨areaIndex (2,8,9),true,(67247/200000)⟩, ⟨areaIndex (2,5,9),true,(468091/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(366347/1000000)⟩, ⟨areaIndex (2,4,5),true,(41231/125000)⟩, ⟨areaIndex (2,3,4),true,(360133/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 44,[306, 21, 296, 5, 244],⟨areaIndex (0,2,5),true,(97357/1000000)⟩⟩, .regular ⟨.polynomial 45,[23, 43, 32, 260, 30],⟨areaIndex (1,5,8),true,(19253/125000)⟩⟩,
   .regular ⟨.polynomial 66,[23, 44, 78, 261, 31],⟨areaIndex (2,5,8),true,(144383/1000000)⟩⟩, .regular ⟨.polynomial 4,[24, 292, 59, 81, 274, 36, 51],⟨areaIndex (0,3,7),true,(184031/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[21, 284, 273, 24, 19, 8, 55],⟨areaIndex (0,2,7),true,(43287/250000)⟩⟩, .regular ⟨.polynomial 5,[20, 7, 294, 18, 19, 285, 59],⟨areaIndex (4,7,9),true,(5923/40000)⟩⟩,
   .regular ⟨.polynomial 6,[16, 286, 12, 10, 275, 28, 57],⟨areaIndex (2,5,7),true,(201931/1000000)⟩⟩, .regular ⟨.polynomial 60,[63, 292, 15, 287, 278, 38, 220],⟨areaIndex (1,7,9),true,(105249/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[267, 17, 258, 19, 64, 276, 57],⟨areaIndex (3,8,9),true,(77119/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 15, 31, 278, 14, 50, 222],⟨areaIndex (1,4,7),true,(64371/500000)⟩⟩,
   .regular ⟨.polynomial 8,[32, 299, 306, 2, 316, 267, 64],⟨areaIndex (5,7,9),true,(148241/1000000)⟩⟩, .regular ⟨.polynomial 9,[29, 261, 307, 18, 10, 2, 224],⟨areaIndex (0,8,9),true,(81997/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(81997/500000)⟩, ⟨areaIndex (5,7,9),true,(148241/1000000)⟩, ⟨areaIndex (1,4,7),true,(64371/500000)⟩,
   ⟨areaIndex (3,8,9),true,(77119/500000)⟩, ⟨areaIndex (1,7,9),true,(105249/1000000)⟩, ⟨areaIndex (2,5,7),true,(201931/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(5923/40000)⟩, ⟨areaIndex (0,2,7),true,(43287/250000)⟩, ⟨areaIndex (0,3,7),true,(184031/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(144383/1000000)⟩, ⟨areaIndex (1,5,8),true,(19253/125000)⟩, ⟨areaIndex (0,2,5),true,(97357/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 10,[40, 8, 292],⟨areaIndex (0,1,3),true,(458749/1000000)⟩⟩, .regular ⟨.polynomial 62,[41, 302, 5],⟨areaIndex (0,1,9),true,(379967/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 303, 49],⟨areaIndex (0,2,9),true,(398161/1000000)⟩⟩, .regular ⟨.polynomial 63,[310, 308, 16],⟨areaIndex (0,3,4),true,(286367/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[309, 4, 16],⟨areaIndex (0,4,9),true,(182953/500000)⟩⟩, .regular ⟨.polynomial 12,[297, 7, 58],⟨areaIndex (1,3,4),true,(77093/200000)⟩⟩,
   .regular ⟨.polynomial 13,[296, 16, 272],⟨areaIndex (1,4,5),true,(42503/125000)⟩⟩, .regular ⟨.polynomial 51,[9, 11, 13],⟨areaIndex (1,4,9),true,(191033/500000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 289, 61],⟨areaIndex (2,3,4),true,(361013/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 53, 60],⟨areaIndex (2,3,8),true,(34471/100000)⟩⟩,
   .regular ⟨.polynomial 14,[290, 19, 276],⟨areaIndex (2,4,5),true,(330383/1000000)⟩⟩, .regular ⟨.polynomial 15,[292, 58, 17],⟨areaIndex (2,4,9),true,(11659/31250)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(11659/31250)⟩, ⟨areaIndex (2,4,5),true,(330383/1000000)⟩, ⟨areaIndex (2,3,8),true,(34471/100000)⟩,
   ⟨areaIndex (2,3,4),true,(361013/1000000)⟩, ⟨areaIndex (1,4,9),true,(191033/500000)⟩, ⟨areaIndex (1,4,5),true,(42503/125000)⟩,
   ⟨areaIndex (1,3,4),true,(77093/200000)⟩, ⟨areaIndex (0,4,9),true,(182953/500000)⟩, ⟨areaIndex (0,3,4),true,(286367/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(398161/1000000)⟩, ⟨areaIndex (0,1,9),true,(379967/1000000)⟩, ⟨areaIndex (0,1,3),true,(458749/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 16,[17, 59, 13],⟨areaIndex (2,5,9),true,(96437/200000)⟩⟩, .regular ⟨.polynomial 64,[284, 16, 275],⟨areaIndex (3,5,9),true,(170119/500000)⟩⟩,
   .regular ⟨.polynomial 54,[280, 26, 276],⟨areaIndex (4,5,9),true,(4608/15625)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (0,1,3),false,(713633/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (0,3,4),false,(541251/1000000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,4),false,(122907/200000)⟩⟩,
   .regular ⟨.polynomial 18,[49],⟨areaIndex (1,3,4),false,(628023/1000000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,9),false,(669617/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(19591/31250)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,5,9),false,(11017/15625)⟩⟩,
   .regular ⟨.polynomial 20,[9],⟨areaIndex (4,5,9),false,(103563/200000)⟩⟩, .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [54, 71] ⟨areaIndex (0,1,7),true,(182829/1000000)⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(182829/1000000)⟩, ⟨areaIndex (4,5,9),false,(103563/200000)⟩, ⟨areaIndex (2,5,9),false,(11017/15625)⟩,
   ⟨areaIndex (2,4,5),false,(19591/31250)⟩, ⟨areaIndex (2,4,9),false,(669617/1000000)⟩, ⟨areaIndex (1,3,4),false,(628023/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(122907/200000)⟩, ⟨areaIndex (0,3,4),false,(541251/1000000)⟩, ⟨areaIndex (0,1,3),false,(713633/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(4608/15625)⟩, ⟨areaIndex (3,5,9),true,(170119/500000)⟩, ⟨areaIndex (2,5,9),true,(96437/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [51, 6] ⟨areaIndex (1,4,7),true,(130383/1000000)⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,3,4),false,(669617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 318, 34, 2, 23, 321, 309],⟨areaIndex (2,7,9),true,(4149/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 317, 332, 64, 34, 324, 308],⟨areaIndex (2,7,8),true,(105129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 318, 333, 65, 24, 22],⟨areaIndex (3,4,8),true,(10167/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 319, 334, 66, 24, 21],⟨areaIndex (4,8,9),true,(113193/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[290, 34, 331, 6, 332, 40, 292],⟨areaIndex (5,7,8),true,(50317/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[290, 4, 332, 38, 27, 22, 304],⟨areaIndex (3,4,7),true,(41477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[291, 5, 333, 39, 340, 65, 18],⟨areaIndex (3,5,7),true,(70401/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[292, 6, 334, 40, 340, 23, 36],⟨areaIndex (3,7,8),true,(142009/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[17, 5, 339, 341, 18, 15],⟨areaIndex (1,3,8),false,(36019/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 6, 340, 342, 336, 304, 41],⟨areaIndex (7,8,9),true,(102463/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(102463/1000000)⟩, ⟨areaIndex (1,3,8),false,(36019/62500)⟩, ⟨areaIndex (3,7,8),true,(142009/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(70401/200000)⟩, ⟨areaIndex (3,4,7),true,(41477/250000)⟩, ⟨areaIndex (5,7,8),true,(50317/500000)⟩,
   ⟨areaIndex (4,8,9),true,(113193/1000000)⟩, ⟨areaIndex (3,4,8),true,(10167/100000)⟩, ⟨areaIndex (2,7,8),true,(105129/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(4149/31250)⟩, ⟨areaIndex (2,3,4),false,(669617/1000000)⟩, ⟨areaIndex (1,4,7),true,(130383/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[17, 4, 11, 328, 18, 19],⟨areaIndex (0,4,7),false,(254159/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 5, 12, 329, 332, 320, 25],⟨areaIndex (2,7,9),true,(33619/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[294, 5, 81, 330, 54, 71],⟨areaIndex (2,3,7),true,(104697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 81, 331, 357, 347, 341],⟨areaIndex (0,5,7),true,(134579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 8, 321, 1, 57, 74, 33],⟨areaIndex (1,5,7),true,(232051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 9, 322, 2, 80, 65, 331],⟨areaIndex (1,7,8),true,(65619/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[267, 9, 47, 3, 267],⟨areaIndex (3,5,7),false,(150093/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[23, 49, 5, 324, 363, 74, 41],⟨areaIndex (0,1,7),true,(188881/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 13, 10, 315, 60, 61, 341],⟨areaIndex (1,2,8),true,(99111/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 14, 11, 316, 78, 50],⟨areaIndex (2,5,8),true,(150253/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 308, 16, 312, 77, 364, 44],⟨areaIndex (0,1,8),true,(48661/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 309, 17, 313, 76, 58, 44],⟨areaIndex (0,2,8),true,(25217/125000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(25217/125000)⟩, ⟨areaIndex (0,1,8),true,(48661/250000)⟩, ⟨areaIndex (2,5,8),true,(150253/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99111/1000000)⟩, ⟨areaIndex (0,1,7),true,(188881/1000000)⟩, ⟨areaIndex (3,5,7),false,(150093/250000)⟩,
   ⟨areaIndex (1,7,8),true,(65619/500000)⟩, ⟨areaIndex (1,5,7),true,(232051/1000000)⟩, ⟨areaIndex (0,5,7),true,(134579/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(104697/1000000)⟩, ⟨areaIndex (2,7,9),true,(33619/250000)⟩, ⟨areaIndex (0,4,7),false,(254159/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 310, 18, 314, 75, 8, 349],⟨areaIndex (0,7,8),true,(144033/1000000)⟩⟩, .regular ⟨.polynomial 24,[7, 18],⟨areaIndex (1,3,5),true,(369361/500000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 19],⟨areaIndex (2,3,5),true,(712613/1000000)⟩⟩, .regular ⟨.polynomial 26,[7, 59, 343],⟨areaIndex (0,1,3),true,(58239/125000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 357, 342],⟨areaIndex (0,1,4),true,(95161/250000)⟩⟩, .regular ⟨.polynomial 55,[60, 61, 14],⟨areaIndex (0,2,3),true,(115469/250000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 359, 334],⟨areaIndex (0,2,4),true,(48467/125000)⟩⟩, .regular ⟨.polynomial 56,[362, 360, 26],⟨areaIndex (0,3,4),true,(28767/100000)⟩⟩,
   .regular ⟨.polynomial 31,[361, 7, 320],⟨areaIndex (0,4,7),true,(330033/1000000)⟩⟩, .regular ⟨.polynomial 57,[362, 57, 27],⟨areaIndex (0,4,9),true,(370187/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[350, 33, 26],⟨areaIndex (1,3,4),true,(389291/1000000)⟩⟩, .regular ⟨.polynomial 33,[351, 17, 25],⟨areaIndex (1,3,8),true,(366247/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(366247/1000000)⟩, ⟨areaIndex (1,3,4),true,(389291/1000000)⟩, ⟨areaIndex (0,4,9),true,(370187/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(330033/1000000)⟩, ⟨areaIndex (0,3,4),true,(28767/100000)⟩, ⟨areaIndex (0,2,4),true,(48467/125000)⟩,
   ⟨areaIndex (0,2,3),true,(115469/250000)⟩, ⟨areaIndex (0,1,4),true,(95161/250000)⟩, ⟨areaIndex (0,1,3),true,(58239/125000)⟩,
   ⟨areaIndex (2,3,5),true,(712613/1000000)⟩, ⟨areaIndex (1,3,5),true,(369361/500000)⟩, ⟨areaIndex (0,7,8),true,(144033/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 69,[35, 64, 66],⟨areaIndex (1,4,9),true,(383707/1000000)⟩⟩, .regular ⟨.polynomial 58,[22, 342, 29],⟨areaIndex (2,3,4),true,(72721/200000)⟩⟩,
   .regular ⟨.polynomial 34,[342, 16, 328],⟨areaIndex (2,4,5),true,(336253/1000000)⟩⟩, .regular ⟨.polynomial 35,[344, 25, 69],⟨areaIndex (2,4,9),true,(375551/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[69, 26, 65],⟨areaIndex (2,5,9),true,(60581/125000)⟩⟩, .regular ⟨.polynomial 37,[37, 27, 29],⟨areaIndex (2,8,9),true,(85517/250000)⟩⟩,
   .regular ⟨.polynomial 39,[332, 330, 35],⟨areaIndex (4,5,7),true,(143317/500000)⟩⟩, .regular ⟨.polynomial 70,[333, 37, 329],⟨areaIndex (4,5,9),true,(299193/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[388, 18, 386, 84, 52],⟨areaIndex (1,2,5),true,(110211/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 352, 364, 18, 47],⟨areaIndex (1,2,3),true,(108529/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 37, 362, 19, 326],⟨areaIndex (2,3,7),true,(13189/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 57, 21, 354, 296],⟨areaIndex (1,3,9),true,(116457/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(116457/1000000)⟩, ⟨areaIndex (2,3,7),true,(13189/125000)⟩, ⟨areaIndex (1,2,3),true,(108529/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(110211/1000000)⟩, ⟨areaIndex (4,5,9),true,(299193/1000000)⟩, ⟨areaIndex (4,5,7),true,(143317/500000)⟩,
   ⟨areaIndex (2,8,9),true,(85517/250000)⟩, ⟨areaIndex (2,5,9),true,(60581/125000)⟩, ⟨areaIndex (2,4,9),true,(375551/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(336253/1000000)⟩, ⟨areaIndex (2,3,4),true,(72721/200000)⟩, ⟨areaIndex (1,4,9),true,(383707/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 59,[16, 362, 377, 13, 54],⟨areaIndex (3,4,8),true,(102447/1000000)⟩⟩, .regular ⟨.polynomial 65,[378, 12, 15, 363, 55],⟨areaIndex (4,8,9),true,(114089/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[392, 23, 382, 5, 330],⟨areaIndex (0,2,5),true,(19597/200000)⟩⟩, .regular ⟨.polynomial 45,[25, 44, 34, 346, 32],⟨areaIndex (1,5,8),true,(159769/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[25, 45, 81, 347, 33],⟨areaIndex (2,5,8),true,(150727/1000000)⟩⟩, .regular ⟨.polynomial 4,[26, 378, 63, 84, 360, 37, 55],⟨areaIndex (0,3,7),true,(39059/200000)⟩⟩,
   .regular ⟨.polynomial 47,[23, 370, 359, 26, 21, 8, 59],⟨areaIndex (0,2,7),true,(45861/250000)⟩⟩, .regular ⟨.polynomial 5,[22, 7, 380, 20, 21, 371, 63],⟨areaIndex (4,7,9),true,(2388/15625)⟩⟩,
   .regular ⟨.polynomial 6,[17, 372, 13, 10, 361, 30, 61],⟨areaIndex (2,5,7),true,(208719/1000000)⟩⟩, .regular ⟨.polynomial 60,[67, 378, 16, 373, 364, 40, 306],⟨areaIndex (1,7,9),true,(108373/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[353, 18, 344, 20, 68, 362, 61],⟨areaIndex (3,8,9),true,(160123/1000000)⟩⟩, .regular ⟨.polynomial 71,[21, 84, 364, 69, 12, 15, 61],⟨areaIndex (3,4,7),true,(33219/200000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(33219/200000)⟩, ⟨areaIndex (3,8,9),true,(160123/1000000)⟩, ⟨areaIndex (1,7,9),true,(108373/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(208719/1000000)⟩, ⟨areaIndex (4,7,9),true,(2388/15625)⟩, ⟨areaIndex (0,2,7),true,(45861/250000)⟩,
   ⟨areaIndex (0,3,7),true,(39059/200000)⟩, ⟨areaIndex (2,5,8),true,(150727/1000000)⟩, ⟨areaIndex (1,5,8),true,(159769/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(19597/200000)⟩, ⟨areaIndex (4,8,9),true,(114089/1000000)⟩, ⟨areaIndex (3,4,8),true,(102447/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[34, 385, 392, 2, 402, 353, 68],⟨areaIndex (5,7,9),true,(75379/500000)⟩⟩, .regular ⟨.polynomial 9,[31, 347, 393, 19, 10, 2, 310],⟨areaIndex (0,8,9),true,(169879/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[42, 8, 378],⟨areaIndex (0,1,3),true,(59647/125000)⟩⟩, .regular ⟨.polynomial 62,[43, 388, 5],⟨areaIndex (0,1,9),true,(195127/500000)⟩⟩,
   .regular ⟨.polynomial 50,[9, 389, 50],⟨areaIndex (0,2,9),true,(10273/25000)⟩⟩, .regular ⟨.polynomial 63,[396, 394, 16],⟨areaIndex (0,3,4),true,(288447/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[395, 4, 16],⟨areaIndex (0,4,9),true,(47121/125000)⟩⟩, .regular ⟨.polynomial 12,[383, 66, 7],⟨areaIndex (1,3,4),true,(194739/500000)⟩⟩,
   .regular ⟨.polynomial 13,[382, 16, 358],⟨areaIndex (1,4,5),true,(345769/1000000)⟩⟩, .regular ⟨.polynomial 51,[68, 11, 13],⟨areaIndex (1,4,9),true,(97897/250000)⟩⟩,
   .regular ⟨.polynomial 52,[23, 375, 10],⟨areaIndex (2,3,4),true,(364607/1000000)⟩⟩, .regular ⟨.polynomial 53,[24, 67, 61],⟨areaIndex (2,3,8),true,(7053/20000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(7053/20000)⟩, ⟨areaIndex (2,3,4),true,(364607/1000000)⟩, ⟨areaIndex (1,4,9),true,(97897/250000)⟩,
   ⟨areaIndex (1,4,5),true,(345769/1000000)⟩, ⟨areaIndex (1,3,4),true,(194739/500000)⟩, ⟨areaIndex (0,4,9),true,(47121/125000)⟩,
   ⟨areaIndex (0,3,4),true,(288447/1000000)⟩, ⟨areaIndex (0,2,9),true,(10273/25000)⟩, ⟨areaIndex (0,1,9),true,(195127/500000)⟩,
   ⟨areaIndex (0,1,3),true,(59647/125000)⟩, ⟨areaIndex (0,8,9),true,(169879/1000000)⟩, ⟨areaIndex (5,7,9),true,(75379/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 14,[376, 19, 362],⟨areaIndex (2,4,5),true,(336727/1000000)⟩⟩, .regular ⟨.polynomial 15,[378, 59, 17],⟨areaIndex (2,4,9),true,(95077/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 60, 13],⟨areaIndex (2,5,9),true,(493953/1000000)⟩⟩, .regular ⟨.polynomial 64,[370, 16, 361],⟨areaIndex (3,5,9),true,(346123/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[366, 26, 362],⟨areaIndex (4,5,9),true,(300089/1000000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (0,1,3),false,(711553/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[15],⟨areaIndex (0,3,4),false,(65353/125000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,4),false,(305261/500000)⟩⟩,
   .regular ⟨.polynomial 18,[51],⟨areaIndex (1,3,4),false,(154839/250000)⟩⟩, .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,9),false,(663273/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[8],⟨areaIndex (2,4,5),false,(154923/250000)⟩⟩, .regular ⟨.polynomial 20,[6],⟨areaIndex (2,5,9),false,(699911/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(699911/1000000)⟩, ⟨areaIndex (2,4,5),false,(154923/250000)⟩, ⟨areaIndex (2,4,9),false,(663273/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(154839/250000)⟩, ⟨areaIndex (0,1,4),false,(305261/500000)⟩, ⟨areaIndex (0,3,4),false,(65353/125000)⟩,
   ⟨areaIndex (0,1,3),false,(711553/1000000)⟩, ⟨areaIndex (4,5,9),true,(300089/1000000)⟩, ⟨areaIndex (3,5,9),true,(346123/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(493953/1000000)⟩, ⟨areaIndex (2,4,9),true,(95077/250000)⟩, ⟨areaIndex (2,4,5),true,(336727/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 20,[9],⟨areaIndex (4,5,9),false,(506047/1000000)⟩⟩, .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [56, 72] ⟨areaIndex (0,1,7),true,(38301/200000)⟩,
   .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [53, 6] ⟨areaIndex (1,4,7),true,(13307/100000)⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (2,3,4),false,(663273/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 404, 34, 2, 10],⟨areaIndex (0,1,7),false,(211629/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 405, 35, 3, 24, 408, 396],⟨areaIndex (2,7,9),true,(16819/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 404, 419, 67, 35, 411, 395],⟨areaIndex (2,7,8),true,(106777/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[11, 405, 420, 68, 25, 23],⟨areaIndex (3,4,8),true,(103267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[12, 406, 421, 69, 25, 22],⟨areaIndex (4,8,9),true,(117073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[377, 35, 418, 7, 419, 41, 379],⟨areaIndex (5,7,8),true,(101353/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[377, 4, 419, 39, 28, 23, 391],⟨areaIndex (3,4,7),true,(167289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[378, 5, 420, 40, 427, 68, 19],⟨areaIndex (3,5,7),true,(354849/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(354849/1000000)⟩, ⟨areaIndex (3,4,7),true,(167289/1000000)⟩, ⟨areaIndex (5,7,8),true,(101353/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(117073/1000000)⟩, ⟨areaIndex (3,4,8),true,(103267/1000000)⟩, ⟨areaIndex (2,7,8),true,(106777/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(16819/125000)⟩, ⟨areaIndex (0,1,7),false,(211629/500000)⟩, ⟨areaIndex (2,3,4),false,(663273/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(13307/100000)⟩, ⟨areaIndex (0,1,7),true,(38301/200000)⟩, ⟨areaIndex (4,5,9),false,(506047/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[379, 6, 421, 41, 427, 24, 37],⟨areaIndex (3,7,8),true,(145537/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[18, 5, 426, 428, 19, 16],⟨areaIndex (1,3,8),false,(284291/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[19, 6, 427, 429, 423, 391, 42],⟨areaIndex (7,8,9),true,(51821/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[18, 4, 12, 415, 19, 20],⟨areaIndex (0,4,7),false,(500007/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[19, 5, 13, 416, 419, 407, 26],⟨areaIndex (2,7,9),true,(136141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[381, 5, 84, 417, 55, 74],⟨areaIndex (2,3,7),true,(3307/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 84, 418, 444, 434, 428],⟨areaIndex (0,5,7),true,(135931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 8, 408, 1, 58, 77, 34],⟨areaIndex (1,5,7),true,(235919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 9, 409, 2, 83, 68, 418],⟨areaIndex (1,7,8),true,(66427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[354, 9, 48, 3, 354],⟨areaIndex (3,5,7),false,(592457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 50, 5, 411, 450, 77, 42],⟨areaIndex (0,1,7),true,(193719/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 13, 10, 402, 80, 50],⟨areaIndex (2,5,8),true,(154671/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(154671/1000000)⟩, ⟨areaIndex (0,1,7),true,(193719/1000000)⟩, ⟨areaIndex (3,5,7),false,(592457/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(66427/500000)⟩, ⟨areaIndex (1,5,7),true,(235919/1000000)⟩, ⟨areaIndex (0,5,7),true,(135931/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(3307/31250)⟩, ⟨areaIndex (2,7,9),true,(136141/1000000)⟩, ⟨areaIndex (0,4,7),false,(500007/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(51821/500000)⟩, ⟨areaIndex (1,3,8),false,(284291/500000)⟩, ⟨areaIndex (3,7,8),true,(145537/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 394, 15, 398, 79, 450, 44],⟨areaIndex (0,1,8),true,(200491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 395, 16, 399, 78, 58, 44],⟨areaIndex (0,2,8),true,(41749/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 396, 17, 400, 77, 7, 435],⟨areaIndex (0,7,8),true,(146493/1000000)⟩⟩, .regular ⟨.polynomial 24,[6, 17],⟨areaIndex (1,3,5),true,(741057/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[21, 18],⟨areaIndex (2,3,5),true,(35749/50000)⟩⟩, .regular ⟨.polynomial 26,[6, 59, 429],⟨areaIndex (0,1,3),true,(241007/500000)⟩⟩,
   .regular ⟨.polynomial 27,[5, 443, 428],⟨areaIndex (0,1,4),true,(386491/1000000)⟩⟩, .regular ⟨.polynomial 55,[60, 61, 13],⟨areaIndex (0,2,3),true,(484563/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 445, 420],⟨areaIndex (0,2,4),true,(78949/200000)⟩⟩, .regular ⟨.polynomial 56,[448, 446, 25],⟨areaIndex (0,3,4),true,(289267/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[447, 7, 406],⟨areaIndex (0,4,7),true,(332493/1000000)⟩⟩, .regular ⟨.polynomial 57,[448, 57, 26],⟨areaIndex (0,4,9),true,(23747/62500)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(23747/62500)⟩, ⟨areaIndex (0,4,7),true,(332493/1000000)⟩, ⟨areaIndex (0,3,4),true,(289267/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(78949/200000)⟩, ⟨areaIndex (0,2,3),true,(484563/1000000)⟩, ⟨areaIndex (0,1,4),true,(386491/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(241007/500000)⟩, ⟨areaIndex (2,3,5),true,(35749/50000)⟩, ⟨areaIndex (1,3,5),true,(741057/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(146493/1000000)⟩, ⟨areaIndex (0,2,8),true,(41749/200000)⟩, ⟨areaIndex (0,1,8),true,(200491/1000000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 32,[436, 33, 25],⟨areaIndex (1,3,4),true,(393359/1000000)⟩⟩, .regular ⟨.polynomial 33,[437, 16, 24],⟨areaIndex (1,3,8),true,(371391/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[35, 64, 66],⟨areaIndex (1,4,9),true,(15771/40000)⟩⟩, .regular ⟨.polynomial 58,[21, 428, 28],⟨areaIndex (2,3,4),true,(366113/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[428, 16, 414],⟨areaIndex (2,4,5),true,(340671/1000000)⟩⟩, .regular ⟨.polynomial 35,[430, 24, 69],⟨areaIndex (2,4,9),true,(381973/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[69, 25, 65],⟨areaIndex (2,5,9),true,(247809/500000)⟩⟩, .regular ⟨.polynomial 37,[36, 26, 28],⟨areaIndex (2,8,9),true,(1083/3125)⟩⟩,
   .regular ⟨.polynomial 39,[418, 416, 34],⟨areaIndex (4,5,7),true,(287353/1000000)⟩⟩, .regular ⟨.polynomial 70,[419, 36, 415],⟨areaIndex (4,5,9),true,(303073/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[474, 462, 472, 14, 52],⟨areaIndex (0,2,5),true,(99797/1000000)⟩⟩, .regular ⟨.polynomial 40,[475, 19, 473, 85, 53],⟨areaIndex (1,2,5),true,(347/3125)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(347/3125)⟩, ⟨areaIndex (0,2,5),true,(99797/1000000)⟩, ⟨areaIndex (4,5,9),true,(303073/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(287353/1000000)⟩, ⟨areaIndex (2,8,9),true,(1083/3125)⟩, ⟨areaIndex (2,5,9),true,(247809/500000)⟩,
   ⟨areaIndex (2,4,9),true,(381973/1000000)⟩, ⟨areaIndex (2,4,5),true,(340671/1000000)⟩, ⟨areaIndex (2,3,4),true,(366113/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(15771/40000)⟩, ⟨areaIndex (1,3,8),true,(371391/1000000)⟩, ⟨areaIndex (1,3,4),true,(393359/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 73,[476, 45, 17, 453, 43],⟨areaIndex (1,2,4),true,(1427/12500)⟩⟩, .regular ⟨.polynomial 42,[1, 440, 452, 20, 49],⟨areaIndex (1,2,3),true,(27439/250000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 38, 450, 21, 414],⟨areaIndex (2,3,7),true,(53243/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 59, 23, 442, 384],⟨areaIndex (1,3,9),true,(117869/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 450, 465, 15, 56],⟨areaIndex (3,4,8),true,(103983/1000000)⟩⟩, .regular ⟨.polynomial 65,[466, 14, 17, 451, 57],⟨areaIndex (4,8,9),true,(7371/62500)⟩⟩,
   .regular ⟨.polynomial 45,[26, 44, 34, 433, 32],⟨areaIndex (1,5,8),true,(163807/1000000)⟩⟩, .regular ⟨.polynomial 66,[26, 45, 82, 434, 33],⟨areaIndex (2,5,8),true,(38769/250000)⟩⟩,
   .regular ⟨.polynomial 4,[27, 465, 64, 85, 447, 37, 56],⟨areaIndex (0,3,7),true,(203781/1000000)⟩⟩, .regular ⟨.polynomial 47,[24, 457, 446, 27, 22, 7, 60],⟨areaIndex (0,2,7),true,(190571/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 6, 467, 21, 22, 458, 64],⟨areaIndex (4,7,9),true,(156149/1000000)⟩⟩, .regular ⟨.polynomial 6,[18, 459, 14, 9, 448, 31, 62],⟨areaIndex (2,5,7),true,(213349/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(213349/1000000)⟩, ⟨areaIndex (4,7,9),true,(156149/1000000)⟩, ⟨areaIndex (0,2,7),true,(190571/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(203781/1000000)⟩, ⟨areaIndex (2,5,8),true,(38769/250000)⟩, ⟨areaIndex (1,5,8),true,(163807/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(7371/62500)⟩, ⟨areaIndex (3,4,8),true,(103983/1000000)⟩, ⟨areaIndex (1,3,9),true,(117869/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53243/500000)⟩, ⟨areaIndex (1,2,3),true,(27439/250000)⟩, ⟨areaIndex (1,2,4),true,(1427/12500)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 60,[68, 465, 17, 460, 451, 40, 393],⟨areaIndex (1,7,9),true,(55249/500000)⟩⟩, .regular ⟨.polynomial 61,[440, 19, 431, 21, 69, 449, 62],⟨areaIndex (3,8,9),true,(41053/250000)⟩⟩,
   .regular ⟨.polynomial 71,[22, 85, 451, 70, 11, 16, 62],⟨areaIndex (3,4,7),true,(2137/12500)⟩⟩, .regular ⟨.polynomial 8,[35, 472, 479, 2, 489, 440, 69],⟨areaIndex (5,7,9),true,(152337/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[32, 434, 480, 20, 17, 2, 397],⟨areaIndex (0,8,9),true,(174357/1000000)⟩⟩, .regular ⟨.polynomial 10,[42, 8, 465],⟨areaIndex (0,1,3),true,(981/2000)⟩⟩,
   .regular ⟨.polynomial 62,[43, 475, 5],⟨areaIndex (0,1,9),true,(397217/1000000)⟩⟩, .regular ⟨.polynomial 50,[9, 476, 50],⟨areaIndex (0,2,9),true,(6558/15625)⟩⟩,
   .regular ⟨.polynomial 63,[483, 481, 15],⟨areaIndex (0,3,4),true,(289983/1000000)⟩⟩, .regular ⟨.polynomial 11,[482, 4, 15],⟨areaIndex (0,4,9),true,(385293/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[470, 67, 7],⟨areaIndex (1,3,4),true,(39703/100000)⟩⟩, .regular ⟨.polynomial 13,[469, 16, 445],⟨areaIndex (1,4,5),true,(349807/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(349807/1000000)⟩, ⟨areaIndex (1,3,4),true,(39703/100000)⟩, ⟨areaIndex (0,4,9),true,(385293/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(289983/1000000)⟩, ⟨areaIndex (0,2,9),true,(6558/15625)⟩, ⟨areaIndex (0,1,9),true,(397217/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(981/2000)⟩, ⟨areaIndex (0,8,9),true,(174357/1000000)⟩, ⟨areaIndex (5,7,9),true,(152337/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2137/12500)⟩, ⟨areaIndex (3,8,9),true,(41053/250000)⟩, ⟨areaIndex (1,7,9),true,(55249/500000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 51,[69, 11, 13],⟨areaIndex (1,4,9),true,(399717/1000000)⟩⟩, .regular ⟨.polynomial 53,[22, 66, 60],⟨areaIndex (2,3,8),true,(897/2500)⟩⟩,
   .regular ⟨.polynomial 14,[462, 18, 448],⟨areaIndex (2,4,5),true,(85269/250000)⟩⟩, .regular ⟨.polynomial 15,[464, 58, 16],⟨areaIndex (2,4,9),true,(38529/100000)⟩⟩,
   .regular ⟨.polynomial 16,[16, 59, 12],⟨areaIndex (2,5,9),true,(501827/1000000)⟩⟩, .regular ⟨.polynomial 64,[456, 15, 447],⟨areaIndex (3,5,9),true,(87553/250000)⟩⟩,
   .regular ⟨.polynomial 54,[452, 24, 448],⟨areaIndex (4,5,9),true,(4749/15625)⟩⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (0,1,3),false,(710017/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[14],⟨areaIndex (0,3,4),false,(1019/2000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (0,1,4),false,(60297/100000)⟩⟩,
   .regular ⟨.polynomial 18,[51],⟨areaIndex (1,3,4),false,(613509/1000000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (2,4,5),false,(61471/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(61471/100000)⟩, ⟨areaIndex (1,3,4),false,(613509/1000000)⟩, ⟨areaIndex (0,1,4),false,(60297/100000)⟩,
   ⟨areaIndex (0,3,4),false,(1019/2000)⟩, ⟨areaIndex (0,1,3),false,(710017/1000000)⟩, ⟨areaIndex (4,5,9),true,(4749/15625)⟩,
   ⟨areaIndex (3,5,9),true,(87553/250000)⟩, ⟨areaIndex (2,5,9),true,(501827/1000000)⟩, ⟨areaIndex (2,4,9),true,(38529/100000)⟩,
   ⟨areaIndex (2,4,5),true,(85269/250000)⟩, ⟨areaIndex (2,3,8),true,(897/2500)⟩, ⟨areaIndex (1,4,9),true,(399717/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 20,[5],⟨areaIndex (2,5,9),false,(10876/15625)⟩⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (4,5,9),false,(498173/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [55, 70] ⟨areaIndex (0,1,7),true,(197587/1000000)⟩, .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [52, 5] ⟨areaIndex (1,4,7),true,(136517/1000000)⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(164731/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 489, 32, 2, 9],⟨areaIndex (0,1,7),false,(103309/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 488, 503, 65, 43, 42, 6],⟨areaIndex (2,5,8),false,(39257/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 489, 504, 66, 33, 496, 480],⟨areaIndex (2,7,8),true,(108049/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 490, 505, 67, 23, 21],⟨areaIndex (3,4,8),true,(52981/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 491, 506, 68, 23, 20],⟨areaIndex (4,8,9),true,(121077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[462, 33, 503, 7, 504, 39, 464],⟨areaIndex (5,7,8),true,(50929/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[462, 78, 504, 37, 511, 66, 17],⟨areaIndex (3,5,7),true,(178489/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(178489/500000)⟩, ⟨areaIndex (5,7,8),true,(50929/500000)⟩, ⟨areaIndex (4,8,9),true,(121077/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(52981/500000)⟩, ⟨areaIndex (2,7,8),true,(108049/1000000)⟩, ⟨areaIndex (2,5,8),false,(39257/100000)⟩,
   ⟨areaIndex (0,1,7),false,(103309/250000)⟩, ⟨areaIndex (2,3,4),false,(164731/250000)⟩, ⟨areaIndex (1,4,7),true,(136517/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(197587/1000000)⟩, ⟨areaIndex (4,5,9),false,(498173/1000000)⟩, ⟨areaIndex (2,5,9),false,(10876/15625)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[463, 79, 505, 38, 511, 22, 34],⟨areaIndex (3,7,8),true,(148173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,2, false⟩,[16, 4, 510, 512, 525, 47, 48],⟨areaIndex (1,2,8),true,(1249/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[17, 5, 511, 513, 18, 15],⟨areaIndex (1,3,8),false,(562801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[18, 6, 512, 514, 508, 476, 40],⟨areaIndex (7,8,9),true,(52263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[17, 37, 12, 500, 18, 19],⟨areaIndex (0,4,7),false,(490769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[18, 38, 13, 501, 504, 492, 25],⟨areaIndex (2,7,9),true,(137307/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[466, 6, 82, 502, 52, 73],⟨areaIndex (2,3,7),true,(53361/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 6, 82, 503, 529, 519, 513],⟨areaIndex (0,5,7),true,(68453/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 41, 493, 1, 56, 76, 32],⟨areaIndex (1,5,7),true,(238631/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 42, 494, 2, 7, 67, 503],⟨areaIndex (1,7,8),true,(134087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[439, 10, 46, 3, 439],⟨areaIndex (3,5,7),false,(586929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[22, 43, 5, 47, 23, 21],⟨areaIndex (4,5,7),false,(114433/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(114433/250000)⟩, ⟨areaIndex (3,5,7),false,(586929/1000000)⟩, ⟨areaIndex (1,7,8),true,(134087/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(238631/1000000)⟩, ⟨areaIndex (0,5,7),true,(68453/500000)⟩, ⟨areaIndex (2,3,7),true,(53361/500000)⟩,
   ⟨areaIndex (2,7,9),true,(137307/1000000)⟩, ⟨areaIndex (0,4,7),false,(490769/1000000)⟩, ⟨areaIndex (7,8,9),true,(52263/500000)⟩,
   ⟨areaIndex (1,3,8),false,(562801/1000000)⟩, ⟨areaIndex (1,2,8),true,(1249/12500)⟩, ⟨areaIndex (3,7,8),true,(148173/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 13, 11, 487, 79, 48],⟨areaIndex (2,5,8),true,(78943/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 14, 481, 483, 60, 61, 514],⟨areaIndex (1,2,8),true,(101373/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 480, 16, 484, 79, 536, 43],⟨areaIndex (0,1,8),true,(204581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 481, 17, 485, 78, 64, 43],⟨areaIndex (0,2,8),true,(10729/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 482, 18, 486, 77, 8, 521],⟨areaIndex (0,7,8),true,(7419/50000)⟩⟩, .regular ⟨.polynomial 24,[7, 18],⟨areaIndex (1,3,5),true,(148559/200000)⟩⟩,
   .regular ⟨.polynomial 25,[22, 19],⟨areaIndex (2,3,5),true,(716757/1000000)⟩⟩, .regular ⟨.polynomial 26,[28, 58, 515],⟨areaIndex (0,1,3),true,(15449/31250)⟩⟩,
   .regular ⟨.polynomial 27,[5, 529, 514],⟨areaIndex (0,1,4),true,(390581/1000000)⟩⟩, .regular ⟨.polynomial 55,[59, 60, 14],⟨areaIndex (0,2,3),true,(250537/500000)⟩⟩,
   .regular ⟨.polynomial 29,[6, 531, 506],⟨areaIndex (0,2,4),true,(20029/50000)⟩⟩, .regular ⟨.polynomial 56,[534, 532, 26],⟨areaIndex (0,3,4),true,(145981/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(145981/500000)⟩, ⟨areaIndex (0,2,4),true,(20029/50000)⟩, ⟨areaIndex (0,2,3),true,(250537/500000)⟩,
   ⟨areaIndex (0,1,4),true,(390581/1000000)⟩, ⟨areaIndex (0,1,3),true,(15449/31250)⟩, ⟨areaIndex (2,3,5),true,(716757/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(148559/200000)⟩, ⟨areaIndex (0,7,8),true,(7419/50000)⟩, ⟨areaIndex (0,2,8),true,(10729/50000)⟩,
   ⟨areaIndex (0,1,8),true,(204581/1000000)⟩, ⟨areaIndex (1,2,8),true,(101373/1000000)⟩, ⟨areaIndex (2,5,8),true,(78943/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 31,[533, 7, 492],⟨areaIndex (0,4,7),true,(16719/50000)⟩⟩, .regular ⟨.polynomial 57,[534, 56, 27],⟨areaIndex (0,4,9),true,(194217/500000)⟩⟩,
   .regular ⟨.polynomial 32,[522, 34, 59],⟨areaIndex (1,3,4),true,(400477/1000000)⟩⟩, .regular ⟨.polynomial 33,[523, 17, 26],⟨areaIndex (1,3,8),true,(18763/50000)⟩⟩,
   .regular ⟨.polynomial 69,[36, 63, 65],⟨areaIndex (1,4,9),true,(100791/250000)⟩⟩, .regular ⟨.polynomial 58,[22, 514, 62],⟨areaIndex (2,3,4),true,(185341/500000)⟩⟩,
   .regular ⟨.polynomial 74,[23, 34, 29],⟨areaIndex (2,3,8),true,(5671/15625)⟩⟩, .regular ⟨.polynomial 34,[515, 18, 501],⟨areaIndex (2,4,5),true,(171943/500000)⟩⟩,
   .regular ⟨.polynomial 36,[68, 26, 64],⟨areaIndex (2,5,9),true,(502993/1000000)⟩⟩, .regular ⟨.polynomial 37,[37, 27, 29],⟨areaIndex (2,8,9),true,(174941/500000)⟩⟩,
   .regular ⟨.polynomial 39,[504, 502, 35],⟨areaIndex (4,5,7),true,(143929/500000)⟩⟩, .regular ⟨.polynomial 70,[505, 37, 501],⟨areaIndex (4,5,9),true,(307077/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(307077/1000000)⟩, ⟨areaIndex (4,5,7),true,(143929/500000)⟩, ⟨areaIndex (2,8,9),true,(174941/500000)⟩,
   ⟨areaIndex (2,5,9),true,(502993/1000000)⟩, ⟨areaIndex (2,4,5),true,(171943/500000)⟩, ⟨areaIndex (2,3,8),true,(5671/15625)⟩,
   ⟨areaIndex (2,3,4),true,(185341/500000)⟩, ⟨areaIndex (1,4,9),true,(100791/250000)⟩, ⟨areaIndex (1,3,8),true,(18763/50000)⟩,
   ⟨areaIndex (1,3,4),true,(400477/1000000)⟩, ⟨areaIndex (0,4,9),true,(194217/500000)⟩, ⟨areaIndex (0,4,7),true,(16719/50000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 72,[560, 548, 558, 14, 52],⟨areaIndex (0,2,5),true,(3193/31250)⟩⟩, .regular ⟨.polynomial 40,[561, 19, 559, 83, 53],⟨areaIndex (1,2,5),true,(111669/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[562, 46, 17, 539, 44],⟨areaIndex (1,2,4),true,(3707/31250)⟩⟩, .regular ⟨.polynomial 42,[1, 526, 538, 20, 50],⟨areaIndex (1,2,3),true,(27671/250000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 40, 536, 21, 500],⟨areaIndex (2,3,7),true,(13403/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 59, 23, 528, 470],⟨areaIndex (1,3,9),true,(1189/10000)⟩⟩,
   .regular ⟨.polynomial 59,[18, 536, 551, 15, 56],⟨areaIndex (3,4,8),true,(106799/1000000)⟩⟩, .regular ⟨.polynomial 65,[552, 14, 17, 537, 57],⟨areaIndex (4,8,9),true,(122093/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[26, 45, 35, 519, 33],⟨areaIndex (1,5,8),true,(166719/1000000)⟩⟩, .regular ⟨.polynomial 66,[26, 46, 81, 520, 34],⟨areaIndex (2,5,8),true,(79097/500000)⟩⟩,
   .regular ⟨.polynomial 75,[15, 512, 12, 521, 51],⟨areaIndex (3,8,9),true,(42217/250000)⟩⟩, .regular ⟨.polynomial 4,[28, 552, 65, 85, 534, 39, 58],⟨areaIndex (0,3,7),true,(104969/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(104969/500000)⟩, ⟨areaIndex (3,8,9),true,(42217/250000)⟩, ⟨areaIndex (2,5,8),true,(79097/500000)⟩,
   ⟨areaIndex (1,5,8),true,(166719/1000000)⟩, ⟨areaIndex (4,8,9),true,(122093/1000000)⟩, ⟨areaIndex (3,4,8),true,(106799/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(1189/10000)⟩, ⟨areaIndex (2,3,7),true,(13403/125000)⟩, ⟨areaIndex (1,2,3),true,(27671/250000)⟩,
   ⟨areaIndex (1,2,4),true,(3707/31250)⟩, ⟨areaIndex (1,2,5),true,(111669/1000000)⟩, ⟨areaIndex (0,2,5),true,(3193/31250)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 47,[25, 544, 533, 28, 23, 8, 61],⟨areaIndex (0,2,7),true,(48997/250000)⟩⟩, .regular ⟨.polynomial 5,[24, 7, 554, 22, 23, 545, 65],⟨areaIndex (4,7,9),true,(159329/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 546, 15, 10, 535, 32, 63],⟨areaIndex (2,5,7),true,(216659/1000000)⟩⟩, .regular ⟨.polynomial 60,[69, 552, 18, 547, 538, 42, 480],⟨areaIndex (1,7,9),true,(6997/62500)⟩⟩,
   .regular ⟨.polynomial 76,[576, 9, 12, 561, 30, 546, 68],⟨areaIndex (2,4,8),true,(47059/500000)⟩⟩, .regular ⟨.polynomial 71,[23, 85, 538, 71, 12, 17, 64],⟨areaIndex (3,4,7),true,(175219/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[36, 559, 566, 2, 576, 527, 70],⟨areaIndex (5,7,9),true,(76733/500000)⟩⟩, .regular ⟨.polynomial 9,[33, 521, 567, 21, 18, 8, 484],⟨areaIndex (0,8,9),true,(178027/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[65, 8, 552],⟨areaIndex (0,1,3),true,(20021/40000)⟩⟩, .regular ⟨.polynomial 62,[66, 562, 5],⟨areaIndex (0,1,9),true,(402539/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[42, 567, 5],⟨areaIndex (0,2,4),true,(200849/500000)⟩⟩, .regular ⟨.polynomial 50,[10, 564, 53],⟨areaIndex (0,2,9),true,(85259/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(85259/200000)⟩, ⟨areaIndex (0,2,4),true,(200849/500000)⟩, ⟨areaIndex (0,1,9),true,(402539/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(20021/40000)⟩, ⟨areaIndex (0,8,9),true,(178027/1000000)⟩, ⟨areaIndex (5,7,9),true,(76733/500000)⟩,
   ⟨areaIndex (3,4,7),true,(175219/1000000)⟩, ⟨areaIndex (2,4,8),true,(47059/500000)⟩, ⟨areaIndex (1,7,9),true,(6997/62500)⟩,
   ⟨areaIndex (2,5,7),true,(216659/1000000)⟩, ⟨areaIndex (4,7,9),true,(159329/1000000)⟩, ⟨areaIndex (0,2,7),true,(48997/250000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[571, 569, 17],⟨areaIndex (0,3,4),true,(292799/1000000)⟩⟩, .regular ⟨.polynomial 11,[570, 5, 17],⟨areaIndex (0,4,9),true,(2457/6250)⟩⟩,
   .regular ⟨.polynomial 12,[558, 70, 8],⟨areaIndex (1,3,4),true,(6324/15625)⟩⟩, .regular ⟨.polynomial 13,[557, 18, 533],⟨areaIndex (1,4,5),true,(352719/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[72, 12, 14],⟨areaIndex (1,4,9),true,(203899/500000)⟩⟩, .regular ⟨.polynomial 53,[24, 69, 64],⟨areaIndex (2,3,8),true,(181723/500000)⟩⟩,
   .regular ⟨.polynomial 14,[13, 20, 536],⟨areaIndex (2,4,5),true,(10791/31250)⟩⟩, .regular ⟨.polynomial 15,[552, 61, 17],⟨areaIndex (2,4,9),true,(97409/250000)⟩⟩,
   .regular ⟨.polynomial 16,[17, 62, 13],⟨areaIndex (2,5,9),true,(63429/125000)⟩⟩, .regular ⟨.polynomial 64,[544, 22, 535],⟨areaIndex (3,5,9),true,(88717/250000)⟩⟩,
   .regular ⟨.polynomial 54,[540, 26, 536],⟨areaIndex (4,5,9),true,(308093/1000000)⟩⟩, .regular ⟨.polynomial 17,[10],⟨areaIndex (0,1,3),false,(707201/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(707201/1000000)⟩, ⟨areaIndex (4,5,9),true,(308093/1000000)⟩, ⟨areaIndex (3,5,9),true,(88717/250000)⟩,
   ⟨areaIndex (2,5,9),true,(63429/125000)⟩, ⟨areaIndex (2,4,9),true,(97409/250000)⟩, ⟨areaIndex (2,4,5),true,(10791/31250)⟩,
   ⟨areaIndex (2,3,8),true,(181723/500000)⟩, ⟨areaIndex (1,4,9),true,(203899/500000)⟩, ⟨areaIndex (1,4,5),true,(352719/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6324/15625)⟩, ⟨areaIndex (0,4,9),true,(2457/6250)⟩, ⟨areaIndex (0,3,4),true,(292799/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 17,[15],⟨areaIndex (0,3,4),false,(19979/40000)⟩⟩, .regular ⟨.polynomial 18,[10],⟨areaIndex (0,1,4),false,(9301/15625)⟩⟩,
   .regular ⟨.polynomial 18,[53],⟨areaIndex (1,3,4),false,(609419/1000000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (2,4,5),false,(152591/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,5,9),false,(691907/1000000)⟩⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (4,5,9),false,(61571/125000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [57, 73] ⟨areaIndex (0,1,7),true,(40641/200000)⟩, .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [54, 5] ⟨areaIndex (1,4,7),true,(13981/100000)⟩,
   .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(20459/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 577, 33, 2, 9],⟨areaIndex (0,1,7),false,(404263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 576, 591, 67, 45, 44, 6],⟨areaIndex (2,5,8),false,(386237/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 577, 592, 68, 34, 584, 568],⟨areaIndex (2,7,8),true,(10909/100000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(10909/100000)⟩, ⟨areaIndex (2,5,8),false,(386237/1000000)⟩, ⟨areaIndex (0,1,7),false,(404263/1000000)⟩,
   ⟨areaIndex (2,3,4),false,(20459/31250)⟩, ⟨areaIndex (1,4,7),true,(13981/100000)⟩, ⟨areaIndex (0,1,7),true,(40641/200000)⟩,
   ⟨areaIndex (4,5,9),false,(61571/125000)⟩, ⟨areaIndex (2,5,9),false,(691907/1000000)⟩, ⟨areaIndex (2,4,5),false,(152591/250000)⟩,
   ⟨areaIndex (1,3,4),false,(609419/1000000)⟩, ⟨areaIndex (0,1,4),false,(9301/15625)⟩, ⟨areaIndex (0,3,4),false,(19979/40000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 578, 593, 69, 23, 21],⟨areaIndex (3,4,8),true,(54489/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 579, 594, 70, 23, 20],⟨areaIndex (4,8,9),true,(125129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[550, 34, 591, 7, 592, 41, 552],⟨areaIndex (5,7,8),true,(51111/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[550, 81, 592, 38, 599, 68, 17],⟨areaIndex (3,5,7),true,(359087/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[551, 82, 593, 39, 599, 22, 41],⟨areaIndex (3,7,8),true,(75333/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 598, 600, 17, 14],⟨areaIndex (1,3,8),false,(557317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 599, 601, 595, 563, 40],⟨areaIndex (7,8,9),true,(2107/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 37, 11, 587, 17, 18],⟨areaIndex (0,4,7),false,(482449/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 38, 12, 588, 591, 579, 24],⟨areaIndex (2,7,9),true,(138267/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[553, 5, 84, 589, 53, 74],⟨areaIndex (2,3,7),true,(107459/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 84, 590, 616, 606, 600],⟨areaIndex (0,5,7),true,(551/4000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 41, 580, 1, 57, 77, 31],⟨areaIndex (1,5,7),true,(240887/1000000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(240887/1000000)⟩, ⟨areaIndex (0,5,7),true,(551/4000)⟩, ⟨areaIndex (2,3,7),true,(107459/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(138267/1000000)⟩, ⟨areaIndex (0,4,7),false,(482449/1000000)⟩, ⟨areaIndex (7,8,9),true,(2107/20000)⟩,
   ⟨areaIndex (1,3,8),false,(557317/1000000)⟩, ⟨areaIndex (3,7,8),true,(75333/500000)⟩, ⟨areaIndex (3,5,7),true,(359087/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(51111/500000)⟩, ⟨areaIndex (4,8,9),true,(125129/1000000)⟩, ⟨areaIndex (3,4,8),true,(54489/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 42, 581, 2, 82, 68, 590],⟨areaIndex (1,7,8),true,(16917/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[526, 9, 46, 3, 526],⟨areaIndex (3,5,7),false,(291441/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[21, 43, 5, 47, 22, 20],⟨areaIndex (4,5,7),false,(451507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 12, 567, 569, 60, 61, 600],⟨areaIndex (1,2,8),true,(51323/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 566, 14, 570, 79, 622, 42],⟨areaIndex (0,1,8),true,(51907/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 567, 15, 571, 42, 64, 41],⟨areaIndex (0,2,8),true,(219923/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 568, 16, 572, 77, 7, 607],⟨areaIndex (0,7,8),true,(74971/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[25, 569, 17, 573, 36, 34],⟨areaIndex (2,5,8),true,(161003/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[7, 17],⟨areaIndex (1,3,5),true,(93051/125000)⟩⟩, .regular ⟨.polynomial 25,[21, 18],⟨areaIndex (2,3,5),true,(359081/500000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 58, 602],⟨areaIndex (0,1,3),true,(506143/1000000)⟩⟩, .regular ⟨.polynomial 27,[6, 616, 601],⟨areaIndex (0,1,4),true,(98407/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(98407/250000)⟩, ⟨areaIndex (0,1,3),true,(506143/1000000)⟩, ⟨areaIndex (2,3,5),true,(359081/500000)⟩,
   ⟨areaIndex (1,3,5),true,(93051/125000)⟩, ⟨areaIndex (2,5,8),true,(161003/1000000)⟩, ⟨areaIndex (0,7,8),true,(74971/500000)⟩,
   ⟨areaIndex (0,2,8),true,(219923/1000000)⟩, ⟨areaIndex (0,1,8),true,(51907/250000)⟩, ⟨areaIndex (1,2,8),true,(51323/500000)⟩,
   ⟨areaIndex (4,5,7),false,(451507/1000000)⟩, ⟨areaIndex (3,5,7),false,(291441/500000)⟩, ⟨areaIndex (1,7,8),true,(16917/125000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 55,[59, 60, 14],⟨areaIndex (0,2,3),true,(102677/200000)⟩⟩, .regular ⟨.polynomial 29,[7, 618, 56],⟨areaIndex (0,2,4),true,(407041/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[621, 619, 25],⟨areaIndex (0,3,4),true,(147489/500000)⟩⟩, .regular ⟨.polynomial 31,[620, 8, 579],⟨areaIndex (0,4,7),true,(167971/500000)⟩⟩,
   .regular ⟨.polynomial 57,[621, 56, 26],⟨areaIndex (0,4,9),true,(99039/250000)⟩⟩, .regular ⟨.polynomial 32,[609, 33, 59],⟨areaIndex (1,3,4),true,(408029/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[34, 62, 64],⟨areaIndex (1,4,9),true,(411091/1000000)⟩⟩, .regular ⟨.polynomial 58,[21, 600, 61],⟨areaIndex (2,3,4),true,(187839/500000)⟩⟩,
   .regular ⟨.polynomial 74,[22, 32, 27],⟨areaIndex (2,3,8),true,(73443/200000)⟩⟩, .regular ⟨.polynomial 34,[64, 13, 587],⟨areaIndex (2,4,5),true,(348121/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[67, 25, 63],⟨areaIndex (2,5,9),true,(63549/125000)⟩⟩, .regular ⟨.polynomial 37,[35, 26, 28],⟨areaIndex (2,8,9),true,(352707/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(352707/1000000)⟩, ⟨areaIndex (2,5,9),true,(63549/125000)⟩, ⟨areaIndex (2,4,5),true,(348121/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(73443/200000)⟩, ⟨areaIndex (2,3,4),true,(187839/500000)⟩, ⟨areaIndex (1,4,9),true,(411091/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(408029/1000000)⟩, ⟨areaIndex (0,4,9),true,(99039/250000)⟩, ⟨areaIndex (0,4,7),true,(167971/500000)⟩,
   ⟨areaIndex (0,3,4),true,(147489/500000)⟩, ⟨areaIndex (0,2,4),true,(407041/1000000)⟩, ⟨areaIndex (0,2,3),true,(102677/200000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 39,[590, 588, 33],⟨areaIndex (4,5,7),true,(144111/500000)⟩⟩, .regular ⟨.polynomial 70,[591, 35, 587],⟨areaIndex (4,5,9),true,(311129/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[646, 634, 644, 13, 50],⟨areaIndex (0,2,5),true,(52101/500000)⟩⟩, .regular ⟨.polynomial 40,[647, 18, 645, 83, 51],⟨areaIndex (1,2,5),true,(1757/15625)⟩⟩,
   .regular ⟨.polynomial 73,[648, 44, 16, 625, 42],⟨areaIndex (1,2,4),true,(30679/250000)⟩⟩, .regular ⟨.polynomial 42,[1, 612, 624, 19, 48],⟨areaIndex (1,2,3),true,(111643/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 38, 622, 20, 586],⟨areaIndex (2,3,7),true,(107939/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 57, 22, 614, 556],⟨areaIndex (1,3,9),true,(120009/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[17, 622, 637, 14, 54],⟨areaIndex (3,4,8),true,(109833/1000000)⟩⟩, .regular ⟨.polynomial 65,[638, 14, 16, 623, 55],⟨areaIndex (4,8,9),true,(63059/500000)⟩⟩,
   .regular ⟨.polynomial 45,[25, 43, 34, 605, 32],⟨areaIndex (1,5,8),true,(168983/1000000)⟩⟩, .regular ⟨.polynomial 78,[13, 597, 12, 601, 53],⟨areaIndex (2,5,8),true,(32343/200000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(32343/200000)⟩, ⟨areaIndex (1,5,8),true,(168983/1000000)⟩, ⟨areaIndex (4,8,9),true,(63059/500000)⟩,
   ⟨areaIndex (3,4,8),true,(109833/1000000)⟩, ⟨areaIndex (1,3,9),true,(120009/1000000)⟩, ⟨areaIndex (2,3,7),true,(107939/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(111643/1000000)⟩, ⟨areaIndex (1,2,4),true,(30679/250000)⟩, ⟨areaIndex (1,2,5),true,(1757/15625)⟩,
   ⟨areaIndex (0,2,5),true,(52101/500000)⟩, ⟨areaIndex (4,5,9),true,(311129/1000000)⟩, ⟨areaIndex (4,5,7),true,(144111/500000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 75,[15, 598, 12, 607, 49],⟨areaIndex (3,8,9),true,(86673/500000)⟩⟩, .regular ⟨.polynomial 4,[27, 638, 63, 84, 620, 38, 56],⟨areaIndex (0,3,7),true,(215563/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 630, 619, 27, 22, 8, 59],⟨areaIndex (0,2,7),true,(200899/1000000)⟩⟩, .regular ⟨.polynomial 5,[23, 7, 640, 21, 22, 631, 63],⟨areaIndex (4,7,9),true,(162761/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[18, 632, 15, 10, 621, 31, 61],⟨areaIndex (2,5,7),true,(8781/40000)⟩⟩, .regular ⟨.polynomial 60,[67, 638, 18, 633, 624, 41, 566],⟨areaIndex (1,7,9),true,(56607/500000)⟩⟩,
   .regular ⟨.polynomial 76,[662, 9, 12, 647, 29, 632, 66],⟨areaIndex (2,4,8),true,(96637/1000000)⟩⟩, .regular ⟨.polynomial 71,[23, 84, 624, 69, 12, 17, 62],⟨areaIndex (3,4,7),true,(4489/25000)⟩⟩,
   .regular ⟨.polynomial 79,[13, 606, 56, 70, 23, 85, 63],⟨areaIndex (3,7,8),true,(151907/1000000)⟩⟩, .regular ⟨.polynomial 8,[36, 646, 653, 3, 663, 614, 69],⟨areaIndex (5,7,9),true,(154787/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[33, 608, 654, 22, 19, 9, 571],⟨areaIndex (0,8,9),true,(3621/20000)⟩⟩, .regular ⟨.polynomial 10,[64, 9, 639],⟨areaIndex (0,1,3),true,(63971/125000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(63971/125000)⟩, ⟨areaIndex (0,8,9),true,(3621/20000)⟩, ⟨areaIndex (5,7,9),true,(154787/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(151907/1000000)⟩, ⟨areaIndex (3,4,7),true,(4489/25000)⟩, ⟨areaIndex (2,4,8),true,(96637/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(56607/500000)⟩, ⟨areaIndex (2,5,7),true,(8781/40000)⟩, ⟨areaIndex (4,7,9),true,(162761/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(200899/1000000)⟩, ⟨areaIndex (0,3,7),true,(215563/1000000)⟩, ⟨areaIndex (3,8,9),true,(86673/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 62,[65, 649, 6],⟨areaIndex (0,1,9),true,(409419/1000000)⟩⟩, .regular ⟨.polynomial 77,[43, 654, 6],⟨areaIndex (0,2,4),true,(10239/25000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 651, 53],⟨areaIndex (0,2,9),true,(216083/500000)⟩⟩, .regular ⟨.polynomial 63,[658, 656, 18],⟨areaIndex (0,3,4),true,(295833/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[657, 5, 18],⟨areaIndex (0,4,9),true,(50021/125000)⟩⟩, .regular ⟨.polynomial 12,[645, 69, 9],⟨areaIndex (1,3,4),true,(41237/100000)⟩⟩,
   .regular ⟨.polynomial 80,[646, 53, 9],⟨areaIndex (1,3,8),true,(380243/1000000)⟩⟩, .regular ⟨.polynomial 13,[645, 20, 621],⟨areaIndex (1,4,5),true,(354983/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[72, 14, 16],⟨areaIndex (1,4,9),true,(83157/200000)⟩⟩, .regular ⟨.polynomial 53,[26, 69, 12],⟨areaIndex (2,3,8),true,(46117/125000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 22, 624],⟨areaIndex (2,4,5),true,(43919/125000)⟩⟩, .regular ⟨.polynomial 15,[640, 62, 19],⟨areaIndex (2,4,9),true,(98507/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(98507/250000)⟩, ⟨areaIndex (2,4,5),true,(43919/125000)⟩, ⟨areaIndex (2,3,8),true,(46117/125000)⟩,
   ⟨areaIndex (1,4,9),true,(83157/200000)⟩, ⟨areaIndex (1,4,5),true,(354983/1000000)⟩, ⟨areaIndex (1,3,8),true,(380243/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(41237/100000)⟩, ⟨areaIndex (0,4,9),true,(50021/125000)⟩, ⟨areaIndex (0,3,4),true,(295833/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(216083/500000)⟩, ⟨areaIndex (0,2,4),true,(10239/25000)⟩, ⟨areaIndex (0,1,9),true,(409419/1000000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 16,[19, 63, 14],⟨areaIndex (2,5,9),true,(512579/1000000)⟩⟩, .regular ⟨.polynomial 64,[632, 24, 623],⟨areaIndex (3,5,9),true,(179673/500000)⟩⟩,
   .regular ⟨.polynomial 54,[628, 28, 624],⟨areaIndex (4,5,9),true,(156059/500000)⟩⟩, .regular ⟨.polynomial 17,[11],⟨areaIndex (0,1,3),false,(704167/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[16],⟨areaIndex (0,3,4),false,(61029/125000)⟩⟩, .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,4),false,(58763/100000)⟩⟩,
   .regular ⟨.polynomial 18,[54],⟨areaIndex (1,3,4),false,(151593/250000)⟩⟩, .regular ⟨.polynomial 19,[7],⟨areaIndex (2,4,5),false,(151493/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5],⟨areaIndex (2,5,9),false,(343941/500000)⟩⟩, .regular ⟨.polynomial 20,[8],⟨areaIndex (4,5,9),false,(487421/1000000)⟩⟩,
   .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [58, 74] ⟨areaIndex (0,1,7),true,(25999/125000)⟩, .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [55, 5] ⟨areaIndex (1,4,7),true,(14297/100000)⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(14297/100000)⟩, ⟨areaIndex (0,1,7),true,(25999/125000)⟩, ⟨areaIndex (4,5,9),false,(487421/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(343941/500000)⟩, ⟨areaIndex (2,4,5),false,(151493/250000)⟩, ⟨areaIndex (1,3,4),false,(151593/250000)⟩,
   ⟨areaIndex (0,1,4),false,(58763/100000)⟩, ⟨areaIndex (0,3,4),false,(61029/125000)⟩, ⟨areaIndex (0,1,3),false,(704167/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(156059/500000)⟩, ⟨areaIndex (3,5,9),true,(179673/500000)⟩, ⟨areaIndex (2,5,9),true,(512579/1000000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(81081/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 663, 678, 68, 46, 45, 5],⟨areaIndex (2,5,8),false,(379879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 664, 679, 69, 35, 671, 655],⟨areaIndex (2,7,8),true,(27519/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 665, 680, 70, 23, 21],⟨areaIndex (3,4,8),true,(56041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 666, 681, 71, 23, 19],⟨areaIndex (4,8,9),true,(25827/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[637, 35, 678, 6, 679, 42, 639],⟨areaIndex (5,7,8),true,(51253/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[637, 81, 679, 39, 686, 68, 16],⟨areaIndex (3,5,7),true,(90277/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[638, 82, 680, 40, 686, 21, 42],⟨areaIndex (3,7,8),true,(30647/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 4, 685, 687, 16, 13],⟨areaIndex (1,3,8),false,(551407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 5, 686, 688, 682, 650, 41],⟨areaIndex (7,8,9),true,(6643/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 38, 10, 674, 16, 17],⟨areaIndex (0,4,7),false,(474069/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 39, 11, 675, 678, 666, 23],⟨areaIndex (2,7,9),true,(139169/1000000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139169/1000000)⟩, ⟨areaIndex (0,4,7),false,(474069/1000000)⟩, ⟨areaIndex (7,8,9),true,(6643/62500)⟩,
   ⟨areaIndex (1,3,8),false,(551407/1000000)⟩, ⟨areaIndex (3,7,8),true,(30647/200000)⟩, ⟨areaIndex (3,5,7),true,(90277/250000)⟩,
   ⟨areaIndex (5,7,8),true,(51253/500000)⟩, ⟨areaIndex (4,8,9),true,(25827/200000)⟩, ⟨areaIndex (3,4,8),true,(56041/500000)⟩,
   ⟨areaIndex (2,7,8),true,(27519/250000)⟩, ⟨areaIndex (2,5,8),false,(379879/1000000)⟩, ⟨areaIndex (2,3,4),false,(81081/125000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[17, 40, 12, 676, 17],⟨areaIndex (3,4,7),false,(185201/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[641, 6, 85, 677, 55, 75],⟨areaIndex (2,3,7),true,(108167/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 85, 678, 704, 694, 688],⟨areaIndex (0,5,7),true,(138651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 43, 668, 1, 59, 78, 31],⟨areaIndex (1,5,7),true,(243499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 44, 669, 2, 84, 33, 678],⟨areaIndex (1,7,8),true,(136853/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[20, 43, 5, 48, 672, 27],⟨areaIndex (3,7,9),true,(93627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[21, 44, 6, 49, 22, 20],⟨areaIndex (4,5,7),false,(222771/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 13, 655, 657, 62, 63, 688],⟨areaIndex (1,2,8),true,(12987/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 654, 15, 658, 80, 710, 43],⟨areaIndex (0,1,8),true,(52683/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 655, 16, 659, 43, 66, 42],⟨areaIndex (0,2,8),true,(225039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 656, 17, 660, 78, 7, 695],⟨areaIndex (0,7,8),true,(151447/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[25, 657, 18, 661, 36, 34],⟨areaIndex (2,5,8),true,(82419/500000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(82419/500000)⟩, ⟨areaIndex (0,7,8),true,(151447/1000000)⟩, ⟨areaIndex (0,2,8),true,(225039/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(52683/250000)⟩, ⟨areaIndex (1,2,8),true,(12987/125000)⟩, ⟨areaIndex (4,5,7),false,(222771/500000)⟩,
   ⟨areaIndex (3,7,9),true,(93627/1000000)⟩, ⟨areaIndex (1,7,8),true,(136853/1000000)⟩, ⟨areaIndex (1,5,7),true,(243499/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(138651/1000000)⟩, ⟨areaIndex (2,3,7),true,(108167/1000000)⟩, ⟨areaIndex (3,4,7),false,(185201/500000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.polynomial 24,[7, 18],⟨areaIndex (1,3,5),true,(746209/1000000)⟩⟩, .regular ⟨.polynomial 25,[22, 19],⟨areaIndex (2,3,5),true,(89929/125000)⟩⟩,
   .regular ⟨.polynomial 26,[27, 60, 690],⟨areaIndex (0,1,3),true,(103311/200000)⟩⟩, .regular ⟨.polynomial 27,[6, 704, 689],⟨areaIndex (0,1,4),true,(99183/250000)⟩⟩,
   .regular ⟨.polynomial 55,[61, 62, 14],⟨areaIndex (0,2,3),true,(524629/1000000)⟩⟩, .regular ⟨.polynomial 29,[7, 706, 58],⟨areaIndex (0,2,4),true,(103669/250000)⟩⟩,
   .regular ⟨.polynomial 56,[709, 707, 26],⟨areaIndex (0,3,4),true,(149041/500000)⟩⟩, .regular ⟨.polynomial 31,[708, 8, 667],⟨areaIndex (0,4,7),true,(337447/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[709, 57, 27],⟨areaIndex (0,4,9),true,(80637/200000)⟩⟩, .regular ⟨.polynomial 32,[697, 33, 61],⟨areaIndex (1,3,4),true,(41553/100000)⟩⟩,
   .regular ⟨.polynomial 69,[34, 64, 66],⟨areaIndex (1,4,9),true,(83789/200000)⟩⟩, .regular ⟨.polynomial 81,[19, 65, 61],⟨areaIndex (1,5,9),true,(1023/2000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(1023/2000)⟩, ⟨areaIndex (1,4,9),true,(83789/200000)⟩, ⟨areaIndex (1,3,4),true,(41553/100000)⟩,
   ⟨areaIndex (0,4,9),true,(80637/200000)⟩, ⟨areaIndex (0,4,7),true,(337447/1000000)⟩, ⟨areaIndex (0,3,4),true,(149041/500000)⟩,
   ⟨areaIndex (0,2,4),true,(103669/250000)⟩, ⟨areaIndex (0,2,3),true,(524629/1000000)⟩, ⟨areaIndex (0,1,4),true,(99183/250000)⟩,
   ⟨areaIndex (0,1,3),true,(103311/200000)⟩, ⟨areaIndex (2,3,5),true,(89929/125000)⟩, ⟨areaIndex (1,3,5),true,(746209/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 58,[22, 689, 64],⟨areaIndex (2,3,4),true,(380727/1000000)⟩⟩, .regular ⟨.polynomial 74,[23, 34, 29],⟨areaIndex (2,3,8),true,(185739/500000)⟩⟩,
   .regular ⟨.polynomial 34,[67, 14, 676],⟨areaIndex (2,4,5),true,(14179/40000)⟩⟩, .regular ⟨.polynomial 36,[70, 27, 65],⟨areaIndex (2,5,9),true,(513481/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[37, 28, 30],⟨areaIndex (2,8,9),true,(355533/1000000)⟩⟩, .regular ⟨.polynomial 39,[679, 677, 35],⟨areaIndex (4,5,7),true,(144253/500000)⟩⟩,
   .regular ⟨.polynomial 70,[680, 37, 676],⟨areaIndex (4,5,9),true,(63027/200000)⟩⟩, .regular ⟨.polynomial 72,[735, 723, 733, 14, 51],⟨areaIndex (0,2,5),true,(13267/125000)⟩⟩,
   .regular ⟨.polynomial 40,[736, 19, 734, 86, 52],⟨areaIndex (1,2,5),true,(113297/1000000)⟩⟩, .regular ⟨.polynomial 42,[0, 700, 712, 19, 48],⟨areaIndex (1,2,3),true,(56291/500000)⟩⟩,
   .regular ⟨.polynomial 43,[0, 39, 710, 20, 674],⟨areaIndex (2,3,7),true,(108629/1000000)⟩⟩, .regular ⟨.polynomial 1,[1, 57, 22, 702, 644],⟨areaIndex (1,3,9),true,(121117/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(121117/1000000)⟩, ⟨areaIndex (2,3,7),true,(108629/1000000)⟩, ⟨areaIndex (1,2,3),true,(56291/500000)⟩,
   ⟨areaIndex (1,2,5),true,(113297/1000000)⟩, ⟨areaIndex (0,2,5),true,(13267/125000)⟩, ⟨areaIndex (4,5,9),true,(63027/200000)⟩,
   ⟨areaIndex (4,5,7),true,(144253/500000)⟩, ⟨areaIndex (2,8,9),true,(355533/1000000)⟩, ⟨areaIndex (2,5,9),true,(513481/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(14179/40000)⟩, ⟨areaIndex (2,3,8),true,(185739/500000)⟩, ⟨areaIndex (2,3,4),true,(380727/1000000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 59,[17, 710, 725, 14, 54],⟨areaIndex (3,4,8),true,(56469/500000)⟩⟩, .regular ⟨.polynomial 65,[726, 14, 16, 711, 55],⟨areaIndex (4,8,9),true,(2033/15625)⟩⟩,
   .regular ⟨.polynomial 82,[6, 60, 730, 10, 647],⟨areaIndex (0,5,9),true,(1/5)⟩⟩, .regular ⟨.polynomial 78,[12, 685, 11, 689, 53],⟨areaIndex (2,5,8),true,(82803/500000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 686, 11, 695, 50],⟨areaIndex (3,8,9),true,(177983/1000000)⟩⟩, .regular ⟨.polynomial 4,[27, 726, 63, 86, 708, 38, 56],⟨areaIndex (0,3,7),true,(220959/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[24, 718, 707, 27, 22, 8, 59],⟨areaIndex (0,2,7),true,(51369/250000)⟩⟩, .regular ⟨.polynomial 5,[23, 7, 728, 21, 22, 719, 63],⟨areaIndex (4,7,9),true,(166169/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[17, 720, 14, 10, 709, 31, 61],⟨areaIndex (2,5,7),true,(111189/500000)⟩⟩, .regular ⟨.polynomial 60,[67, 726, 17, 721, 712, 41, 654],⟨areaIndex (1,7,9),true,(114463/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[750, 9, 12, 735, 29, 720, 66],⟨areaIndex (2,4,8),true,(1548/15625)⟩⟩, .regular ⟨.polynomial 83,[25, 53, 59, 702, 723, 697, 46],⟨areaIndex (1,5,8),true,(174241/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(174241/1000000)⟩, ⟨areaIndex (2,4,8),true,(1548/15625)⟩, ⟨areaIndex (1,7,9),true,(114463/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(111189/500000)⟩, ⟨areaIndex (4,7,9),true,(166169/1000000)⟩, ⟨areaIndex (0,2,7),true,(51369/250000)⟩,
   ⟨areaIndex (0,3,7),true,(220959/1000000)⟩, ⟨areaIndex (3,8,9),true,(177983/1000000)⟩, ⟨areaIndex (2,5,8),true,(82803/500000)⟩,
   ⟨areaIndex (0,5,9),true,(1/5)⟩, ⟨areaIndex (4,8,9),true,(2033/15625)⟩, ⟨areaIndex (3,4,8),true,(56469/500000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 84,[32, 694, 722, 9, 737, 24, 62],⟨areaIndex (0,1,8),true,(4229/20000)⟩⟩, .regular ⟨.polynomial 71,[24, 87, 714, 71, 14, 18, 64],⟨areaIndex (3,4,7),true,(184019/1000000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 696, 59, 72, 24, 88, 65],⟨areaIndex (3,7,8),true,(155779/1000000)⟩⟩, .regular ⟨.polynomial 8,[38, 736, 743, 5, 753, 45, 71],⟨areaIndex (5,7,9),true,(156269/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[35, 698, 744, 23, 20, 11, 661],⟨areaIndex (0,8,9),true,(36797/200000)⟩⟩, .regular ⟨.polynomial 10,[66, 11, 729],⟨areaIndex (0,1,3),true,(521951/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[5, 743, 728],⟨areaIndex (0,1,4),true,(7949/20000)⟩⟩, .regular ⟨.polynomial 62,[68, 740, 9],⟨areaIndex (0,1,9),true,(83091/200000)⟩⟩,
   .regular ⟨.polynomial 63,[747, 745, 19],⟨areaIndex (0,3,4),true,(149469/500000)⟩⟩, .regular ⟨.polynomial 11,[746, 4, 19],⟨areaIndex (0,4,9),true,(407097/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[734, 70, 8],⟨areaIndex (1,3,4),true,(419989/1000000)⟩⟩, .regular ⟨.polynomial 80,[735, 54, 8],⟨areaIndex (1,3,8),true,(12051/31250)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(12051/31250)⟩, ⟨areaIndex (1,3,4),true,(419989/1000000)⟩, ⟨areaIndex (0,4,9),true,(407097/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(149469/500000)⟩, ⟨areaIndex (0,1,9),true,(83091/200000)⟩, ⟨areaIndex (0,1,4),true,(7949/20000)⟩,
   ⟨areaIndex (0,1,3),true,(521951/1000000)⟩, ⟨areaIndex (0,8,9),true,(36797/200000)⟩, ⟨areaIndex (5,7,9),true,(156269/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(155779/1000000)⟩, ⟨areaIndex (3,4,7),true,(184019/1000000)⟩, ⟨areaIndex (0,1,8),true,(4229/20000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 13,[734, 12, 710],⟨areaIndex (1,4,5),true,(360241/1000000)⟩⟩, .regular ⟨.polynomial 51,[73, 15, 17],⟨areaIndex (1,4,9),true,(211801/500000)⟩⟩,
   .regular ⟨.polynomial 53,[27, 71, 11],⟨areaIndex (2,3,8),true,(93621/250000)⟩⟩, .regular ⟨.polynomial 14,[16, 23, 713],⟨areaIndex (2,4,5),true,(178839/500000)⟩⟩,
   .regular ⟨.polynomial 15,[729, 64, 20],⟨areaIndex (2,4,9),true,(199169/500000)⟩⟩, .regular ⟨.polynomial 16,[20, 65, 13],⟨areaIndex (2,5,9),true,(64727/125000)⟩⟩,
   .regular ⟨.polynomial 64,[721, 25, 712],⟨areaIndex (3,5,9),true,(363983/1000000)⟩⟩, .regular ⟨.polynomial 54,[717, 29, 713],⟨areaIndex (4,5,9),true,(19757/62500)⟩⟩,
   .regular ⟨.polynomial 17,[11],⟨areaIndex (0,1,3),false,(350531/500000)⟩⟩, .regular ⟨.polynomial 17,[15],⟨areaIndex (0,3,4),false,(478049/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[11],⟨areaIndex (0,1,4),false,(580011/1000000)⟩⟩, .regular ⟨.polynomial 18,[16],⟨areaIndex (1,3,4),false,(12051/20000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(12051/20000)⟩, ⟨areaIndex (0,1,4),false,(580011/1000000)⟩, ⟨areaIndex (0,3,4),false,(478049/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(350531/500000)⟩, ⟨areaIndex (4,5,9),true,(19757/62500)⟩, ⟨areaIndex (3,5,9),true,(363983/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(64727/125000)⟩, ⟨areaIndex (2,4,9),true,(199169/500000)⟩, ⟨areaIndex (2,4,5),true,(178839/500000)⟩,
   ⟨areaIndex (2,3,8),true,(93621/250000)⟩, ⟨areaIndex (1,4,9),true,(211801/500000)⟩, ⟨areaIndex (1,4,5),true,(360241/1000000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 19,[7],⟨areaIndex (2,4,5),false,(300831/500000)⟩⟩, .regular ⟨.polynomial 20,[5],⟨areaIndex (2,5,9),false,(42743/62500)⟩⟩,
   .regular ⟨.polynomial 20,[8],⟨areaIndex (4,5,9),false,(60273/125000)⟩⟩, .support 67 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [20, 76] ⟨areaIndex (0,1,7),true,(213267/1000000)⟩,
   .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [56, 5] ⟨areaIndex (1,4,7),true,(36531/250000)⟩, .regular ⟨.polynomial 23,[13],⟨areaIndex (2,3,4),false,(321161/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 752, 767, 29, 46, 45, 5],⟨areaIndex (2,5,8),false,(74707/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 753, 768, 30, 36, 760, 744],⟨areaIndex (2,7,8),true,(55517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 754, 769, 31, 23, 21],⟨areaIndex (3,4,8),true,(57637/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 755, 770, 32, 23, 19],⟨areaIndex (4,8,9),true,(26639/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[726, 36, 767, 6, 768, 34, 728],⟨areaIndex (5,7,8),true,(103163/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[726, 83, 768, 40, 775, 69, 16],⟨areaIndex (3,5,7),true,(363181/1000000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(363181/1000000)⟩, ⟨areaIndex (5,7,8),true,(103163/1000000)⟩, ⟨areaIndex (4,8,9),true,(26639/200000)⟩,
   ⟨areaIndex (3,4,8),true,(57637/500000)⟩, ⟨areaIndex (2,7,8),true,(55517/500000)⟩, ⟨areaIndex (2,5,8),false,(74707/200000)⟩,
   ⟨areaIndex (2,3,4),false,(321161/500000)⟩, ⟨areaIndex (1,4,7),true,(36531/250000)⟩, ⟨areaIndex (0,1,7),true,(213267/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(60273/125000)⟩, ⟨areaIndex (2,5,9),false,(42743/62500)⟩, ⟨areaIndex (2,4,5),false,(300831/500000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[727, 84, 769, 41, 775, 21, 43],⟨areaIndex (3,7,8),true,(155881/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 4, 774, 776, 16, 13],⟨areaIndex (1,3,8),false,(545513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 5, 775, 777, 771, 80, 42],⟨areaIndex (7,8,9),true,(26839/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[15, 37, 10, 763, 766, 754, 22],⟨areaIndex (2,7,9),true,(140127/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[16, 38, 11, 764, 16],⟨areaIndex (3,4,7),false,(181713/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[729, 5, 85, 765, 55, 75],⟨areaIndex (2,3,7),true,(1701/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 85, 766, 792, 782, 776],⟨areaIndex (0,5,7),true,(139661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[13, 41, 756, 1, 58, 78, 30],⟨areaIndex (1,5,7),true,(246787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[14, 42, 757, 2, 84, 32, 766],⟨areaIndex (1,7,8),true,(13849/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[19, 41, 5, 48, 760, 26],⟨areaIndex (3,7,9),true,(95829/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[19, 740, 12, 744, 39, 796, 38],⟨areaIndex (0,1,8),true,(26739/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 741, 13, 745, 75, 4, 780],⟨areaIndex (0,7,8),true,(38259/250000)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(38259/250000)⟩, ⟨areaIndex (0,1,8),true,(26739/125000)⟩, ⟨areaIndex (3,7,9),true,(95829/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(13849/100000)⟩, ⟨areaIndex (1,5,7),true,(246787/1000000)⟩, ⟨areaIndex (0,5,7),true,(139661/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(1701/15625)⟩, ⟨areaIndex (3,4,7),false,(181713/500000)⟩, ⟨areaIndex (2,7,9),true,(140127/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(26839/250000)⟩, ⟨areaIndex (1,3,8),false,(545513/1000000)⟩, ⟨areaIndex (3,7,8),true,(155881/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[21, 742, 14, 746, 32, 30],⟨areaIndex (2,5,8),true,(84429/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 14],⟨areaIndex (1,3,5),true,(748503/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[18, 15],⟨areaIndex (2,3,5),true,(721047/1000000)⟩⟩, .regular ⟨.polynomial 27,[4, 788, 773],⟨areaIndex (0,1,4),true,(49989/125000)⟩⟩,
   .regular ⟨.polynomial 55,[57, 58, 10],⟨areaIndex (0,2,3),true,(535299/1000000)⟩⟩, .regular ⟨.polynomial 30,[58, 786, 13],⟨areaIndex (0,2,9),true,(438603/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[791, 6, 750],⟨areaIndex (0,4,7),true,(84759/250000)⟩⟩, .regular ⟨.polynomial 57,[792, 50, 21],⟨areaIndex (0,4,9),true,(20509/50000)⟩⟩,
   .regular ⟨.polynomial 32,[780, 27, 54],⟨areaIndex (1,3,4),true,(423143/1000000)⟩⟩, .regular ⟨.polynomial 69,[28, 59, 61],⟨areaIndex (1,4,9),true,(106689/250000)⟩⟩,
   .regular ⟨.polynomial 81,[14, 60, 54],⟨areaIndex (1,5,9),true,(517519/1000000)⟩⟩, .regular ⟨.polynomial 58,[17, 772, 57],⟨areaIndex (2,3,4),true,(385883/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(385883/1000000)⟩, ⟨areaIndex (1,5,9),true,(517519/1000000)⟩, ⟨areaIndex (1,4,9),true,(106689/250000)⟩,
   ⟨areaIndex (1,3,4),true,(423143/1000000)⟩, ⟨areaIndex (0,4,9),true,(20509/50000)⟩, ⟨areaIndex (0,4,7),true,(84759/250000)⟩,
   ⟨areaIndex (0,2,9),true,(438603/1000000)⟩, ⟨areaIndex (0,2,3),true,(535299/1000000)⟩, ⟨areaIndex (0,1,4),true,(49989/125000)⟩,
   ⟨areaIndex (2,3,5),true,(721047/1000000)⟩, ⟨areaIndex (1,3,5),true,(748503/1000000)⟩, ⟨areaIndex (2,5,8),true,(84429/500000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 74,[18, 28, 23],⟨areaIndex (2,3,8),true,(375779/1000000)⟩⟩, .regular ⟨.polynomial 34,[62, 12, 759],⟨areaIndex (2,4,5),true,(36093/100000)⟩⟩,
   .regular ⟨.polynomial 36,[65, 22, 58],⟨areaIndex (2,5,9),true,(259387/500000)⟩⟩, .regular ⟨.polynomial 37,[31, 23, 24],⟨areaIndex (2,8,9),true,(358517/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[762, 760, 29],⟨areaIndex (4,5,7),true,(289163/1000000)⟩⟩, .regular ⟨.polynomial 70,[763, 31, 759],⟨areaIndex (4,5,9),true,(63839/200000)⟩⟩,
   .regular ⟨.polynomial 72,[818, 806, 816, 13, 45],⟨areaIndex (0,2,5),true,(108021/1000000)⟩⟩, .regular ⟨.polynomial 40,[819, 17, 817, 81, 46],⟨areaIndex (1,2,5),true,(114227/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[0, 783, 795, 17, 42],⟨areaIndex (1,2,3),true,(56793/500000)⟩⟩, .regular ⟨.polynomial 43,[0, 33, 793, 18, 757],⟨areaIndex (2,3,7),true,(13673/125000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 51, 20, 785, 727],⟨areaIndex (1,3,9),true,(12233/100000)⟩⟩, .regular ⟨.polynomial 65,[808, 13, 15, 793, 48],⟨areaIndex (4,8,9),true,(26839/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(26839/200000)⟩, ⟨areaIndex (1,3,9),true,(12233/100000)⟩, ⟨areaIndex (2,3,7),true,(13673/125000)⟩,
   ⟨areaIndex (1,2,3),true,(56793/500000)⟩, ⟨areaIndex (1,2,5),true,(114227/1000000)⟩, ⟨areaIndex (0,2,5),true,(108021/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(63839/200000)⟩, ⟨areaIndex (4,5,7),true,(289163/1000000)⟩, ⟨areaIndex (2,8,9),true,(358517/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(259387/500000)⟩, ⟨areaIndex (2,4,5),true,(36093/100000)⟩, ⟨areaIndex (2,3,8),true,(375779/1000000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 82,[5, 53, 812, 9, 729],⟨areaIndex (0,5,9),true,(12683/62500)⟩⟩, .regular ⟨.polynomial 75,[12, 767, 9, 776, 42],⟨areaIndex (3,8,9),true,(182819/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[19, 3, 807, 17, 18, 798, 53],⟨areaIndex (4,7,9),true,(21213/125000)⟩⟩, .regular ⟨.polynomial 6,[13, 799, 10, 6, 788, 25, 51],⟨areaIndex (2,5,7),true,(14109/62500)⟩⟩,
   .regular ⟨.polynomial 60,[57, 805, 13, 800, 791, 32, 733],⟨areaIndex (1,7,9),true,(57909/500000)⟩⟩, .regular ⟨.polynomial 86,[24, 771, 792, 811, 23, 780, 46],⟨areaIndex (0,3,9),true,(265629/1000000)⟩⟩,
   .regular ⟨.polynomial 83,[21, 43, 49, 781, 802, 776, 37],⟨areaIndex (1,5,8),true,(36261/200000)⟩⟩, .regular ⟨.polynomial 84,[27, 773, 801, 6, 816, 20, 52],⟨areaIndex (0,1,8),true,(108043/500000)⟩⟩,
   .regular ⟨.polynomial 71,[20, 76, 793, 61, 10, 14, 54],⟨areaIndex (3,4,7),true,(7549/40000)⟩⟩, .regular ⟨.polynomial 8,[31, 814, 821, 4, 831, 35, 60],⟨areaIndex (5,7,9),true,(158097/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[29, 776, 822, 18, 15, 8, 739],⟨areaIndex (0,8,9),true,(186943/1000000)⟩⟩, .regular ⟨.polynomial 85,[3, 820, 805],⟨areaIndex (0,1,4),true,(201043/500000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(201043/500000)⟩, ⟨areaIndex (0,8,9),true,(186943/1000000)⟩, ⟨areaIndex (5,7,9),true,(158097/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(7549/40000)⟩, ⟨areaIndex (0,1,8),true,(108043/500000)⟩, ⟨areaIndex (1,5,8),true,(36261/200000)⟩,
   ⟨areaIndex (0,3,9),true,(265629/1000000)⟩, ⟨areaIndex (1,7,9),true,(57909/500000)⟩, ⟨areaIndex (2,5,7),true,(14109/62500)⟩,
   ⟨areaIndex (4,7,9),true,(21213/125000)⟩, ⟨areaIndex (3,8,9),true,(182819/1000000)⟩, ⟨areaIndex (0,5,9),true,(12683/62500)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 62,[56, 817, 7],⟨areaIndex (0,1,9),true,(84417/200000)⟩⟩, .regular ⟨.polynomial 12,[809, 56, 4],⟨areaIndex (1,3,4),true,(427849/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[808, 7, 784],⟨areaIndex (1,4,5),true,(73461/200000)⟩⟩, .regular ⟨.polynomial 15,[800, 47, 12],⟨areaIndex (2,4,9),true,(402831/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[791, 14, 782],⟨areaIndex (3,5,9),true,(368819/1000000)⟩⟩, .regular ⟨.polynomial 54,[787, 17, 783],⟨areaIndex (4,5,9),true,(64039/200000)⟩⟩,
   .regular ⟨.polynomial 18,[4],⟨areaIndex (0,1,4),false,(572151/1000000)⟩⟩, .regular ⟨.polynomial 18,[7],⟨areaIndex (1,3,4),false,(298957/500000)⟩⟩,
   .regular ⟨.polynomial 19,[4],⟨areaIndex (2,4,5),false,(597169/1000000)⟩⟩, .regular ⟨.polynomial 20,[3],⟨areaIndex (2,5,9),false,(135961/200000)⟩⟩,
   .support 68 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [39, 3] ⟨areaIndex (1,4,7),true,(149417/1000000)⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[3, 14, 0, 819, 822, 810, 7],⟨areaIndex (2,7,9),true,(141191/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(141191/1000000)⟩, ⟨areaIndex (1,4,7),true,(149417/1000000)⟩, ⟨areaIndex (2,5,9),false,(135961/200000)⟩,
   ⟨areaIndex (2,4,5),false,(597169/1000000)⟩, ⟨areaIndex (1,3,4),false,(298957/500000)⟩, ⟨areaIndex (0,1,4),false,(572151/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(64039/200000)⟩, ⟨areaIndex (3,5,9),true,(368819/1000000)⟩, ⟨areaIndex (2,4,9),true,(402831/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(73461/200000)⟩, ⟨areaIndex (1,3,4),true,(427849/1000000)⟩, ⟨areaIndex (0,1,9),true,(84417/200000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[2, 14, 0, 20, 811, 7],⟨areaIndex (3,7,9),true,(98229/1000000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(98229/1000000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(84417/200000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(265629/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,8,9),true,(186943/1000000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,3,4),false,(298957/500000)⟩, ⟨areaIndex (1,3,5),true,(748503/1000000)⟩, ⟨areaIndex (1,4,5),true,(73461/200000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),false,(597169/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(14109/62500)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(368819/1000000)⟩, ⟨areaIndex (3,7,9),true,(98229/1000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb26 := replayFast_sound hs hx hr hb25 steps25_checked
  have hb27 := replayFast_sound hs hx hr hb26 steps26_checked
  have hb28 := replayFast_sound hs hx hr hb27 steps27_checked
  have hb29 := replayFast_sound hs hx hr hb28 steps28_checked
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  have hb53 := replayFast_sound hs hx hr hb52 steps52_checked
  have hb54 := replayFast_sound hs hx hr hb53 steps53_checked
  have hb55 := replayFast_sound hs hx hr hb54 steps54_checked
  have hb56 := replayFast_sound hs hx hr hb55 steps55_checked
  have hb57 := replayFast_sound hs hx hr hb56 steps56_checked
  have hb58 := replayFast_sound hs hx hr hb57 steps57_checked
  have hb59 := replayFast_sound hs hx hr hb58 steps58_checked
  have hb60 := replayFast_sound hs hx hr hb59 steps59_checked
  have hb61 := replayFast_sound hs hx hr hb60 steps60_checked
  have hb62 := replayFast_sound hs hx hr hb61 steps61_checked
  have hb63 := replayFast_sound hs hx hr hb62 steps62_checked
  have hb64 := replayFast_sound hs hx hr hb63 steps63_checked
  have hb65 := replayFast_sound hs hx hr hb64 steps64_checked
  have hb66 := replayFast_sound hs hx hr hb65 steps65_checked
  have hsub : exported.all (state65.contains) = true := by decide +kernel
  intro e he
  exact hb66 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage0
