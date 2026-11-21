module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpmpmppppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((216331/1000000),(721/1000)), ((7417/62500),(589857/1000000)), ((93/250),(110193/125000)), ((42209/100000),(907/1000)), ((162329/1000000),(160911/200000)), ((130139/250000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((344567/1000000),(218721/250000)), ((121907/1000000),(5743/10000)), ((7417/62500),(689219/1000000)), ((338191/1000000),(223991/250000)), ((71/100),(1)), ((60951/500000),(565151/1000000))]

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
  [⟨areaIndex (3,5,9),false,(203017/250000)⟩, ⟨areaIndex (2,5,9),false,(209559043/250000000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩,
   ⟨areaIndex (2,3,4),false,(818171597/1000000000)⟩, ⟨areaIndex (1,4,5),false,(160911/200000)⟩, ⟨areaIndex (1,3,5),false,(61810219/62500000)⟩,
   ⟨areaIndex (1,3,4),false,(86290081687/100000000000)⟩, ⟨areaIndex (0,3,5),false,(783669/1000000)⟩, ⟨areaIndex (0,2,9),false,(165756043/250000000)⟩,
   ⟨areaIndex (0,1,9),false,(43906567967/62500000000)⟩, ⟨areaIndex (0,1,5),false,(462252645333/1000000000000)⟩, ⟨areaIndex (0,1,3),false,(415356701/500000000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(279/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(279/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(73218337/250000000)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (203017/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (209559043/250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (818171597/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (160911/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (61810219/62500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (86290081687/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (783669/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (165756043/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (43906567967/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (462252645333/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (73218337/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .six 0 7 2 3 5 9

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .six 0 9 2 3 4 7

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .six 1 3 0 4 7 9

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .six 1 3 0 5 7 9

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 4 5 7

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .six 1 4 3 5 8 9

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .six 2 4 1 3 5 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 4 7 1 2 3 5

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 5 9 2 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 7 9 0 1 3 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 8 9 0 2 3 5

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .affine (0,1,3,7)

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .affine (0,4,8,9)

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .affine (1,4,5,8)

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .affine (2,3,4,7)

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (2,4,5,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,5,7,9)

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (3,5,8,9)

def clause22 : Clause := [(relation22.index facts false).getD []]

def terms23 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause23 : Clause := [(terms23.index facts).getD []]

theorem clause23_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause23).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms23 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms23,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms24 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms25 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((439049/500000),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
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

def terms29 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,1,3) 7

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .fan (0,1,4) 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .fan (0,1,9) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,2,4) 8

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,9) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,4,7) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,3,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,5,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨5,1,3,7,8⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,0,1,2,4⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 1 3 0 2 4 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 3 5 2 4 8 9

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .affine (0,2,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,4,7)

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (1,4,7,9)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (2,4,7,9)

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (4,5,8,9)

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .fan (0,2,3) 7

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .fan (0,3,4) 8

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .fan (0,4,9) 8

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (2,3,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .six 1 7 2 3 5 9

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .six 2 4 3 5 8 9

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,1,7,9)

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .affine (0,3,4,8)

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (2,3,7,8)

def clause69 : Clause := [(relation69.index facts false).getD []]

def terms70 : SignedPoly := [((-1),[(0,4,7),(0,1,4)]), ((1023/1000),[(0,4,7)]), ((-1023/1000),[(1,4,7)])]

def clause70 : Clause := [(terms70.index facts).getD []]

theorem clause70_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause70).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms70 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 1) (e := 0) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms70,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation71 : Relation := .fan (1,4,9) 7

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨5,2,3,7,8⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((-1),[(0,1,4),(0,4,7)]), ((-1023/1000),[(0,1,4)]), ((1023/1000),[(0,1,7)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 1) (c := 2) (d := 7) (e := 4) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation75 : Relation := .plucker ⟨1,0,2,4,7⟩

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (2,3,8) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .fan (4,5,9) 8

def clause77 : Clause := [(relation77.index facts true).getD []]

def relation78 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .plucker ⟨8,2,3,5,9⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 4 8 0 1 2 3

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,2,4,8)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .fan (1,5,9) 7

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .six 5 8 1 3 4 7

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .six 5 9 0 1 4 8

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (0,1,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .six 5 9 2 3 7 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .affine (1,3,7,8)

def clause88 : Clause := [(relation88.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   clause23_holds S hbox hs,
   clause24_holds S hbox hs,
   clause25_holds S hbox hs,
   clause26_holds S hbox hs,
   clause27_holds S hbox hs,
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   clause70_holds S hs,
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hs,
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[64, 19, 58, 31, 2],⟨areaIndex (0,3,9),true,(27879/250000)⟩⟩, .regular ⟨.polynomial 1,[51, 20, 44, 32, 3],⟨areaIndex (1,3,9),true,(93731/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[64, 21, 60, 29, 4],⟨areaIndex (0,5,9),true,(107507/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 15, 41, 23, 3],⟨areaIndex (1,5,8),true,(11143/100000)⟩⟩,
   .regular ⟨.polynomial 4,[38, 16, 31, 24, 4],⟨areaIndex (2,5,8),true,(11143/100000)⟩⟩, .regular ⟨.polynomial 5,[39, 56, 24, 66, 36, 58, 6],⟨areaIndex (0,3,7),true,(118269/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[41, 57, 35, 5, 39, 60, 14],⟨areaIndex (3,4,7),true,(9391/100000)⟩⟩, .regular ⟨.polynomial 7,[63, 5, 58, 51, 61, 49, 18],⟨areaIndex (4,7,9),true,(93949/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[61, 6, 59, 51, 5, 50, 19],⟨areaIndex (5,7,9),true,(100223/1000000)⟩⟩, .regular ⟨.polynomial 9,[39, 51, 26, 59, 38, 52, 15],⟨areaIndex (2,5,7),true,(26987/200000)⟩⟩,
   .regular ⟨.polynomial 10,[30, 49, 22, 54, 29, 50, 14],⟨areaIndex (3,8,9),true,(387/4000)⟩⟩, .regular ⟨.polynomial 11,[54, 40, 32, 60, 53, 41, 14],⟨areaIndex (1,5,7),true,(17789/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(17789/125000)⟩, ⟨areaIndex (3,8,9),true,(387/4000)⟩, ⟨areaIndex (2,5,7),true,(26987/200000)⟩,
   ⟨areaIndex (5,7,9),true,(100223/1000000)⟩, ⟨areaIndex (4,7,9),true,(93949/1000000)⟩, ⟨areaIndex (3,4,7),true,(9391/100000)⟩,
   ⟨areaIndex (0,3,7),true,(118269/1000000)⟩, ⟨areaIndex (2,5,8),true,(11143/100000)⟩, ⟨areaIndex (1,5,8),true,(11143/100000)⟩,
   ⟨areaIndex (0,5,9),true,(107507/1000000)⟩, ⟨areaIndex (1,3,9),true,(93731/1000000)⟩, ⟨areaIndex (0,3,9),true,(27879/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[62, 29, 55, 41, 60, 5, 14],⟨areaIndex (1,4,7),true,(51389/500000)⟩⟩, .regular ⟨.polynomial 13,[48, 4, 42, 32, 46, 28, 14],⟨areaIndex (3,4,7),true,(47633/500000)⟩⟩,
   .regular ⟨.polynomial 14,[57, 65, 72, 50, 81, 32, 25],⟨areaIndex (5,7,9),true,(5967/50000)⟩⟩, .regular ⟨.polynomial 15,[79, 27, 73, 40, 77, 4, 17],⟨areaIndex (0,8,9),true,(118163/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[82, 10, 58],⟨areaIndex (0,1,3),true,(304269/1000000)⟩⟩, .regular ⟨.polynomial 17,[72, 1, 30],⟨areaIndex (0,4,9),true,(304163/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[58, 14, 34],⟨areaIndex (1,4,5),true,(29743/100000)⟩⟩, .regular ⟨.polynomial 19,[52, 48, 5],⟨areaIndex (2,3,4),true,(140633/500000)⟩⟩,
   .regular ⟨.polynomial 20,[48, 15, 36],⟨areaIndex (2,4,5),true,(29743/100000)⟩⟩, .regular ⟨.polynomial 21,[11, 47, 6],⟨areaIndex (2,5,9),true,(13891/40000)⟩⟩,
   .regular ⟨.polynomial 22,[42, 11, 34],⟨areaIndex (3,5,9),true,(1131/4000)⟩⟩, .regular ⟨.polynomial 23,[82],⟨areaIndex (0,1,3),false,(721/1000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(721/1000)⟩, ⟨areaIndex (3,5,9),true,(1131/4000)⟩, ⟨areaIndex (2,5,9),true,(13891/40000)⟩,
   ⟨areaIndex (2,4,5),true,(29743/100000)⟩, ⟨areaIndex (2,3,4),true,(140633/500000)⟩, ⟨areaIndex (1,4,5),true,(29743/100000)⟩,
   ⟨areaIndex (0,4,9),true,(304163/1000000)⟩, ⟨areaIndex (0,1,3),true,(304269/1000000)⟩, ⟨areaIndex (0,8,9),true,(118163/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(5967/50000)⟩, ⟨areaIndex (3,4,7),true,(47633/500000)⟩, ⟨areaIndex (1,4,7),true,(51389/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[7],⟨areaIndex (0,3,4),false,(695731/1000000)⟩⟩, .regular ⟨.polynomial 24,[93],⟨areaIndex (1,3,4),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (2,4,9),false,(70257/100000)⟩⟩, .regular ⟨.polynomial 26,[42],⟨areaIndex (2,5,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(26109/40000)⟩⟩, .regular ⟨.polynomial 27,[53],⟨areaIndex (3,5,9),false,(392549/500000)⟩⟩,
   .regular ⟨.polynomial 28,[54],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 28,[65],⟨areaIndex (3,4,5),false,(153/500)⟩⟩,
   .regular ⟨.polynomial 29,[12],⟨areaIndex (2,4,5),false,(359367/500000)⟩⟩, .regular ⟨.polynomial 29,[12],⟨areaIndex (2,3,4),false,(70257/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 76, 28, 100, 94, 79, 65],⟨areaIndex (2,7,9),true,(116991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[43, 0, 86, 96, 94, 15, 57],⟨areaIndex (3,4,7),true,(152227/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(152227/1000000)⟩, ⟨areaIndex (2,7,9),true,(116991/1000000)⟩, ⟨areaIndex (2,3,4),false,(70257/100000)⟩,
   ⟨areaIndex (2,4,5),false,(359367/500000)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (3,5,9),false,(392549/500000)⟩, ⟨areaIndex (4,5,9),false,(26109/40000)⟩, ⟨areaIndex (2,5,9),false,(721/1000)⟩,
   ⟨areaIndex (2,4,9),false,(70257/100000)⟩, ⟨areaIndex (1,3,4),false,(721/1000)⟩, ⟨areaIndex (0,3,4),false,(695731/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[44, 1, 87, 97, 94, 70, 13],⟨areaIndex (3,5,7),true,(42217/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[45, 2, 88, 98, 94, 69, 26],⟨areaIndex (3,7,8),true,(23923/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,8, true⟩,[46, 3, 89, 99, 90, 33, 50],⟨areaIndex (5,7,8),true,(19117/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[14, 62, 94, 96, 15, 13],⟨areaIndex (1,3,8),false,(624623/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,7,9, false⟩,[47, 60, 92, 97, 91, 58, 25],⟨areaIndex (7,8,9),true,(769/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,1,4, false⟩,[46, 4, 29, 83, 15, 22],⟨areaIndex (1,4,7),false,(94751/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[47, 5, 30, 84, 92, 76],⟨areaIndex (2,3,7),true,(48511/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[3, 5, 80, 85, 110, 101, 95],⟨areaIndex (0,5,7),true,(120693/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 6, 81, 86, 89, 75, 69],⟨areaIndex (2,7,9),true,(120693/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[49, 61, 41, 85, 92, 74, 35],⟨areaIndex (2,7,8),true,(97847/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[12, 10, 75, 3, 94, 89, 27],⟨areaIndex (1,5,7),true,(40157/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[13, 11, 76, 4, 93, 88, 87],⟨areaIndex (1,7,8),true,(117621/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(117621/1000000)⟩, ⟨areaIndex (1,5,7),true,(40157/200000)⟩, ⟨areaIndex (2,7,8),true,(97847/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(120693/1000000)⟩, ⟨areaIndex (0,5,7),true,(120693/1000000)⟩, ⟨areaIndex (2,3,7),true,(48511/500000)⟩,
   ⟨areaIndex (1,4,7),false,(94751/250000)⟩, ⟨areaIndex (7,8,9),true,(769/8000)⟩, ⟨areaIndex (1,3,8),false,(624623/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(19117/200000)⟩, ⟨areaIndex (3,7,8),true,(23923/200000)⟩, ⟨areaIndex (3,5,7),true,(42217/125000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[14, 12, 77, 5, 17, 72],⟨areaIndex (3,5,7),false,(162211/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[15, 13, 78, 6, 16, 17],⟨areaIndex (4,5,7),false,(282423/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[17, 66, 45, 78, 81, 72, 27],⟨areaIndex (3,8,9),true,(7347/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 43, 6, 80, 120, 119, 116],⟨areaIndex (0,1,7),true,(149573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[22, 64, 1, 72, 86, 30],⟨areaIndex (2,5,8),true,(24669/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[3, 14, 67, 69, 75, 30, 71],⟨areaIndex (3,8,9),true,(124241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 66, 67, 70, 122, 121, 119],⟨areaIndex (0,1,8),true,(73001/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 67, 68, 71, 118, 117, 115],⟨areaIndex (0,2,8),true,(73001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 68, 69, 72, 112, 12, 107],⟨areaIndex (0,7,8),true,(61723/500000)⟩⟩, .regular ⟨.polynomial 30,[9, 18],⟨areaIndex (1,3,5),true,(90007/125000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 19],⟨areaIndex (2,3,5),true,(350141/500000)⟩⟩, .regular ⟨.polynomial 32,[7, 53, 101],⟨areaIndex (0,1,3),true,(180421/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(180421/500000)⟩, ⟨areaIndex (2,3,5),true,(350141/500000)⟩, ⟨areaIndex (1,3,5),true,(90007/125000)⟩,
   ⟨areaIndex (0,7,8),true,(61723/500000)⟩, ⟨areaIndex (0,2,8),true,(73001/500000)⟩, ⟨areaIndex (0,1,8),true,(73001/500000)⟩,
   ⟨areaIndex (3,8,9),true,(124241/1000000)⟩, ⟨areaIndex (2,5,8),true,(24669/200000)⟩, ⟨areaIndex (0,1,7),true,(149573/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(7347/62500)⟩, ⟨areaIndex (4,5,7),false,(282423/500000)⟩, ⟨areaIndex (3,5,7),false,(162211/250000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 33,[5, 115, 100],⟨areaIndex (0,1,4),true,(166001/500000)⟩⟩, .regular ⟨.polynomial 34,[9, 112, 97],⟨areaIndex (0,1,9),true,(335573/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 117, 90],⟨areaIndex (0,2,4),true,(166001/500000)⟩⟩, .regular ⟨.polynomial 36,[124, 114, 18],⟨areaIndex (0,2,9),true,(306693/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[119, 7, 78],⟨areaIndex (0,4,7),true,(154723/500000)⟩⟩, .regular ⟨.polynomial 38,[107, 52, 29],⟨areaIndex (1,3,4),true,(69601/200000)⟩⟩,
   .regular ⟨.polynomial 39,[108, 18, 28],⟨areaIndex (1,3,8),true,(82559/250000)⟩⟩, .regular ⟨.polynomial 40,[95, 14, 83],⟨areaIndex (2,4,5),true,(61869/200000)⟩⟩,
   .regular ⟨.polynomial 41,[97, 23, 60],⟨areaIndex (2,4,9),true,(153821/500000)⟩⟩, .regular ⟨.polynomial 42,[59, 24, 54],⟨areaIndex (2,5,9),true,(46871/125000)⟩⟩,
   .regular ⟨.polynomial 43,[24, 25, 29],⟨areaIndex (2,8,9),true,(62933/200000)⟩⟩, .regular ⟨.polynomial 44,[91, 17, 83],⟨areaIndex (3,5,9),true,(310241/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(310241/1000000)⟩, ⟨areaIndex (2,8,9),true,(62933/200000)⟩, ⟨areaIndex (2,5,9),true,(46871/125000)⟩,
   ⟨areaIndex (2,4,9),true,(153821/500000)⟩, ⟨areaIndex (2,4,5),true,(61869/200000)⟩, ⟨areaIndex (1,3,8),true,(82559/250000)⟩,
   ⟨areaIndex (1,3,4),true,(69601/200000)⟩, ⟨areaIndex (0,4,7),true,(154723/500000)⟩, ⟨areaIndex (0,2,9),true,(306693/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(166001/500000)⟩, ⟨areaIndex (0,1,9),true,(335573/1000000)⟩, ⟨areaIndex (0,1,4),true,(166001/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[88, 86, 33],⟨areaIndex (4,5,7),true,(56317/200000)⟩⟩, .regular ⟨.polynomial 46,[142, 15, 140, 123, 49],⟨areaIndex (1,2,5),true,(52437/500000)⟩⟩,
   .regular ⟨.polynomial 47,[136, 105, 10, 15, 46],⟨areaIndex (0,2,3),true,(2479/8000)⟩⟩, .regular ⟨.polynomial 48,[1, 106, 120, 16, 47],⟨areaIndex (1,2,3),true,(20771/200000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 39, 118, 17, 81],⟨areaIndex (2,3,7),true,(2533/25000)⟩⟩, .regular ⟨.polynomial 1,[1, 5, 19, 108, 46],⟨areaIndex (1,3,9),true,(21871/200000)⟩⟩,
   .regular ⟨.polynomial 50,[145, 19, 136, 4, 83],⟨areaIndex (0,2,5),true,(95439/1000000)⟩⟩, .regular ⟨.polynomial 51,[21, 40, 32, 99, 30],⟨areaIndex (1,5,8),true,(67427/500000)⟩⟩,
   .regular ⟨.polynomial 4,[21, 92, 10, 100, 50],⟨areaIndex (2,5,8),true,(12737/100000)⟩⟩, .regular ⟨.polynomial 52,[29, 110, 16, 128, 39],⟨areaIndex (0,2,7),true,(56317/500000)⟩⟩,
   .regular ⟨.polynomial 5,[23, 133, 10, 0, 113, 38, 54],⟨areaIndex (0,3,7),true,(154361/1000000)⟩⟩, .regular ⟨.polynomial 53,[20, 125, 112, 23, 18, 7, 57],⟨areaIndex (0,2,7),true,(133941/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(133941/1000000)⟩, ⟨areaIndex (0,3,7),true,(154361/1000000)⟩, ⟨areaIndex (0,2,7),true,(56317/500000)⟩,
   ⟨areaIndex (2,5,8),true,(12737/100000)⟩, ⟨areaIndex (1,5,8),true,(67427/500000)⟩, ⟨areaIndex (0,2,5),true,(95439/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(21871/200000)⟩, ⟨areaIndex (2,3,7),true,(2533/25000)⟩, ⟨areaIndex (1,2,3),true,(20771/200000)⟩,
   ⟨areaIndex (0,2,3),true,(2479/8000)⟩, ⟨areaIndex (1,2,5),true,(52437/500000)⟩, ⟨areaIndex (4,5,7),true,(56317/200000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 7,[19, 6, 135, 18, 66, 126, 60],⟨areaIndex (4,7,9),true,(26211/200000)⟩⟩, .regular ⟨.polynomial 9,[17, 127, 12, 9, 114, 27, 59],⟨areaIndex (2,5,7),true,(8667/50000)⟩⟩,
   .regular ⟨.polynomial 54,[114, 14, 15, 110, 17, 106, 55],⟨areaIndex (4,8,9),true,(95619/1000000)⟩⟩, .regular ⟨.polynomial 12,[11, 14, 29, 116, 13, 51, 56],⟨areaIndex (1,4,7),true,(4947/40000)⟩⟩,
   .regular ⟨.polynomial 14,[30, 139, 146, 124, 155, 106, 64],⟨areaIndex (5,7,9),true,(140861/1000000)⟩⟩, .regular ⟨.polynomial 15,[14, 101, 147, 18, 10, 35, 58],⟨areaIndex (0,8,9),true,(141639/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[38, 7, 132],⟨areaIndex (0,1,3),true,(198467/500000)⟩⟩, .regular ⟨.polynomial 55,[7, 142, 46],⟨areaIndex (0,2,9),true,(173817/500000)⟩⟩,
   .regular ⟨.polynomial 17,[147, 2, 5],⟨areaIndex (0,4,9),true,(165129/500000)⟩⟩, .regular ⟨.polynomial 56,[135, 5, 57],⟨areaIndex (1,3,4),true,(184451/500000)⟩⟩,
   .regular ⟨.polynomial 18,[134, 14, 110],⟨areaIndex (1,4,5),true,(160427/500000)⟩⟩, .regular ⟨.polynomial 57,[7, 131, 10],⟨areaIndex (1,4,9),true,(34773/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(34773/100000)⟩, ⟨areaIndex (1,4,5),true,(160427/500000)⟩, ⟨areaIndex (1,3,4),true,(184451/500000)⟩,
   ⟨areaIndex (0,4,9),true,(165129/500000)⟩, ⟨areaIndex (0,2,9),true,(173817/500000)⟩, ⟨areaIndex (0,1,3),true,(198467/500000)⟩,
   ⟨areaIndex (0,8,9),true,(141639/1000000)⟩, ⟨areaIndex (5,7,9),true,(140861/1000000)⟩, ⟨areaIndex (1,4,7),true,(4947/40000)⟩,
   ⟨areaIndex (4,8,9),true,(95619/1000000)⟩, ⟨areaIndex (2,5,7),true,(8667/50000)⟩, ⟨areaIndex (4,7,9),true,(26211/200000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 19,[19, 125, 60],⟨areaIndex (2,3,4),true,(346547/1000000)⟩⟩, .regular ⟨.polynomial 20,[125, 16, 113],⟨areaIndex (2,4,5),true,(31337/100000)⟩⟩,
   .regular ⟨.polynomial 58,[127, 53, 13],⟨areaIndex (2,4,9),true,(86187/250000)⟩⟩, .regular ⟨.polynomial 21,[13, 54, 10],⟨areaIndex (2,5,9),true,(217447/500000)⟩⟩,
   .regular ⟨.polynomial 59,[116, 13, 112],⟨areaIndex (4,5,9),true,(281619/1000000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,3,4),false,(301533/500000)⟩⟩,
   .regular ⟨.polynomial 24,[8],⟨areaIndex (0,1,4),false,(315549/500000)⟩⟩, .regular ⟨.polynomial 24,[42],⟨areaIndex (1,3,4),false,(333999/500000)⟩⟩,
   .regular ⟨.polynomial 25,[6],⟨areaIndex (2,4,9),false,(68663/100000)⟩⟩, .regular ⟨.polynomial 26,[4],⟨areaIndex (2,5,9),false,(718381/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[6],⟨areaIndex (4,5,9),false,(282553/500000)⟩⟩, .regular ⟨.polynomial 28,[48],⟨areaIndex (3,4,5),false,(149859/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(149859/500000)⟩, ⟨areaIndex (4,5,9),false,(282553/500000)⟩, ⟨areaIndex (2,5,9),false,(718381/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(68663/100000)⟩, ⟨areaIndex (1,3,4),false,(333999/500000)⟩, ⟨areaIndex (0,1,4),false,(315549/500000)⟩,
   ⟨areaIndex (0,3,4),false,(301533/500000)⟩, ⟨areaIndex (4,5,9),true,(281619/1000000)⟩, ⟨areaIndex (2,5,9),true,(217447/500000)⟩,
   ⟨areaIndex (2,4,9),true,(86187/250000)⟩, ⟨areaIndex (2,4,5),true,(31337/100000)⟩, ⟨areaIndex (2,3,4),true,(346547/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 29,[11],⟨areaIndex (2,4,5),false,(653453/1000000)⟩⟩, .regular ⟨.polynomial 29,[11],⟨areaIndex (2,3,4),false,(68663/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[86, 152, 27, 58, 18, 155, 141],⟨areaIndex (2,7,9),true,(31461/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 151, 166, 56, 170, 17],⟨areaIndex (3,4,8),true,(23869/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 152, 167, 57, 19, 16],⟨areaIndex (4,8,9),true,(99909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,8, false⟩,[122, 149, 164, 61, 170, 46, 59],⟨areaIndex (3,7,8),true,(131057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[123, 150, 165, 62, 166, 34, 126],⟨areaIndex (5,7,8),true,(4927/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[123, 4, 166, 31, 174, 18, 137],⟨areaIndex (3,4,7),true,(163867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[124, 5, 167, 32, 174, 57, 44],⟨areaIndex (3,5,7),true,(172201/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 5, 172, 174, 93, 13],⟨areaIndex (1,3,8),false,(15041/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 6, 173, 175, 169, 136, 33],⟨areaIndex (7,8,9),true,(24717/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,5), 8,1,2, false⟩,[126, 139, 171, 176, 188, 43, 45],⟨areaIndex (1,2,8),true,(95697/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(95697/1000000)⟩, ⟨areaIndex (7,8,9),true,(24717/250000)⟩, ⟨areaIndex (1,3,8),false,(15041/25000)⟩,
   ⟨areaIndex (3,5,7),true,(172201/500000)⟩, ⟨areaIndex (3,4,7),true,(163867/1000000)⟩, ⟨areaIndex (5,7,8),true,(4927/50000)⟩,
   ⟨areaIndex (3,7,8),true,(131057/1000000)⟩, ⟨areaIndex (4,8,9),true,(99909/1000000)⟩, ⟨areaIndex (3,4,8),true,(23869/250000)⟩,
   ⟨areaIndex (2,7,9),true,(31461/250000)⟩, ⟨areaIndex (2,3,4),false,(68663/100000)⟩, ⟨areaIndex (2,4,5),false,(653453/1000000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 4, 32, 162, 165, 151, 21],⟨areaIndex (2,7,9),true,(8003/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[126, 4, 74, 163, 45, 62],⟨areaIndex (2,3,7),true,(5101/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 8, 74, 164, 189, 180, 174],⟨areaIndex (0,5,7),true,(129363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[127, 139, 43, 163, 170, 152, 37],⟨areaIndex (2,7,8),true,(51143/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 8, 153, 2, 50, 66, 29],⟨areaIndex (1,5,7),true,(220287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 9, 154, 3, 5, 58, 165],⟨areaIndex (1,7,8),true,(5031/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[16, 10, 155, 4, 17, 18],⟨areaIndex (4,5,7),false,(127113/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[96, 10, 41, 5, 96],⟨areaIndex (3,5,7),false,(15791/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[23, 43, 7, 157, 197, 67, 66],⟨areaIndex (0,1,7),true,(85213/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 14, 15, 149, 53, 55, 176],⟨areaIndex (1,2,8),true,(97157/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 15, 16, 150, 71, 44],⟨areaIndex (2,5,8),true,(13477/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,9, true⟩,[4, 16, 145, 147, 153, 59, 149],⟨areaIndex (3,8,9),true,(26547/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(26547/200000)⟩, ⟨areaIndex (2,5,8),true,(13477/100000)⟩, ⟨areaIndex (1,2,8),true,(97157/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(85213/500000)⟩, ⟨areaIndex (3,5,7),false,(15791/25000)⟩, ⟨areaIndex (4,5,7),false,(127113/250000)⟩,
   ⟨areaIndex (1,7,8),true,(5031/40000)⟩, ⟨areaIndex (1,5,7),true,(220287/1000000)⟩, ⟨areaIndex (2,7,8),true,(51143/500000)⟩,
   ⟨areaIndex (0,5,7),true,(129363/1000000)⟩, ⟨areaIndex (2,3,7),true,(5101/50000)⟩, ⟨areaIndex (2,7,9),true,(8003/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[25, 144, 19, 148, 71, 199, 70],⟨areaIndex (0,1,8),true,(172253/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[26, 145, 20, 149, 70, 54, 41],⟨areaIndex (0,2,8),true,(87937/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[27, 146, 21, 150, 69, 11, 185],⟨areaIndex (0,7,8),true,(135049/1000000)⟩⟩, .regular ⟨.polynomial 30,[9, 20],⟨areaIndex (1,3,5),true,(146233/200000)⟩⟩,
   .regular ⟨.polynomial 31,[12, 21],⟨areaIndex (2,3,5),true,(176919/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 54, 179],⟨areaIndex (0,1,3),true,(417787/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 193, 178],⟨areaIndex (0,1,4),true,(358253/1000000)⟩⟩, .regular ⟨.polynomial 60,[55, 56, 17],⟨areaIndex (0,2,3),true,(195161/500000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 195, 168],⟨areaIndex (0,2,4),true,(180937/500000)⟩⟩, .regular ⟨.polynomial 61,[198, 196, 29],⟨areaIndex (0,3,4),true,(70369/250000)⟩⟩,
   .regular ⟨.polynomial 37,[197, 7, 156],⟨areaIndex (0,4,7),true,(321049/1000000)⟩⟩, .regular ⟨.polynomial 62,[198, 53, 30],⟨areaIndex (0,4,9),true,(83637/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(83637/250000)⟩, ⟨areaIndex (0,4,7),true,(321049/1000000)⟩, ⟨areaIndex (0,3,4),true,(70369/250000)⟩,
   ⟨areaIndex (0,2,4),true,(180937/500000)⟩, ⟨areaIndex (0,2,3),true,(195161/500000)⟩, ⟨areaIndex (0,1,4),true,(358253/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(417787/1000000)⟩, ⟨areaIndex (2,3,5),true,(176919/250000)⟩, ⟨areaIndex (1,3,5),true,(146233/200000)⟩,
   ⟨areaIndex (0,7,8),true,(135049/1000000)⟩, ⟨areaIndex (0,2,8),true,(87937/500000)⟩, ⟨areaIndex (0,1,8),true,(172253/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 38,[186, 56, 28],⟨areaIndex (1,3,4),true,(190271/500000)⟩⟩, .regular ⟨.polynomial 39,[187, 19, 31],⟨areaIndex (1,3,8),true,(43729/125000)⟩⟩,
   .regular ⟨.polynomial 63,[24, 175, 30],⟨areaIndex (2,3,4),true,(358887/1000000)⟩⟩, .regular ⟨.polynomial 40,[175, 16, 163],⟨areaIndex (2,4,5),true,(32077/100000)⟩⟩,
   .regular ⟨.polynomial 41,[177, 27, 63],⟨areaIndex (2,4,9),true,(352103/1000000)⟩⟩, .regular ⟨.polynomial 42,[63, 28, 60],⟨areaIndex (2,5,9),true,(442249/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[26, 29, 31],⟨areaIndex (2,8,9),true,(164601/500000)⟩⟩, .regular ⟨.polynomial 44,[171, 19, 163],⟨areaIndex (3,5,9),true,(63747/200000)⟩⟩,
   .regular ⟨.polynomial 45,[168, 166, 37],⟨areaIndex (4,5,7),true,(14227/50000)⟩⟩, .regular ⟨.polynomial 46,[222, 17, 220, 77, 129],⟨areaIndex (1,2,5),true,(107707/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 185, 199, 17, 48],⟨areaIndex (1,2,3),true,(105557/1000000)⟩⟩, .regular ⟨.polynomial 49,[0, 38, 197, 18, 160],⟨areaIndex (2,3,7),true,(25827/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(25827/250000)⟩, ⟨areaIndex (1,2,3),true,(105557/1000000)⟩, ⟨areaIndex (1,2,5),true,(107707/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(14227/50000)⟩, ⟨areaIndex (3,5,9),true,(63747/200000)⟩, ⟨areaIndex (2,8,9),true,(164601/500000)⟩,
   ⟨areaIndex (2,5,9),true,(442249/1000000)⟩, ⟨areaIndex (2,4,9),true,(352103/1000000)⟩, ⟨areaIndex (2,4,5),true,(32077/100000)⟩,
   ⟨areaIndex (2,3,4),true,(358887/1000000)⟩, ⟨areaIndex (1,3,8),true,(43729/125000)⟩, ⟨areaIndex (1,3,4),true,(190271/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 1,[1, 4, 20, 187, 125],⟨areaIndex (1,3,9),true,(22413/200000)⟩⟩, .regular ⟨.polynomial 64,[15, 197, 212, 12, 54],⟨areaIndex (3,4,8),true,(24389/250000)⟩⟩,
   .regular ⟨.polynomial 50,[225, 21, 216, 4, 163],⟨areaIndex (0,2,5),true,(96933/1000000)⟩⟩, .regular ⟨.polynomial 51,[23, 44, 34, 179, 31],⟨areaIndex (1,5,8),true,(293/2000)⟩⟩,
   .regular ⟨.polynomial 4,[23, 172, 10, 180, 130],⟨areaIndex (2,5,8),true,(17027/125000)⟩⟩, .regular ⟨.polynomial 5,[24, 212, 9, 77, 192, 38, 55],⟨areaIndex (0,3,7),true,(41947/250000)⟩⟩,
   .regular ⟨.polynomial 53,[21, 204, 191, 24, 19, 7, 58],⟨areaIndex (0,2,7),true,(79639/500000)⟩⟩, .regular ⟨.polynomial 7,[20, 6, 214, 18, 19, 205, 139],⟨areaIndex (4,7,9),true,(71069/500000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 206, 11, 9, 193, 28, 60],⟨areaIndex (2,5,7),true,(38283/200000)⟩⟩, .regular ⟨.polynomial 65,[13, 212, 15, 207, 196, 40, 134],⟨areaIndex (1,7,9),true,(20123/200000)⟩⟩,
   .regular ⟨.polynomial 66,[186, 17, 178, 19, 14, 194, 57],⟨areaIndex (3,8,9),true,(146551/1000000)⟩⟩, .regular ⟨.polynomial 54,[195, 15, 16, 191, 18, 187, 136],⟨areaIndex (4,8,9),true,(102539/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(102539/1000000)⟩, ⟨areaIndex (3,8,9),true,(146551/1000000)⟩, ⟨areaIndex (1,7,9),true,(20123/200000)⟩,
   ⟨areaIndex (2,5,7),true,(38283/200000)⟩, ⟨areaIndex (4,7,9),true,(71069/500000)⟩, ⟨areaIndex (0,2,7),true,(79639/500000)⟩,
   ⟨areaIndex (0,3,7),true,(41947/250000)⟩, ⟨areaIndex (2,5,8),true,(17027/125000)⟩, ⟨areaIndex (1,5,8),true,(293/2000)⟩,
   ⟨areaIndex (0,2,5),true,(96933/1000000)⟩, ⟨areaIndex (3,4,8),true,(24389/250000)⟩, ⟨areaIndex (1,3,9),true,(22413/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 12,[13, 15, 32, 197, 14, 52, 137],⟨areaIndex (1,4,7),true,(15943/125000)⟩⟩, .regular ⟨.polynomial 14,[33, 220, 227, 3, 236, 187, 145],⟨areaIndex (5,7,9),true,(145241/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 182, 228, 19, 11, 3, 139],⟨areaIndex (0,8,9),true,(156949/1000000)⟩⟩, .regular ⟨.polynomial 16,[42, 9, 213],⟨areaIndex (0,1,3),true,(215607/500000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 223, 6],⟨areaIndex (0,1,9),true,(364041/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 224, 52],⟨areaIndex (0,2,9),true,(190163/500000)⟩⟩,
   .regular ⟨.polynomial 68,[231, 229, 16],⟨areaIndex (0,3,4),true,(70889/250000)⟩⟩, .regular ⟨.polynomial 17,[230, 4, 7],⟨areaIndex (0,4,9),true,(44061/125000)⟩⟩,
   .regular ⟨.polynomial 56,[218, 7, 60],⟨areaIndex (1,3,4),true,(384411/1000000)⟩⟩, .regular ⟨.polynomial 18,[217, 17, 193],⟨areaIndex (1,4,5),true,(133/400)⟩⟩,
   .regular ⟨.polynomial 57,[9, 12, 14],⟨areaIndex (1,4,9),true,(370297/1000000)⟩⟩, .regular ⟨.polynomial 19,[23, 208, 63],⟨areaIndex (2,3,4),true,(14407/40000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(14407/40000)⟩, ⟨areaIndex (1,4,9),true,(370297/1000000)⟩, ⟨areaIndex (1,4,5),true,(133/400)⟩,
   ⟨areaIndex (1,3,4),true,(384411/1000000)⟩, ⟨areaIndex (0,4,9),true,(44061/125000)⟩, ⟨areaIndex (0,3,4),true,(70889/250000)⟩,
   ⟨areaIndex (0,2,9),true,(190163/500000)⟩, ⟨areaIndex (0,1,9),true,(364041/1000000)⟩, ⟨areaIndex (0,1,3),true,(215607/500000)⟩,
   ⟨areaIndex (0,8,9),true,(156949/1000000)⟩, ⟨areaIndex (5,7,9),true,(145241/1000000)⟩, ⟨areaIndex (1,4,7),true,(15943/125000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 69,[24, 56, 66],⟨areaIndex (2,3,8),true,(336651/1000000)⟩⟩, .regular ⟨.polynomial 20,[209, 20, 197],⟨areaIndex (2,4,5),true,(40277/125000)⟩⟩,
   .regular ⟨.polynomial 58,[211, 61, 18],⟨areaIndex (2,4,9),true,(181593/500000)⟩⟩, .regular ⟨.polynomial 21,[18, 62, 13],⟨areaIndex (2,5,9),true,(7261/15625)⟩⟩,
   .regular ⟨.polynomial 22,[204, 17, 196],⟨areaIndex (3,5,9),true,(332551/1000000)⟩⟩, .regular ⟨.polynomial 59,[201, 17, 197],⟨areaIndex (4,5,9),true,(288539/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(179111/250000)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(284393/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(615589/1000000)⟩⟩, .regular ⟨.polynomial 24,[50],⟨areaIndex (1,3,4),false,(641747/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(84723/125000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(318407/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(318407/500000)⟩, ⟨areaIndex (2,4,9),false,(84723/125000)⟩, ⟨areaIndex (1,3,4),false,(641747/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(615589/1000000)⟩, ⟨areaIndex (0,3,4),false,(284393/500000)⟩, ⟨areaIndex (0,1,3),false,(179111/250000)⟩,
   ⟨areaIndex (4,5,9),true,(288539/1000000)⟩, ⟨areaIndex (3,5,9),true,(332551/1000000)⟩, ⟨areaIndex (2,5,9),true,(7261/15625)⟩,
   ⟨areaIndex (2,4,9),true,(181593/500000)⟩, ⟨areaIndex (2,4,5),true,(40277/125000)⟩, ⟨areaIndex (2,3,8),true,(336651/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(711461/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(8364/15625)⟩⟩,
   .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [51, 5] ⟨areaIndex (1,4,7),true,(63929/500000)⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(84723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[9, 238, 34, 67, 22, 241, 227],⟨areaIndex (2,7,9),true,(130297/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[8, 237, 252, 64, 22, 20],⟨areaIndex (3,4,8),true,(6307/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[9, 238, 253, 65, 22, 19],⟨areaIndex (4,8,9),true,(54597/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[208, 33, 250, 70, 251, 39, 211],⟨areaIndex (5,7,8),true,(50041/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[208, 3, 251, 37, 25, 20, 222],⟨areaIndex (3,4,7),true,(167923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[209, 4, 252, 38, 259, 64, 16],⟨areaIndex (3,5,7),true,(351993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[210, 5, 253, 39, 259, 21, 35],⟨areaIndex (3,7,8),true,(3501/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 5, 258, 260, 16, 13],⟨areaIndex (1,3,8),false,(36693/62500)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(36693/62500)⟩, ⟨areaIndex (3,7,8),true,(3501/25000)⟩, ⟨areaIndex (3,5,7),true,(351993/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(167923/1000000)⟩, ⟨areaIndex (5,7,8),true,(50041/500000)⟩, ⟨areaIndex (4,8,9),true,(54597/500000)⟩,
   ⟨areaIndex (3,4,8),true,(6307/62500)⟩, ⟨areaIndex (2,7,9),true,(130297/1000000)⟩, ⟨areaIndex (2,3,4),false,(84723/125000)⟩,
   ⟨areaIndex (1,4,7),true,(63929/500000)⟩, ⟨areaIndex (4,5,9),false,(8364/15625)⟩, ⟨areaIndex (2,5,9),false,(711461/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 6, 259, 261, 255, 222, 40],⟨areaIndex (7,8,9),true,(50517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 4, 10, 247, 16, 17],⟨areaIndex (0,4,7),false,(103411/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 5, 11, 248, 251, 237, 23],⟨areaIndex (2,7,9),true,(66077/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[212, 5, 82, 249, 52, 70],⟨areaIndex (2,3,7),true,(52059/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 82, 250, 275, 266, 260],⟨areaIndex (0,5,7),true,(132847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[213, 225, 49, 249, 256, 238, 44],⟨areaIndex (2,7,8),true,(167/1600)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 9, 239, 2, 56, 74, 32],⟨areaIndex (1,5,7),true,(28473/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 10, 240, 3, 81, 65, 251],⟨areaIndex (1,7,8),true,(12927/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[181, 10, 47, 4, 181],⟨areaIndex (3,5,7),false,(611467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[22, 49, 6, 242, 282, 74, 40],⟨areaIndex (0,1,7),true,(45477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 14, 11, 234, 59, 60, 261],⟨areaIndex (1,2,8),true,(98423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 15, 12, 235, 78, 50],⟨areaIndex (2,5,8),true,(144941/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(144941/1000000)⟩, ⟨areaIndex (1,2,8),true,(98423/1000000)⟩, ⟨areaIndex (0,1,7),true,(45477/250000)⟩,
   ⟨areaIndex (3,5,7),false,(611467/1000000)⟩, ⟨areaIndex (1,7,8),true,(12927/100000)⟩, ⟨areaIndex (1,5,7),true,(28473/125000)⟩,
   ⟨areaIndex (2,7,8),true,(167/1600)⟩, ⟨areaIndex (0,5,7),true,(132847/1000000)⟩, ⟨areaIndex (2,3,7),true,(52059/500000)⟩,
   ⟨areaIndex (2,7,9),true,(66077/500000)⟩, ⟨areaIndex (0,4,7),false,(103411/200000)⟩, ⟨areaIndex (7,8,9),true,(50517/500000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[22, 228, 17, 232, 77, 283, 43],⟨areaIndex (0,1,8),true,(186173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[23, 229, 18, 233, 76, 58, 43],⟨areaIndex (0,2,8),true,(96099/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[24, 230, 19, 234, 75, 9, 269],⟨areaIndex (0,7,8),true,(35187/250000)⟩⟩, .regular ⟨.polynomial 30,[7, 19],⟨areaIndex (1,3,5),true,(368101/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 20],⟨areaIndex (2,3,5),true,(711307/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 59, 263],⟨areaIndex (0,1,3),true,(55337/125000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 277, 262],⟨areaIndex (0,1,4),true,(372173/1000000)⟩⟩, .regular ⟨.polynomial 60,[60, 61, 15],⟨areaIndex (0,2,3),true,(26949/62500)⟩⟩,
   .regular ⟨.polynomial 35,[6, 279, 252],⟨areaIndex (0,2,4),true,(189099/500000)⟩⟩, .regular ⟨.polynomial 61,[282, 280, 27],⟨areaIndex (0,3,4),true,(4483/15625)⟩⟩,
   .regular ⟨.polynomial 37,[281, 7, 240],⟨areaIndex (0,4,7),true,(81687/250000)⟩⟩, .regular ⟨.polynomial 62,[282, 56, 28],⟨areaIndex (0,4,9),true,(359143/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(359143/1000000)⟩, ⟨areaIndex (0,4,7),true,(81687/250000)⟩, ⟨areaIndex (0,3,4),true,(4483/15625)⟩,
   ⟨areaIndex (0,2,4),true,(189099/500000)⟩, ⟨areaIndex (0,2,3),true,(26949/62500)⟩, ⟨areaIndex (0,1,4),true,(372173/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(55337/125000)⟩, ⟨areaIndex (2,3,5),true,(711307/1000000)⟩, ⟨areaIndex (1,3,5),true,(368101/500000)⟩,
   ⟨areaIndex (0,7,8),true,(35187/250000)⟩, ⟨areaIndex (0,2,8),true,(96099/500000)⟩, ⟨areaIndex (0,1,8),true,(186173/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 38,[270, 33, 27],⟨areaIndex (1,3,4),true,(388781/1000000)⟩⟩, .regular ⟨.polynomial 39,[271, 17, 26],⟨areaIndex (1,3,8),true,(36231/100000)⟩⟩,
   .regular ⟨.polynomial 71,[35, 64, 66],⟨areaIndex (1,4,9),true,(370611/1000000)⟩⟩, .regular ⟨.polynomial 63,[23, 260, 30],⟨areaIndex (2,3,4),true,(365041/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[260, 16, 248],⟨areaIndex (2,4,5),true,(330941/1000000)⟩⟩, .regular ⟨.polynomial 41,[262, 26, 69],⟨areaIndex (2,4,9),true,(91823/250000)⟩⟩,
   .regular ⟨.polynomial 42,[69, 27, 64],⟨areaIndex (2,5,9),true,(46881/100000)⟩⟩, .regular ⟨.polynomial 43,[25, 28, 30],⟨areaIndex (2,8,9),true,(337563/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[252, 250, 36],⟨areaIndex (4,5,7),true,(143041/500000)⟩⟩, .regular ⟨.polynomial 46,[306, 17, 304, 82, 50],⟨areaIndex (1,2,5),true,(54633/500000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 269, 283, 17, 45],⟨areaIndex (1,2,3),true,(53631/500000)⟩⟩, .regular ⟨.polynomial 49,[0, 37, 281, 18, 244],⟨areaIndex (2,3,7),true,(52533/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(52533/500000)⟩, ⟨areaIndex (1,2,3),true,(53631/500000)⟩, ⟨areaIndex (1,2,5),true,(54633/500000)⟩,
   ⟨areaIndex (4,5,7),true,(143041/500000)⟩, ⟨areaIndex (2,8,9),true,(337563/1000000)⟩, ⟨areaIndex (2,5,9),true,(46881/100000)⟩,
   ⟨areaIndex (2,4,9),true,(91823/250000)⟩, ⟨areaIndex (2,4,5),true,(330941/1000000)⟩, ⟨areaIndex (2,3,4),true,(365041/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(370611/1000000)⟩, ⟨areaIndex (1,3,8),true,(36231/100000)⟩, ⟨areaIndex (1,3,4),true,(388781/1000000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 1,[1, 55, 20, 271, 209],⟨areaIndex (1,3,9),true,(57407/500000)⟩⟩, .regular ⟨.polynomial 64,[15, 281, 296, 12, 52],⟨areaIndex (3,4,8),true,(319/3125)⟩⟩,
   .regular ⟨.polynomial 72,[297, 11, 14, 282, 53],⟨areaIndex (4,8,9),true,(110247/1000000)⟩⟩, .regular ⟨.polynomial 50,[310, 22, 301, 5, 248],⟨areaIndex (0,2,5),true,(19543/200000)⟩⟩,
   .regular ⟨.polynomial 51,[24, 44, 33, 264, 31],⟨areaIndex (1,5,8),true,(77571/500000)⟩⟩, .regular ⟨.polynomial 73,[24, 45, 80, 265, 32],⟨areaIndex (2,5,8),true,(2274/15625)⟩⟩,
   .regular ⟨.polynomial 5,[25, 297, 61, 83, 277, 37, 53],⟨areaIndex (0,3,7),true,(92397/500000)⟩⟩, .regular ⟨.polynomial 53,[22, 289, 276, 25, 20, 8, 57],⟨areaIndex (0,2,7),true,(86787/500000)⟩⟩,
   .regular ⟨.polynomial 7,[21, 7, 299, 19, 20, 290, 61],⟨areaIndex (4,7,9),true,(149449/1000000)⟩⟩, .regular ⟨.polynomial 9,[16, 291, 12, 10, 278, 29, 59],⟨areaIndex (2,5,7),true,(202463/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[65, 297, 15, 292, 281, 39, 219],⟨areaIndex (1,7,9),true,(26381/250000)⟩⟩, .regular ⟨.polynomial 66,[271, 17, 263, 19, 66, 279, 59],⟨areaIndex (3,8,9),true,(31103/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(31103/200000)⟩, ⟨areaIndex (1,7,9),true,(26381/250000)⟩, ⟨areaIndex (2,5,7),true,(202463/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(149449/1000000)⟩, ⟨areaIndex (0,2,7),true,(86787/500000)⟩, ⟨areaIndex (0,3,7),true,(92397/500000)⟩,
   ⟨areaIndex (2,5,8),true,(2274/15625)⟩, ⟨areaIndex (1,5,8),true,(77571/500000)⟩, ⟨areaIndex (0,2,5),true,(19543/200000)⟩,
   ⟨areaIndex (4,8,9),true,(110247/1000000)⟩, ⟨areaIndex (3,4,8),true,(319/3125)⟩, ⟨areaIndex (1,3,9),true,(57407/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 12,[13, 15, 32, 281, 14, 51, 221],⟨areaIndex (1,4,7),true,(32387/250000)⟩⟩, .regular ⟨.polynomial 14,[33, 304, 311, 2, 320, 271, 66],⟨areaIndex (5,7,9),true,(14873/100000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 266, 312, 18, 10, 2, 223],⟨areaIndex (0,8,9),true,(164803/1000000)⟩⟩, .regular ⟨.polynomial 16,[41, 8, 297],⟨areaIndex (0,1,3),true,(229851/500000)⟩⟩,
   .regular ⟨.polynomial 67,[42, 307, 5],⟨areaIndex (0,1,9),true,(23777/62500)⟩⟩, .regular ⟨.polynomial 55,[9, 308, 50],⟨areaIndex (0,2,9),true,(49841/125000)⟩⟩,
   .regular ⟨.polynomial 68,[315, 313, 16],⟨areaIndex (0,3,4),true,(3601/12500)⟩⟩, .regular ⟨.polynomial 17,[314, 4, 16],⟨areaIndex (0,4,9),true,(7361/20000)⟩⟩,
   .regular ⟨.polynomial 56,[302, 7, 59],⟨areaIndex (1,3,4),true,(390471/1000000)⟩⟩, .regular ⟨.polynomial 18,[301, 16, 277],⟨areaIndex (1,4,5),true,(170571/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9, 11, 13],⟨areaIndex (1,4,9),true,(384521/1000000)⟩⟩, .regular ⟨.polynomial 19,[23, 292, 62],⟨areaIndex (2,3,4),true,(365989/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(365989/1000000)⟩, ⟨areaIndex (1,4,9),true,(384521/1000000)⟩, ⟨areaIndex (1,4,5),true,(170571/500000)⟩,
   ⟨areaIndex (1,3,4),true,(390471/1000000)⟩, ⟨areaIndex (0,4,9),true,(7361/20000)⟩, ⟨areaIndex (0,3,4),true,(3601/12500)⟩,
   ⟨areaIndex (0,2,9),true,(49841/125000)⟩, ⟨areaIndex (0,1,9),true,(23777/62500)⟩, ⟨areaIndex (0,1,3),true,(229851/500000)⟩,
   ⟨areaIndex (0,8,9),true,(164803/1000000)⟩, ⟨areaIndex (5,7,9),true,(14873/100000)⟩, ⟨areaIndex (1,4,7),true,(32387/250000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 69,[24, 54, 61],⟨areaIndex (2,3,8),true,(349481/1000000)⟩⟩, .regular ⟨.polynomial 20,[293, 19, 281],⟨areaIndex (2,4,5),true,(20721/62500)⟩⟩,
   .regular ⟨.polynomial 58,[295, 59, 17],⟨areaIndex (2,4,9),true,(374603/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 60, 13],⟨areaIndex (2,5,9),true,(483347/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[288, 16, 280],⟨areaIndex (3,5,9),true,(68303/200000)⟩⟩, .regular ⟨.polynomial 59,[285, 26, 281],⟨areaIndex (4,5,9),true,(296247/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(8899/12500)⟩⟩, .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(270149/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(609529/1000000)⟩⟩, .regular ⟨.polynomial 24,[50],⟨areaIndex (1,3,4),false,(627827/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(41779/62500)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(625397/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(625397/1000000)⟩, ⟨areaIndex (2,4,9),false,(41779/62500)⟩, ⟨areaIndex (1,3,4),false,(627827/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(609529/1000000)⟩, ⟨areaIndex (0,3,4),false,(270149/500000)⟩, ⟨areaIndex (0,1,3),false,(8899/12500)⟩,
   ⟨areaIndex (4,5,9),true,(296247/1000000)⟩, ⟨areaIndex (3,5,9),true,(68303/200000)⟩, ⟨areaIndex (2,5,9),true,(483347/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(374603/1000000)⟩, ⟨areaIndex (2,4,5),true,(20721/62500)⟩, ⟨areaIndex (2,3,8),true,(349481/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(703753/1000000)⟩⟩, .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(516653/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [55, 72] ⟨areaIndex (0,1,7),true,(36813/200000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [52, 6] ⟨areaIndex (1,4,7),true,(132063/1000000)⟩,
   .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(41779/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[10, 323, 34, 2, 23, 326, 312],⟨areaIndex (2,7,9),true,(66469/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 322, 337, 65, 23, 21],⟨areaIndex (3,4,8),true,(103531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 323, 338, 66, 23, 20],⟨areaIndex (4,8,9),true,(14353/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[293, 33, 335, 5, 336, 39, 296],⟨areaIndex (5,7,8),true,(50613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[293, 3, 336, 37, 26, 21, 307],⟨areaIndex (3,4,7),true,(34081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[294, 4, 337, 38, 344, 65, 17],⟨areaIndex (3,5,7),true,(89001/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[295, 5, 338, 39, 344, 22, 35],⟨areaIndex (3,7,8),true,(145341/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(145341/1000000)⟩, ⟨areaIndex (3,5,7),true,(89001/250000)⟩, ⟨areaIndex (3,4,7),true,(34081/200000)⟩,
   ⟨areaIndex (5,7,8),true,(50613/500000)⟩, ⟨areaIndex (4,8,9),true,(14353/125000)⟩, ⟨areaIndex (3,4,8),true,(103531/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(66469/500000)⟩, ⟨areaIndex (2,3,4),false,(41779/62500)⟩, ⟨areaIndex (1,4,7),true,(132063/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(36813/200000)⟩, ⟨areaIndex (4,5,9),false,(516653/1000000)⟩, ⟨areaIndex (2,5,9),false,(703753/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 5, 343, 345, 17, 14],⟨areaIndex (1,3,8),false,(114981/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 6, 344, 346, 340, 307, 40],⟨areaIndex (7,8,9),true,(25679/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 4, 10, 332, 17, 18],⟨areaIndex (0,4,7),false,(504677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 5, 11, 333, 336, 322, 24],⟨areaIndex (2,7,9),true,(134713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,0,1, true⟩,[297, 5, 81, 334, 21, 302],⟨areaIndex (0,1,7),false,(54021/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[298, 6, 82, 335, 54, 72],⟨areaIndex (2,3,7),true,(105501/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 82, 336, 361, 352, 346],⟨areaIndex (0,5,7),true,(67411/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,2,7, false⟩,[299, 311, 50, 335, 342, 324, 45],⟨areaIndex (2,7,8),true,(105653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 10, 325, 2, 58, 76, 34],⟨areaIndex (1,5,7),true,(58271/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 11, 326, 3, 82, 67, 337],⟨areaIndex (1,7,8),true,(2637/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[267, 11, 48, 4, 267],⟨areaIndex (3,5,7),false,(149759/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[24, 50, 7, 328, 368, 76, 42],⟨areaIndex (0,1,7),true,(189249/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(189249/1000000)⟩, ⟨areaIndex (3,5,7),false,(149759/250000)⟩, ⟨areaIndex (1,7,8),true,(2637/20000)⟩,
   ⟨areaIndex (1,5,7),true,(58271/250000)⟩, ⟨areaIndex (2,7,8),true,(105653/1000000)⟩, ⟨areaIndex (0,5,7),true,(67411/500000)⟩,
   ⟨areaIndex (2,3,7),true,(105501/1000000)⟩, ⟨areaIndex (0,1,7),false,(54021/125000)⟩, ⟨areaIndex (2,7,9),true,(134713/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(504677/1000000)⟩, ⟨areaIndex (7,8,9),true,(25679/250000)⟩, ⟨areaIndex (1,3,8),false,(114981/200000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 15, 12, 320, 61, 62, 347],⟨areaIndex (1,2,8),true,(24839/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 16, 13, 321, 80, 51],⟨areaIndex (2,5,8),true,(151629/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[24, 314, 18, 318, 79, 369, 45],⟨areaIndex (0,1,8),true,(194991/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[25, 315, 19, 319, 78, 59, 45],⟨areaIndex (0,2,8),true,(202387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[26, 316, 20, 320, 77, 9, 355],⟨areaIndex (0,7,8),true,(14437/100000)⟩⟩, .regular ⟨.polynomial 30,[7, 20],⟨areaIndex (1,3,5),true,(369963/500000)⟩⟩,
   .regular ⟨.polynomial 31,[10, 21],⟨areaIndex (2,3,5),true,(713729/1000000)⟩⟩, .regular ⟨.polynomial 32,[7, 60, 349],⟨areaIndex (0,1,3),true,(467043/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[5, 363, 348],⟨areaIndex (0,1,4),true,(380991/1000000)⟩⟩, .regular ⟨.polynomial 60,[61, 62, 15],⟨areaIndex (0,2,3),true,(463869/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 365, 338],⟨areaIndex (0,2,4),true,(388387/1000000)⟩⟩, .regular ⟨.polynomial 61,[368, 366, 28],⟨areaIndex (0,3,4),true,(289531/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(289531/1000000)⟩, ⟨areaIndex (0,2,4),true,(388387/1000000)⟩, ⟨areaIndex (0,2,3),true,(463869/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(380991/1000000)⟩, ⟨areaIndex (0,1,3),true,(467043/1000000)⟩, ⟨areaIndex (2,3,5),true,(713729/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(369963/500000)⟩, ⟨areaIndex (0,7,8),true,(14437/100000)⟩, ⟨areaIndex (0,2,8),true,(202387/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(194991/1000000)⟩, ⟨areaIndex (2,5,8),true,(151629/1000000)⟩, ⟨areaIndex (1,2,8),true,(24839/250000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 37,[367, 7, 326],⟨areaIndex (0,4,7),true,(33037/100000)⟩⟩, .regular ⟨.polynomial 62,[368, 58, 29],⟨areaIndex (0,4,9),true,(372627/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[356, 34, 28],⟨areaIndex (1,3,4),true,(98867/250000)⟩⟩, .regular ⟨.polynomial 39,[357, 17, 27],⟨areaIndex (1,3,8),true,(370191/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[36, 65, 67],⟨areaIndex (1,4,9),true,(96759/250000)⟩⟩, .regular ⟨.polynomial 63,[23, 346, 31],⟨areaIndex (2,3,4),true,(184453/500000)⟩⟩,
   .regular ⟨.polynomial 40,[346, 16, 334],⟨areaIndex (2,4,5),true,(337629/1000000)⟩⟩, .regular ⟨.polynomial 41,[348, 27, 70],⟨areaIndex (2,4,9),true,(188581/500000)⟩⟩,
   .regular ⟨.polynomial 42,[70, 28, 66],⟨areaIndex (2,5,9),true,(242953/500000)⟩⟩, .regular ⟨.polynomial 43,[25, 29, 31],⟨areaIndex (2,8,9),true,(171541/500000)⟩⟩,
   .regular ⟨.polynomial 45,[338, 336, 37],⟨areaIndex (4,5,7),true,(143613/500000)⟩⟩, .regular ⟨.polynomial 46,[392, 17, 390, 84, 52],⟨areaIndex (1,2,5),true,(11067/100000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(11067/100000)⟩, ⟨areaIndex (4,5,7),true,(143613/500000)⟩, ⟨areaIndex (2,8,9),true,(171541/500000)⟩,
   ⟨areaIndex (2,5,9),true,(242953/500000)⟩, ⟨areaIndex (2,4,9),true,(188581/500000)⟩, ⟨areaIndex (2,4,5),true,(337629/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(184453/500000)⟩, ⟨areaIndex (1,4,9),true,(96759/250000)⟩, ⟨areaIndex (1,3,8),true,(370191/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(98867/250000)⟩, ⟨areaIndex (0,4,9),true,(372627/1000000)⟩, ⟨areaIndex (0,4,7),true,(33037/100000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 75,[393, 44, 15, 371, 31],⟨areaIndex (1,2,4),true,(55203/500000)⟩⟩, .regular ⟨.polynomial 48,[1, 356, 370, 18, 48],⟨areaIndex (1,2,3),true,(108943/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 39, 368, 19, 331],⟨areaIndex (2,3,7),true,(53167/500000)⟩⟩, .regular ⟨.polynomial 1,[1, 58, 21, 358, 296],⟨areaIndex (1,3,9),true,(116889/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[16, 368, 383, 13, 55],⟨areaIndex (3,4,8),true,(52257/500000)⟩⟩, .regular ⟨.polynomial 72,[384, 12, 15, 369, 56],⟨areaIndex (4,8,9),true,(57953/500000)⟩⟩,
   .regular ⟨.polynomial 50,[397, 23, 388, 6, 335],⟨areaIndex (0,2,5),true,(98339/1000000)⟩⟩, .regular ⟨.polynomial 51,[25, 46, 34, 351, 32],⟨areaIndex (1,5,8),true,(161219/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[25, 47, 82, 352, 33],⟨areaIndex (2,5,8),true,(152039/1000000)⟩⟩, .regular ⟨.polynomial 5,[26, 384, 64, 85, 364, 38, 56],⟨areaIndex (0,3,7),true,(98183/500000)⟩⟩,
   .regular ⟨.polynomial 53,[23, 376, 363, 26, 21, 8, 60],⟨areaIndex (0,2,7),true,(184041/1000000)⟩⟩, .regular ⟨.polynomial 7,[22, 7, 386, 20, 21, 377, 64],⟨areaIndex (4,7,9),true,(154581/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(154581/1000000)⟩, ⟨areaIndex (0,2,7),true,(184041/1000000)⟩, ⟨areaIndex (0,3,7),true,(98183/500000)⟩,
   ⟨areaIndex (2,5,8),true,(152039/1000000)⟩, ⟨areaIndex (1,5,8),true,(161219/1000000)⟩, ⟨areaIndex (0,2,5),true,(98339/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(57953/500000)⟩, ⟨areaIndex (3,4,8),true,(52257/500000)⟩, ⟨areaIndex (1,3,9),true,(116889/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53167/500000)⟩, ⟨areaIndex (1,2,3),true,(108943/1000000)⟩, ⟨areaIndex (1,2,4),true,(55203/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 9,[17, 378, 13, 10, 365, 30, 62],⟨areaIndex (2,5,7),true,(104729/500000)⟩⟩, .regular ⟨.polynomial 65,[68, 384, 16, 379, 368, 40, 306],⟨areaIndex (1,7,9),true,(108739/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[358, 18, 350, 20, 69, 366, 62],⟨areaIndex (3,8,9),true,(161729/1000000)⟩⟩, .regular ⟨.polynomial 14,[33, 390, 397, 1, 406, 357, 68],⟨areaIndex (5,7,9),true,(151421/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[30, 352, 398, 18, 9, 1, 309],⟨areaIndex (0,8,9),true,(21329/125000)⟩⟩, .regular ⟨.polynomial 16,[41, 7, 383],⟨areaIndex (0,1,3),true,(95723/200000)⟩⟩,
   .regular ⟨.polynomial 67,[42, 393, 4],⟨areaIndex (0,1,9),true,(97747/250000)⟩⟩, .regular ⟨.polynomial 55,[8, 394, 51],⟨areaIndex (0,2,9),true,(205877/500000)⟩⟩,
   .regular ⟨.polynomial 68,[401, 399, 15],⟨areaIndex (0,3,4),true,(145257/500000)⟩⟩, .regular ⟨.polynomial 17,[400, 4, 15],⟨areaIndex (0,4,9),true,(189769/500000)⟩⟩,
   .regular ⟨.polynomial 18,[386, 14, 362],⟨areaIndex (1,4,5),true,(347219/1000000)⟩⟩, .regular ⟨.polynomial 57,[67, 9, 11],⟨areaIndex (1,4,9),true,(395383/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(395383/1000000)⟩, ⟨areaIndex (1,4,5),true,(347219/1000000)⟩, ⟨areaIndex (0,4,9),true,(189769/500000)⟩,
   ⟨areaIndex (0,3,4),true,(145257/500000)⟩, ⟨areaIndex (0,2,9),true,(205877/500000)⟩, ⟨areaIndex (0,1,9),true,(97747/250000)⟩,
   ⟨areaIndex (0,1,3),true,(95723/200000)⟩, ⟨areaIndex (0,8,9),true,(21329/125000)⟩, ⟨areaIndex (5,7,9),true,(151421/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(161729/1000000)⟩, ⟨areaIndex (1,7,9),true,(108739/1000000)⟩, ⟨areaIndex (2,5,7),true,(104729/500000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 19,[21, 377, 62],⟨areaIndex (2,3,4),true,(369739/1000000)⟩⟩, .regular ⟨.polynomial 69,[22, 53, 61],⟨areaIndex (2,3,8),true,(22333/62500)⟩⟩,
   .regular ⟨.polynomial 20,[378, 17, 366],⟨areaIndex (2,4,5),true,(338039/1000000)⟩⟩, .regular ⟨.polynomial 58,[380, 59, 15],⟨areaIndex (2,4,9),true,(191147/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 60, 12],⟨areaIndex (2,5,9),true,(61949/125000)⟩⟩, .regular ⟨.polynomial 22,[373, 14, 365],⟨areaIndex (3,5,9),true,(347729/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[370, 24, 366],⟨areaIndex (4,5,9),true,(150953/500000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(354743/500000)⟩⟩,
   .regular ⟨.polynomial 23,[14],⟨areaIndex (0,3,4),false,(104277/200000)⟩⟩, .regular ⟨.polynomial 24,[42],⟨areaIndex (0,1,4),false,(151133/250000)⟩⟩,
   .regular ⟨.polynomial 24,[49],⟨areaIndex (1,3,4),false,(619009/1000000)⟩⟩, .regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,9),false,(661961/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,9),false,(661961/1000000)⟩, ⟨areaIndex (1,3,4),false,(619009/1000000)⟩, ⟨areaIndex (0,1,4),false,(151133/250000)⟩,
   ⟨areaIndex (0,3,4),false,(104277/200000)⟩, ⟨areaIndex (0,1,3),false,(354743/500000)⟩, ⟨areaIndex (4,5,9),true,(150953/500000)⟩,
   ⟨areaIndex (3,5,9),true,(347729/1000000)⟩, ⟨areaIndex (2,5,9),true,(61949/125000)⟩, ⟨areaIndex (2,4,9),true,(191147/500000)⟩,
   ⟨areaIndex (2,4,5),true,(338039/1000000)⟩, ⟨areaIndex (2,3,8),true,(22333/62500)⟩, ⟨areaIndex (2,3,4),true,(369739/1000000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[8],⟨areaIndex (2,4,5),false,(308853/500000)⟩⟩, .regular ⟨.polynomial 26,[6],⟨areaIndex (2,5,9),false,(349047/500000)⟩⟩,
   .regular ⟨.polynomial 26,[9],⟨areaIndex (4,5,9),false,(63051/125000)⟩⟩, .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [54, 72] ⟨areaIndex (0,1,7),true,(48259/250000)⟩,
   .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [51, 6] ⟨areaIndex (1,4,7),true,(135141/1000000)⟩, .regular ⟨.polynomial 29,[14],⟨areaIndex (2,3,4),false,(661961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[10, 408, 32, 2, 10],⟨areaIndex (0,1,7),false,(10503/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,2,9, false⟩,[11, 409, 33, 3, 23, 412, 398],⟨areaIndex (2,7,9),true,(67391/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[10, 408, 423, 65, 37, 44, 7],⟨areaIndex (2,5,8),false,(791/2000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[11, 409, 424, 66, 34, 416, 398],⟨areaIndex (2,7,8),true,(21401/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[12, 410, 425, 67, 25, 55],⟨areaIndex (3,4,8),true,(10553/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[13, 411, 426, 68, 25, 23],⟨areaIndex (4,8,9),true,(29803/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(29803/250000)⟩, ⟨areaIndex (3,4,8),true,(10553/100000)⟩, ⟨areaIndex (2,7,8),true,(21401/200000)⟩,
   ⟨areaIndex (2,5,8),false,(791/2000)⟩, ⟨areaIndex (2,7,9),true,(67391/500000)⟩, ⟨areaIndex (0,1,7),false,(10503/25000)⟩,
   ⟨areaIndex (2,3,4),false,(661961/1000000)⟩, ⟨areaIndex (1,4,7),true,(135141/1000000)⟩, ⟨areaIndex (0,1,7),true,(48259/250000)⟩,
   ⟨areaIndex (4,5,9),false,(63051/125000)⟩, ⟨areaIndex (2,5,9),false,(349047/500000)⟩, ⟨areaIndex (2,4,5),false,(308853/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[381, 34, 423, 8, 424, 40, 384],⟨areaIndex (5,7,8),true,(102031/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,4, false⟩,[381, 5, 424, 38, 28, 24, 395],⟨areaIndex (3,4,7),true,(2687/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[382, 6, 425, 39, 432, 67, 20],⟨areaIndex (3,5,7),true,(71811/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[383, 7, 426, 40, 432, 25, 36],⟨areaIndex (3,7,8),true,(149153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[19, 5, 431, 433, 20, 17],⟨areaIndex (1,3,8),false,(141699/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[20, 6, 432, 434, 428, 395, 41],⟨areaIndex (7,8,9),true,(6499/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[19, 4, 13, 420, 20, 21],⟨areaIndex (0,4,7),false,(99111/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[20, 5, 14, 421, 424, 410, 27],⟨areaIndex (2,7,9),true,(136463/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[385, 5, 83, 422, 54, 73],⟨areaIndex (2,3,7),true,(10667/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 83, 423, 448, 439, 433],⟨areaIndex (0,5,7),true,(136267/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[16, 8, 411, 1, 58, 76, 35],⟨areaIndex (1,5,7),true,(237193/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[17, 9, 412, 2, 82, 67, 423],⟨areaIndex (1,7,8),true,(66797/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(66797/500000)⟩, ⟨areaIndex (1,5,7),true,(237193/1000000)⟩, ⟨areaIndex (0,5,7),true,(136267/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(10667/100000)⟩, ⟨areaIndex (2,7,9),true,(136463/1000000)⟩, ⟨areaIndex (0,4,7),false,(99111/200000)⟩,
   ⟨areaIndex (7,8,9),true,(6499/62500)⟩, ⟨areaIndex (1,3,8),false,(141699/250000)⟩, ⟨areaIndex (3,7,8),true,(149153/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(71811/200000)⟩, ⟨areaIndex (3,4,7),true,(2687/15625)⟩, ⟨areaIndex (5,7,8),true,(102031/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[353, 9, 47, 3, 353],⟨areaIndex (3,5,7),false,(73859/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[25, 49, 5, 414, 454, 76, 42],⟨areaIndex (0,1,7),true,(97117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[24, 46, 6, 49, 25, 23],⟨areaIndex (4,5,7),false,(462963/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[2, 14, 11, 407, 80, 50],⟨areaIndex (2,5,8),true,(156213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 15, 402, 404, 63, 64, 435],⟨areaIndex (1,2,8),true,(20077/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[26, 401, 17, 405, 80, 456, 46],⟨areaIndex (0,1,8),true,(201039/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[27, 402, 18, 406, 79, 59, 46],⟨areaIndex (0,2,8),true,(104801/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[28, 403, 19, 407, 78, 9, 442],⟨areaIndex (0,7,8),true,(14699/100000)⟩⟩,
   .regular ⟨.polynomial 30,[8, 19],⟨areaIndex (1,3,5),true,(29699/40000)⟩⟩, .regular ⟨.polynomial 31,[23, 20],⟨areaIndex (2,3,5),true,(357943/500000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 60, 436],⟨areaIndex (0,1,3),true,(1209/2500)⟩⟩, .regular ⟨.polynomial 33,[5, 450, 435],⟨areaIndex (0,1,4),true,(387039/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(387039/1000000)⟩, ⟨areaIndex (0,1,3),true,(1209/2500)⟩, ⟨areaIndex (2,3,5),true,(357943/500000)⟩,
   ⟨areaIndex (1,3,5),true,(29699/40000)⟩, ⟨areaIndex (0,7,8),true,(14699/100000)⟩, ⟨areaIndex (0,2,8),true,(104801/500000)⟩,
   ⟨areaIndex (0,1,8),true,(201039/1000000)⟩, ⟨areaIndex (1,2,8),true,(20077/200000)⟩, ⟨areaIndex (2,5,8),true,(156213/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(462963/1000000)⟩, ⟨areaIndex (0,1,7),true,(97117/500000)⟩, ⟨areaIndex (3,5,7),false,(73859/125000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 60,[61, 62, 15],⟨areaIndex (0,2,3),true,(487077/1000000)⟩⟩, .regular ⟨.polynomial 35,[6, 452, 425],⟨areaIndex (0,2,4),true,(197801/500000)⟩⟩,
   .regular ⟨.polynomial 61,[455, 453, 27],⟨areaIndex (0,3,4),true,(29153/100000)⟩⟩, .regular ⟨.polynomial 37,[454, 7, 413],⟨areaIndex (0,4,7),true,(33299/100000)⟩⟩,
   .regular ⟨.polynomial 62,[455, 59, 28],⟨areaIndex (0,4,9),true,(95711/250000)⟩⟩, .regular ⟨.polynomial 38,[443, 36, 27],⟨areaIndex (1,3,4),true,(400109/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[444, 18, 26],⟨areaIndex (1,3,8),true,(375747/1000000)⟩⟩, .regular ⟨.polynomial 71,[38, 65, 67],⟨areaIndex (1,4,9),true,(398461/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 433, 30],⟨areaIndex (2,3,4),true,(185819/500000)⟩⟩, .regular ⟨.polynomial 76,[24, 35, 29],⟨areaIndex (2,3,8),true,(90707/250000)⟩⟩,
   .regular ⟨.polynomial 40,[434, 18, 422],⟨areaIndex (2,4,5),true,(342213/1000000)⟩⟩, .regular ⟨.polynomial 42,[70, 27, 67],⟨areaIndex (2,5,9),true,(248671/500000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(248671/500000)⟩, ⟨areaIndex (2,4,5),true,(342213/1000000)⟩, ⟨areaIndex (2,3,8),true,(90707/250000)⟩,
   ⟨areaIndex (2,3,4),true,(185819/500000)⟩, ⟨areaIndex (1,4,9),true,(398461/1000000)⟩, ⟨areaIndex (1,3,8),true,(375747/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(400109/1000000)⟩, ⟨areaIndex (0,4,9),true,(95711/250000)⟩, ⟨areaIndex (0,4,7),true,(33299/100000)⟩,
   ⟨areaIndex (0,3,4),true,(29153/100000)⟩, ⟨areaIndex (0,2,4),true,(197801/500000)⟩, ⟨areaIndex (0,2,3),true,(487077/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 43,[38, 28, 30],⟨areaIndex (2,8,9),true,(86863/250000)⟩⟩, .regular ⟨.polynomial 45,[425, 423, 36],⟨areaIndex (4,5,7),true,(288031/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[426, 38, 422],⟨areaIndex (4,5,9),true,(76303/250000)⟩⟩, .regular ⟨.polynomial 78,[480, 469, 478, 14, 55],⟨areaIndex (0,2,5),true,(100417/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[481, 19, 479, 86, 56],⟨areaIndex (1,2,5),true,(27901/250000)⟩⟩, .regular ⟨.polynomial 75,[482, 48, 17, 460, 46],⟨areaIndex (1,2,4),true,(14449/125000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 445, 459, 20, 52],⟨areaIndex (1,2,3),true,(55119/500000)⟩⟩, .regular ⟨.polynomial 49,[0, 40, 457, 21, 420],⟨areaIndex (2,3,7),true,(107343/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 62, 23, 447, 385],⟨areaIndex (1,3,9),true,(118393/1000000)⟩⟩, .regular ⟨.polynomial 64,[18, 457, 472, 15, 59],⟨areaIndex (3,4,8),true,(133/1250)⟩⟩,
   .regular ⟨.polynomial 72,[473, 14, 17, 458, 60],⟨areaIndex (4,8,9),true,(60097/500000)⟩⟩, .regular ⟨.polynomial 51,[26, 46, 36, 439, 34],⟨areaIndex (1,5,8),true,(82771/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(82771/500000)⟩, ⟨areaIndex (4,8,9),true,(60097/500000)⟩, ⟨areaIndex (3,4,8),true,(133/1250)⟩,
   ⟨areaIndex (1,3,9),true,(118393/1000000)⟩, ⟨areaIndex (2,3,7),true,(107343/1000000)⟩, ⟨areaIndex (1,2,3),true,(55119/500000)⟩,
   ⟨areaIndex (1,2,4),true,(14449/125000)⟩, ⟨areaIndex (1,2,5),true,(27901/250000)⟩, ⟨areaIndex (0,2,5),true,(100417/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(76303/250000)⟩, ⟨areaIndex (4,5,7),true,(288031/1000000)⟩, ⟨areaIndex (2,8,9),true,(86863/250000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 73,[26, 47, 83, 440, 35],⟨areaIndex (2,5,8),true,(31317/200000)⟩⟩, .regular ⟨.polynomial 79,[15, 433, 12, 441, 52],⟨areaIndex (3,8,9),true,(167019/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 473, 68, 87, 453, 40, 60],⟨areaIndex (0,3,7),true,(51299/250000)⟩⟩, .regular ⟨.polynomial 53,[25, 465, 452, 28, 23, 8, 64],⟨areaIndex (0,2,7),true,(5981/31250)⟩⟩,
   .regular ⟨.polynomial 7,[24, 7, 475, 22, 23, 466, 68],⟨areaIndex (4,7,9),true,(39549/250000)⟩⟩, .regular ⟨.polynomial 9,[18, 467, 15, 10, 454, 32, 66],⟨areaIndex (2,5,7),true,(107129/500000)⟩⟩,
   .regular ⟨.polynomial 65,[72, 473, 18, 468, 457, 43, 395],⟨areaIndex (1,7,9),true,(11097/100000)⟩⟩, .regular ⟨.polynomial 13,[22, 87, 456, 73, 11, 16, 65],⟨areaIndex (3,4,7),true,(86933/500000)⟩⟩,
   .regular ⟨.polynomial 14,[35, 479, 486, 1, 495, 446, 72],⟨areaIndex (5,7,9),true,(2393/15625)⟩⟩, .regular ⟨.polynomial 15,[32, 441, 487, 20, 17, 7, 398],⟨areaIndex (0,8,9),true,(10957/62500)⟩⟩,
   .regular ⟨.polynomial 16,[44, 7, 472],⟨areaIndex (0,1,3),true,(49243/100000)⟩⟩, .regular ⟨.polynomial 67,[45, 482, 4],⟨areaIndex (0,1,9),true,(99551/250000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,9),true,(99551/250000)⟩, ⟨areaIndex (0,1,3),true,(49243/100000)⟩, ⟨areaIndex (0,8,9),true,(10957/62500)⟩,
   ⟨areaIndex (5,7,9),true,(2393/15625)⟩, ⟨areaIndex (3,4,7),true,(86933/500000)⟩, ⟨areaIndex (1,7,9),true,(11097/100000)⟩,
   ⟨areaIndex (2,5,7),true,(107129/500000)⟩, ⟨areaIndex (4,7,9),true,(39549/250000)⟩, ⟨areaIndex (0,2,7),true,(5981/31250)⟩,
   ⟨areaIndex (0,3,7),true,(51299/250000)⟩, ⟨areaIndex (3,8,9),true,(167019/1000000)⟩, ⟨areaIndex (2,5,8),true,(31317/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[8, 483, 52],⟨areaIndex (0,2,9),true,(84171/200000)⟩⟩, .regular ⟨.polynomial 68,[490, 488, 15],⟨areaIndex (0,3,4),true,(731/2500)⟩⟩,
   .regular ⟨.polynomial 17,[489, 4, 15],⟨areaIndex (0,4,9),true,(194253/500000)⟩⟩, .regular ⟨.polynomial 56,[477, 70, 7],⟨areaIndex (1,3,4),true,(402007/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[476, 16, 452],⟨areaIndex (1,4,5),true,(175771/500000)⟩⟩, .regular ⟨.polynomial 57,[72, 10, 12],⟨areaIndex (1,4,9),true,(404307/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[22, 68, 62],⟨areaIndex (2,3,8),true,(363501/1000000)⟩⟩, .regular ⟨.polynomial 20,[467, 18, 455],⟨areaIndex (2,4,5),true,(68517/200000)⟩⟩,
   .regular ⟨.polynomial 58,[469, 60, 15],⟨areaIndex (2,4,9),true,(387659/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 61, 12],⟨areaIndex (2,5,9),true,(503873/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[462, 20, 454],⟨areaIndex (3,5,9),true,(353019/1000000)⟩⟩, .regular ⟨.polynomial 59,[459, 24, 455],⟨areaIndex (4,5,9),true,(153097/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(153097/500000)⟩, ⟨areaIndex (3,5,9),true,(353019/1000000)⟩, ⟨areaIndex (2,5,9),true,(503873/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(387659/1000000)⟩, ⟨areaIndex (2,4,5),true,(68517/200000)⟩, ⟨areaIndex (2,3,8),true,(363501/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(404307/1000000)⟩, ⟨areaIndex (1,4,5),true,(175771/500000)⟩, ⟨areaIndex (1,3,4),true,(402007/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(194253/500000)⟩, ⟨areaIndex (0,3,4),true,(731/2500)⟩, ⟨areaIndex (0,2,9),true,(84171/200000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(1769/2500)⟩⟩, .regular ⟨.polynomial 23,[14],⟨areaIndex (0,3,4),false,(50757/100000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(597993/1000000)⟩⟩, .regular ⟨.polynomial 24,[51],⟨areaIndex (1,3,4),false,(612961/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(612341/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(346903/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(496127/1000000)⟩⟩, .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [55, 72] ⟨areaIndex (0,1,7),true,(3118/15625)⟩,
   .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [52, 5] ⟨areaIndex (1,4,7),true,(138341/1000000)⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(131483/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 496, 31, 2, 9],⟨areaIndex (0,1,7),false,(102351/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 495, 510, 65, 43, 42, 6],⟨areaIndex (2,5,8),false,(77781/200000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(77781/200000)⟩, ⟨areaIndex (0,1,7),false,(102351/250000)⟩, ⟨areaIndex (2,3,4),false,(131483/200000)⟩,
   ⟨areaIndex (1,4,7),true,(138341/1000000)⟩, ⟨areaIndex (0,1,7),true,(3118/15625)⟩, ⟨areaIndex (4,5,9),false,(496127/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(346903/500000)⟩, ⟨areaIndex (2,4,5),false,(612341/1000000)⟩, ⟨areaIndex (1,3,4),false,(612961/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(597993/1000000)⟩, ⟨areaIndex (0,3,4),false,(50757/100000)⟩, ⟨areaIndex (0,1,3),false,(1769/2500)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 496, 511, 66, 32, 503, 485],⟨areaIndex (2,7,8),true,(108301/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 497, 512, 67, 23, 21],⟨areaIndex (3,4,8),true,(53997/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 498, 513, 68, 23, 20],⟨areaIndex (4,8,9),true,(61649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[468, 32, 510, 7, 511, 39, 471],⟨areaIndex (5,7,8),true,(102603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[468, 80, 511, 36, 518, 66, 17],⟨areaIndex (3,5,7),true,(361647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[469, 81, 512, 37, 518, 22, 39],⟨areaIndex (3,7,8),true,(38077/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 517, 519, 17, 14],⟨areaIndex (1,3,8),false,(560609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 518, 520, 514, 481, 38],⟨areaIndex (7,8,9),true,(20989/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 36, 11, 506, 17, 18],⟨areaIndex (0,4,7),false,(486857/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 37, 12, 507, 510, 496, 24],⟨areaIndex (2,7,9),true,(68853/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[471, 5, 83, 508, 51, 72],⟨areaIndex (2,3,7),true,(6727/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[4, 5, 83, 509, 534, 525, 519],⟨areaIndex (0,5,7),true,(34331/250000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(34331/250000)⟩, ⟨areaIndex (2,3,7),true,(6727/62500)⟩, ⟨areaIndex (2,7,9),true,(68853/500000)⟩,
   ⟨areaIndex (0,4,7),false,(486857/1000000)⟩, ⟨areaIndex (7,8,9),true,(20989/200000)⟩, ⟨areaIndex (1,3,8),false,(560609/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(38077/250000)⟩, ⟨areaIndex (3,5,7),true,(361647/1000000)⟩, ⟨areaIndex (5,7,8),true,(102603/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(61649/500000)⟩, ⟨areaIndex (3,4,8),true,(53997/500000)⟩, ⟨areaIndex (2,7,8),true,(108301/1000000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 40, 497, 1, 55, 75, 31],⟨areaIndex (1,5,7),true,(240131/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 41, 498, 2, 80, 66, 509],⟨areaIndex (1,7,8),true,(134951/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[439, 9, 44, 3, 439],⟨areaIndex (3,5,7),false,(58511/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[21, 42, 5, 45, 22, 20],⟨areaIndex (4,5,7),false,(113729/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,5, true⟩,[1, 12, 10, 492, 78, 46],⟨areaIndex (2,5,8),true,(15959/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[1, 13, 487, 489, 59, 60, 520],⟨areaIndex (1,2,8),true,(50949/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[23, 486, 15, 490, 78, 541, 42],⟨areaIndex (0,1,8),true,(205329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[24, 487, 16, 491, 77, 63, 42],⟨areaIndex (0,2,8),true,(26977/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[25, 488, 17, 492, 76, 8, 527],⟨areaIndex (0,7,8),true,(74501/500000)⟩⟩, .regular ⟨.polynomial 30,[7, 17],⟨areaIndex (1,3,5),true,(186101/250000)⟩⟩,
   .regular ⟨.polynomial 31,[21, 18],⟨areaIndex (2,3,5),true,(358877/500000)⟩⟩, .regular ⟨.polynomial 32,[27, 56, 521],⟨areaIndex (0,1,3),true,(124437/250000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(124437/250000)⟩, ⟨areaIndex (2,3,5),true,(358877/500000)⟩, ⟨areaIndex (1,3,5),true,(186101/250000)⟩,
   ⟨areaIndex (0,7,8),true,(74501/500000)⟩, ⟨areaIndex (0,2,8),true,(26977/125000)⟩, ⟨areaIndex (0,1,8),true,(205329/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(50949/500000)⟩, ⟨areaIndex (2,5,8),true,(15959/100000)⟩, ⟨areaIndex (4,5,7),false,(113729/250000)⟩,
   ⟨areaIndex (3,5,7),false,(58511/100000)⟩, ⟨areaIndex (1,7,8),true,(134951/1000000)⟩, ⟨areaIndex (1,5,7),true,(240131/1000000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 33,[5, 535, 520],⟨areaIndex (0,1,4),true,(391329/1000000)⟩⟩, .regular ⟨.polynomial 60,[57, 58, 14],⟨areaIndex (0,2,3),true,(25211/50000)⟩⟩,
   .regular ⟨.polynomial 35,[6, 537, 510],⟨areaIndex (0,2,4),true,(50227/125000)⟩⟩, .regular ⟨.polynomial 61,[540, 538, 25],⟨areaIndex (0,3,4),true,(146997/500000)⟩⟩,
   .regular ⟨.polynomial 37,[539, 7, 498],⟨areaIndex (0,4,7),true,(167501/500000)⟩⟩, .regular ⟨.polynomial 62,[540, 55, 26],⟨areaIndex (0,4,9),true,(39161/100000)⟩⟩,
   .regular ⟨.polynomial 38,[528, 33, 58],⟨areaIndex (1,3,4),true,(405207/1000000)⟩⟩, .regular ⟨.polynomial 39,[529, 17, 25],⟨areaIndex (1,3,8),true,(380259/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[35, 61, 63],⟨areaIndex (1,4,9),true,(407507/1000000)⟩⟩, .regular ⟨.polynomial 63,[22, 518, 61],⟨areaIndex (2,3,4),true,(187249/500000)⟩⟩,
   .regular ⟨.polynomial 76,[23, 33, 28],⟨areaIndex (2,3,8),true,(368241/1000000)⟩⟩, .regular ⟨.polynomial 40,[519, 18, 507],⟨areaIndex (2,4,5),true,(34559/100000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(34559/100000)⟩, ⟨areaIndex (2,3,8),true,(368241/1000000)⟩, ⟨areaIndex (2,3,4),true,(187249/500000)⟩,
   ⟨areaIndex (1,4,9),true,(407507/1000000)⟩, ⟨areaIndex (1,3,8),true,(380259/1000000)⟩, ⟨areaIndex (1,3,4),true,(405207/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(39161/100000)⟩, ⟨areaIndex (0,4,7),true,(167501/500000)⟩, ⟨areaIndex (0,3,4),true,(146997/500000)⟩,
   ⟨areaIndex (0,2,4),true,(50227/125000)⟩, ⟨areaIndex (0,2,3),true,(25211/50000)⟩, ⟨areaIndex (0,1,4),true,(391329/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 42,[66, 26, 63],⟨areaIndex (2,5,9),true,(126279/250000)⟩⟩, .regular ⟨.polynomial 43,[36, 27, 29],⟨areaIndex (2,8,9),true,(43869/125000)⟩⟩,
   .regular ⟨.polynomial 45,[510, 508, 34],⟨areaIndex (4,5,7),true,(288603/1000000)⟩⟩, .regular ⟨.polynomial 77,[511, 36, 507],⟨areaIndex (4,5,9),true,(154649/500000)⟩⟩,
   .regular ⟨.polynomial 78,[565, 554, 563, 14, 51],⟨areaIndex (0,2,5),true,(51469/500000)⟩⟩, .regular ⟨.polynomial 46,[566, 19, 564, 82, 52],⟨areaIndex (1,2,5),true,(4493/40000)⟩⟩,
   .regular ⟨.polynomial 75,[567, 45, 17, 545, 43],⟨areaIndex (1,2,4),true,(120319/1000000)⟩⟩, .regular ⟨.polynomial 48,[1, 530, 544, 20, 49],⟨areaIndex (1,2,3),true,(55633/500000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 39, 542, 21, 505],⟨areaIndex (2,3,7),true,(13523/125000)⟩⟩, .regular ⟨.polynomial 1,[1, 58, 23, 532, 470],⟨areaIndex (1,3,9),true,(59817/500000)⟩⟩,
   .regular ⟨.polynomial 64,[18, 542, 557, 15, 55],⟨areaIndex (3,4,8),true,(108739/1000000)⟩⟩, .regular ⟨.polynomial 72,[558, 14, 17, 543, 56],⟨areaIndex (4,8,9),true,(62139/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(62139/500000)⟩, ⟨areaIndex (3,4,8),true,(108739/1000000)⟩, ⟨areaIndex (1,3,9),true,(59817/500000)⟩,
   ⟨areaIndex (2,3,7),true,(13523/125000)⟩, ⟨areaIndex (1,2,3),true,(55633/500000)⟩, ⟨areaIndex (1,2,4),true,(120319/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(4493/40000)⟩, ⟨areaIndex (0,2,5),true,(51469/500000)⟩, ⟨areaIndex (4,5,9),true,(154649/500000)⟩,
   ⟨areaIndex (4,5,7),true,(288603/1000000)⟩, ⟨areaIndex (2,8,9),true,(43869/125000)⟩, ⟨areaIndex (2,5,9),true,(126279/250000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 51,[26, 44, 35, 524, 33],⟨areaIndex (1,5,8),true,(168703/1000000)⟩⟩, .regular ⟨.polynomial 73,[26, 45, 79, 525, 34],⟨areaIndex (2,5,8),true,(79959/500000)⟩⟩,
   .regular ⟨.polynomial 79,[15, 518, 12, 526, 50],⟨areaIndex (3,8,9),true,(85991/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 558, 64, 83, 538, 39, 57],⟨areaIndex (0,3,7),true,(53/250)⟩⟩,
   .regular ⟨.polynomial 53,[25, 550, 537, 28, 23, 8, 60],⟨areaIndex (0,2,7),true,(98647/500000)⟩⟩, .regular ⟨.polynomial 7,[24, 7, 560, 22, 23, 551, 64],⟨areaIndex (4,7,9),true,(40341/250000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 552, 15, 10, 539, 32, 62],⟨areaIndex (2,5,7),true,(54441/250000)⟩⟩, .regular ⟨.polynomial 65,[68, 558, 18, 553, 542, 42, 480],⟨areaIndex (1,7,9),true,(112611/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[581, 9, 12, 567, 30, 552, 67],⟨areaIndex (2,4,8),true,(19037/200000)⟩⟩, .regular ⟨.polynomial 13,[23, 84, 542, 70, 12, 17, 63],⟨areaIndex (3,4,7),true,(35643/200000)⟩⟩,
   .regular ⟨.polynomial 14,[36, 565, 572, 2, 581, 532, 69],⟨areaIndex (5,7,9),true,(154461/1000000)⟩⟩, .regular ⟨.polynomial 15,[33, 527, 573, 21, 18, 8, 484],⟨areaIndex (0,8,9),true,(89587/500000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(89587/500000)⟩, ⟨areaIndex (5,7,9),true,(154461/1000000)⟩, ⟨areaIndex (3,4,7),true,(35643/200000)⟩,
   ⟨areaIndex (2,4,8),true,(19037/200000)⟩, ⟨areaIndex (1,7,9),true,(112611/1000000)⟩, ⟨areaIndex (2,5,7),true,(54441/250000)⟩,
   ⟨areaIndex (4,7,9),true,(40341/250000)⟩, ⟨areaIndex (0,2,7),true,(98647/500000)⟩, ⟨areaIndex (0,3,7),true,(53/250)⟩,
   ⟨areaIndex (3,8,9),true,(85991/500000)⟩, ⟨areaIndex (2,5,8),true,(79959/500000)⟩, ⟨areaIndex (1,5,8),true,(168703/1000000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 16,[64, 8, 558],⟨areaIndex (0,1,3),true,(63069/125000)⟩⟩, .regular ⟨.polynomial 67,[65, 568, 5],⟨areaIndex (0,1,9),true,(405163/1000000)⟩⟩,
   .regular ⟨.polynomial 81,[42, 573, 5],⟨areaIndex (0,2,4),true,(404001/1000000)⟩⟩, .regular ⟨.polynomial 55,[10, 570, 53],⟨areaIndex (0,2,9),true,(107/250)⟩⟩,
   .regular ⟨.polynomial 68,[577, 575, 17],⟨areaIndex (0,3,4),true,(294739/1000000)⟩⟩, .regular ⟨.polynomial 17,[576, 5, 17],⟨areaIndex (0,4,9),true,(99113/250000)⟩⟩,
   .regular ⟨.polynomial 56,[564, 69, 8],⟨areaIndex (1,3,4),true,(102389/250000)⟩⟩, .regular ⟨.polynomial 18,[563, 18, 539],⟨areaIndex (1,4,5),true,(354703/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[71, 12, 14],⟨areaIndex (1,4,9),true,(103079/250000)⟩⟩, .regular ⟨.polynomial 69,[24, 68, 63],⟨areaIndex (2,3,8),true,(368793/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[13, 20, 542],⟨areaIndex (2,4,5),true,(348103/1000000)⟩⟩, .regular ⟨.polynomial 58,[556, 61, 17],⟨areaIndex (2,4,9),true,(39207/100000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(39207/100000)⟩, ⟨areaIndex (2,4,5),true,(348103/1000000)⟩, ⟨areaIndex (2,3,8),true,(368793/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(103079/250000)⟩, ⟨areaIndex (1,4,5),true,(354703/1000000)⟩, ⟨areaIndex (1,3,4),true,(102389/250000)⟩,
   ⟨areaIndex (0,4,9),true,(99113/250000)⟩, ⟨areaIndex (0,3,4),true,(294739/1000000)⟩, ⟨areaIndex (0,2,9),true,(107/250)⟩,
   ⟨areaIndex (0,2,4),true,(404001/1000000)⟩, ⟨areaIndex (0,1,9),true,(405163/1000000)⟩, ⟨areaIndex (0,1,3),true,(63069/125000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 21,[17, 62, 13],⟨areaIndex (2,5,9),true,(509931/1000000)⟩⟩, .regular ⟨.polynomial 22,[549, 22, 541],⟨areaIndex (3,5,9),true,(178991/500000)⟩⟩,
   .regular ⟨.polynomial 59,[546, 26, 542],⟨areaIndex (4,5,9),true,(155139/500000)⟩⟩, .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(705261/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(61931/125000)⟩⟩, .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(147611/250000)⟩⟩,
   .regular ⟨.polynomial 24,[53],⟨areaIndex (1,3,4),false,(608671/1000000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(60793/100000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(344861/500000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(490069/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [57, 73] ⟨areaIndex (0,1,7),true,(205091/1000000)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [54, 5] ⟨areaIndex (1,4,7),true,(141649/1000000)⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(141649/1000000)⟩, ⟨areaIndex (0,1,7),true,(205091/1000000)⟩, ⟨areaIndex (4,5,9),false,(490069/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(344861/500000)⟩, ⟨areaIndex (2,4,5),false,(60793/100000)⟩, ⟨areaIndex (1,3,4),false,(608671/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(147611/250000)⟩, ⟨areaIndex (0,3,4),false,(61931/125000)⟩, ⟨areaIndex (0,1,3),false,(705261/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(155139/500000)⟩, ⟨areaIndex (3,5,9),true,(178991/500000)⟩, ⟨areaIndex (2,5,9),true,(509931/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(651897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[7, 581, 596, 66, 44, 43, 5],⟨areaIndex (2,5,8),false,(95629/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[8, 582, 597, 67, 33, 589, 571],⟨areaIndex (2,7,8),true,(109427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[9, 583, 598, 68, 22, 20],⟨areaIndex (3,4,8),true,(27733/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[10, 584, 599, 69, 22, 19],⟨areaIndex (4,8,9),true,(127387/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[554, 33, 596, 6, 597, 40, 557],⟨areaIndex (5,7,8),true,(103021/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[554, 80, 597, 37, 604, 67, 16],⟨areaIndex (3,5,7),true,(91011/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[555, 81, 598, 38, 604, 21, 40],⟨areaIndex (3,7,8),true,(77593/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[15, 4, 603, 605, 16, 13],⟨areaIndex (1,3,8),false,(554747/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[16, 5, 604, 606, 600, 567, 39],⟨areaIndex (7,8,9),true,(13229/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[15, 36, 10, 592, 16, 17],⟨areaIndex (0,4,7),false,(239061/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[16, 37, 11, 593, 596, 582, 23],⟨areaIndex (2,7,9),true,(27739/200000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(27739/200000)⟩, ⟨areaIndex (0,4,7),false,(239061/500000)⟩, ⟨areaIndex (7,8,9),true,(13229/125000)⟩,
   ⟨areaIndex (1,3,8),false,(554747/1000000)⟩, ⟨areaIndex (3,7,8),true,(77593/500000)⟩, ⟨areaIndex (3,5,7),true,(91011/250000)⟩,
   ⟨areaIndex (5,7,8),true,(103021/1000000)⟩, ⟨areaIndex (4,8,9),true,(127387/1000000)⟩, ⟨areaIndex (3,4,8),true,(27733/250000)⟩,
   ⟨areaIndex (2,7,8),true,(109427/1000000)⟩, ⟨areaIndex (2,5,8),false,(95629/250000)⟩, ⟨areaIndex (2,3,4),false,(651897/1000000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[17, 38, 12, 594, 17],⟨areaIndex (3,4,7),false,(187011/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[558, 6, 84, 595, 53, 74],⟨areaIndex (2,3,7),true,(108453/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 84, 596, 621, 612, 606],⟨areaIndex (0,5,7),true,(138247/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[14, 41, 584, 1, 57, 77, 31],⟨areaIndex (1,5,7),true,(242821/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[15, 42, 585, 2, 82, 68, 596],⟨areaIndex (1,7,8),true,(136413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,4,5, true⟩,[20, 42, 5, 46, 21, 19],⟨areaIndex (4,5,7),false,(448471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[0, 12, 572, 574, 59, 60, 605],⟨areaIndex (1,2,8),true,(103283/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 571, 14, 575, 78, 626, 41],⟨areaIndex (0,1,8),true,(52213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 572, 15, 576, 41, 63, 40],⟨areaIndex (0,2,8),true,(221757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 573, 16, 577, 76, 6, 612],⟨areaIndex (0,7,8),true,(30137/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[24, 574, 17, 578, 35, 33],⟨areaIndex (2,5,8),true,(40707/250000)⟩⟩, .regular ⟨.polynomial 30,[6, 17],⟨areaIndex (1,3,5),true,(186571/250000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,3,5),true,(186571/250000)⟩, ⟨areaIndex (2,5,8),true,(40707/250000)⟩, ⟨areaIndex (0,7,8),true,(30137/200000)⟩,
   ⟨areaIndex (0,2,8),true,(221757/1000000)⟩, ⟨areaIndex (0,1,8),true,(52213/250000)⟩, ⟨areaIndex (1,2,8),true,(103283/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(448471/1000000)⟩, ⟨areaIndex (1,7,8),true,(136413/1000000)⟩, ⟨areaIndex (1,5,7),true,(242821/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(138247/1000000)⟩, ⟨areaIndex (2,3,7),true,(108453/1000000)⟩, ⟨areaIndex (3,4,7),false,(187011/500000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.polynomial 31,[21, 18],⟨areaIndex (2,3,5),true,(359649/500000)⟩⟩, .regular ⟨.polynomial 32,[26, 57, 607],⟨areaIndex (0,1,3),true,(510091/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[6, 621, 606],⟨areaIndex (0,1,4),true,(98713/250000)⟩⟩, .regular ⟨.polynomial 60,[58, 59, 13],⟨areaIndex (0,2,3),true,(517747/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7, 623, 55],⟨areaIndex (0,2,4),true,(204971/500000)⟩⟩, .regular ⟨.polynomial 61,[626, 624, 25],⟨areaIndex (0,3,4),true,(74233/250000)⟩⟩,
   .regular ⟨.polynomial 37,[625, 8, 584],⟨areaIndex (0,4,7),true,(67337/200000)⟩⟩, .regular ⟨.polynomial 62,[626, 55, 26],⟨areaIndex (0,4,9),true,(399561/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[614, 32, 58],⟨areaIndex (1,3,4),true,(6451/15625)⟩⟩, .regular ⟨.polynomial 39,[615, 16, 25],⟨areaIndex (1,3,8),true,(384599/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[34, 62, 64],⟨areaIndex (1,4,9),true,(51953/125000)⟩⟩, .regular ⟨.polynomial 82,[19, 63, 60],⟨areaIndex (1,5,9),true,(509893/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(509893/1000000)⟩, ⟨areaIndex (1,4,9),true,(51953/125000)⟩, ⟨areaIndex (1,3,8),true,(384599/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(6451/15625)⟩, ⟨areaIndex (0,4,9),true,(399561/1000000)⟩, ⟨areaIndex (0,4,7),true,(67337/200000)⟩,
   ⟨areaIndex (0,3,4),true,(74233/250000)⟩, ⟨areaIndex (0,2,4),true,(204971/500000)⟩, ⟨areaIndex (0,2,3),true,(517747/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(98713/250000)⟩, ⟨areaIndex (0,1,3),true,(510091/1000000)⟩, ⟨areaIndex (2,3,5),true,(359649/500000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.polynomial 63,[22, 605, 62],⟨areaIndex (2,3,4),true,(94917/250000)⟩⟩, .regular ⟨.polynomial 76,[23, 34, 29],⟨areaIndex (2,3,8),true,(186533/500000)⟩⟩,
   .regular ⟨.polynomial 40,[65, 15, 594],⟨areaIndex (2,4,5),true,(351013/1000000)⟩⟩, .regular ⟨.polynomial 42,[68, 27, 64],⟨areaIndex (2,5,9),true,(12773/25000)⟩⟩,
   .regular ⟨.polynomial 43,[37, 28, 30],⟨areaIndex (2,8,9),true,(176977/500000)⟩⟩, .regular ⟨.polynomial 45,[597, 595, 35],⟨areaIndex (4,5,7),true,(289021/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[598, 37, 594],⟨areaIndex (4,5,9),true,(313387/1000000)⟩⟩, .regular ⟨.polynomial 78,[652, 641, 650, 15, 51],⟨areaIndex (0,2,5),true,(105063/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[653, 20, 651, 84, 52],⟨areaIndex (1,2,5),true,(113081/1000000)⟩⟩, .regular ⟨.polynomial 48,[0, 616, 630, 20, 48],⟨areaIndex (1,2,3),true,(22447/200000)⟩⟩,
   .regular ⟨.polynomial 49,[0, 39, 628, 21, 591],⟨areaIndex (2,3,7),true,(21791/200000)⟩⟩, .regular ⟨.polynomial 1,[1, 57, 23, 618, 556],⟨areaIndex (1,3,9),true,(60409/500000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(60409/500000)⟩, ⟨areaIndex (2,3,7),true,(21791/200000)⟩, ⟨areaIndex (1,2,3),true,(22447/200000)⟩,
   ⟨areaIndex (1,2,5),true,(113081/1000000)⟩, ⟨areaIndex (0,2,5),true,(105063/1000000)⟩, ⟨areaIndex (4,5,9),true,(313387/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(289021/1000000)⟩, ⟨areaIndex (2,8,9),true,(176977/500000)⟩, ⟨areaIndex (2,5,9),true,(12773/25000)⟩,
   ⟨areaIndex (2,4,5),true,(351013/1000000)⟩, ⟨areaIndex (2,3,8),true,(186533/500000)⟩, ⟨areaIndex (2,3,4),true,(94917/250000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 64,[18, 628, 643, 15, 54],⟨areaIndex (3,4,8),true,(55899/500000)⟩⟩, .regular ⟨.polynomial 72,[644, 14, 17, 629, 55],⟨areaIndex (4,8,9),true,(64199/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 60, 648, 10, 559],⟨areaIndex (0,5,9),true,(198629/1000000)⟩⟩, .regular ⟨.polynomial 83,[12, 603, 11, 607, 53],⟨areaIndex (2,5,8),true,(10223/62500)⟩⟩,
   .regular ⟨.polynomial 79,[14, 604, 11, 612, 50],⟨areaIndex (3,8,9),true,(88379/500000)⟩⟩, .regular ⟨.polynomial 5,[28, 644, 63, 84, 624, 38, 56],⟨areaIndex (0,3,7),true,(54507/250000)⟩⟩,
   .regular ⟨.polynomial 53,[25, 636, 623, 28, 23, 8, 59],⟨areaIndex (0,2,7),true,(6333/31250)⟩⟩, .regular ⟨.polynomial 7,[24, 7, 646, 22, 23, 637, 63],⟨areaIndex (4,7,9),true,(20601/125000)⟩⟩,
   .regular ⟨.polynomial 9,[17, 638, 14, 10, 625, 32, 61],⟨areaIndex (2,5,7),true,(220951/1000000)⟩⟩, .regular ⟨.polynomial 65,[67, 644, 17, 639, 628, 41, 566],⟨areaIndex (1,7,9),true,(113991/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[667, 9, 12, 653, 30, 638, 66],⟨areaIndex (2,4,8),true,(19563/200000)⟩⟩, .regular ⟨.polynomial 84,[26, 53, 59, 619, 641, 615, 46],⟨areaIndex (1,5,8),true,(5377/31250)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(5377/31250)⟩, ⟨areaIndex (2,4,8),true,(19563/200000)⟩, ⟨areaIndex (1,7,9),true,(113991/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(220951/1000000)⟩, ⟨areaIndex (4,7,9),true,(20601/125000)⟩, ⟨areaIndex (0,2,7),true,(6333/31250)⟩,
   ⟨areaIndex (0,3,7),true,(54507/250000)⟩, ⟨areaIndex (3,8,9),true,(88379/500000)⟩, ⟨areaIndex (2,5,8),true,(10223/62500)⟩,
   ⟨areaIndex (0,5,9),true,(198629/1000000)⟩, ⟨areaIndex (4,8,9),true,(64199/500000)⟩, ⟨areaIndex (3,4,8),true,(55899/500000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 85,[33, 612, 640, 9, 655, 24, 62],⟨areaIndex (0,1,8),true,(104693/500000)⟩⟩, .regular ⟨.polynomial 13,[24, 86, 630, 71, 14, 18, 64],⟨areaIndex (3,4,7),true,(457/2500)⟩⟩,
   .regular ⟨.polynomial 14,[38, 653, 660, 4, 669, 620, 70],⟨areaIndex (5,7,9),true,(155767/1000000)⟩⟩, .regular ⟨.polynomial 15,[35, 615, 661, 22, 19, 10, 572],⟨areaIndex (0,8,9),true,(182441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[65, 10, 646],⟨areaIndex (0,1,3),true,(516119/1000000)⟩⟩, .regular ⟨.polynomial 86,[4, 660, 645],⟨areaIndex (0,1,4),true,(197693/500000)⟩⟩,
   .regular ⟨.polynomial 67,[67, 657, 8],⟨areaIndex (0,1,9),true,(206041/500000)⟩⟩, .regular ⟨.polynomial 81,[46, 662, 8],⟨areaIndex (0,2,4),true,(103143/250000)⟩⟩,
   .regular ⟨.polynomial 55,[13, 659, 56],⟨areaIndex (0,2,9),true,(434351/1000000)⟩⟩, .regular ⟨.polynomial 68,[666, 664, 20],⟨areaIndex (0,3,4),true,(148899/500000)⟩⟩,
   .regular ⟨.polynomial 17,[665, 6, 20],⟨areaIndex (0,4,9),true,(403839/1000000)⟩⟩, .regular ⟨.polynomial 56,[653, 71, 9],⟨areaIndex (1,3,4),true,(417449/1000000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(417449/1000000)⟩, ⟨areaIndex (0,4,9),true,(403839/1000000)⟩, ⟨areaIndex (0,3,4),true,(148899/500000)⟩,
   ⟨areaIndex (0,2,9),true,(434351/1000000)⟩, ⟨areaIndex (0,2,4),true,(103143/250000)⟩, ⟨areaIndex (0,1,9),true,(206041/500000)⟩,
   ⟨areaIndex (0,1,4),true,(197693/500000)⟩, ⟨areaIndex (0,1,3),true,(516119/1000000)⟩, ⟨areaIndex (0,8,9),true,(182441/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(155767/1000000)⟩, ⟨areaIndex (3,4,7),true,(457/2500)⟩, ⟨areaIndex (0,1,8),true,(104693/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 18,[652, 12, 628],⟨areaIndex (1,4,5),true,(22379/62500)⟩⟩, .regular ⟨.polynomial 57,[73, 15, 17],⟨areaIndex (1,4,9),true,(13139/31250)⟩⟩,
   .regular ⟨.polynomial 69,[27, 71, 66],⟨areaIndex (2,3,8),true,(5837/15625)⟩⟩, .regular ⟨.polynomial 20,[16, 23, 631],⟨areaIndex (2,4,5),true,(354383/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[645, 64, 20],⟨areaIndex (2,4,9),true,(396503/1000000)⟩⟩, .regular ⟨.polynomial 21,[20, 65, 14],⟨areaIndex (2,5,9),true,(515413/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[638, 25, 630],⟨areaIndex (3,5,9),true,(181379/500000)⟩⟩, .regular ⟨.polynomial 59,[635, 29, 631],⟨areaIndex (4,5,9),true,(157199/500000)⟩⟩,
   .regular ⟨.polynomial 23,[10],⟨areaIndex (0,1,3),false,(351101/500000)⟩⟩, .regular ⟨.polynomial 23,[16],⟨areaIndex (0,3,4),false,(483881/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[10],⟨areaIndex (0,1,4),false,(582551/1000000)⟩⟩, .regular ⟨.polynomial 24,[17],⟨areaIndex (1,3,4),false,(302307/500000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,3,4),false,(302307/500000)⟩, ⟨areaIndex (0,1,4),false,(582551/1000000)⟩, ⟨areaIndex (0,3,4),false,(483881/1000000)⟩,
   ⟨areaIndex (0,1,3),false,(351101/500000)⟩, ⟨areaIndex (4,5,9),true,(157199/500000)⟩, ⟨areaIndex (3,5,9),true,(181379/500000)⟩,
   ⟨areaIndex (2,5,9),true,(515413/1000000)⟩, ⟨areaIndex (2,4,9),true,(396503/1000000)⟩, ⟨areaIndex (2,4,5),true,(354383/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5837/15625)⟩, ⟨areaIndex (1,4,9),true,(13139/31250)⟩, ⟨areaIndex (1,4,5),true,(22379/62500)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

def steps52 : List Step :=
  [.regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(603497/1000000)⟩⟩, .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(342801/500000)⟩⟩,
   .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(484587/1000000)⟩⟩, .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [21, 76] ⟨areaIndex (0,1,7),true,(210593/1000000)⟩,
   .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [57, 5] ⟨areaIndex (1,4,7),true,(72479/500000)⟩, .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(645617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,1, true⟩,[9, 672, 36, 2, 9],⟨areaIndex (0,1,7),false,(195587/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 671, 686, 30, 47, 46, 6],⟨areaIndex (2,5,8),false,(75197/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 672, 687, 31, 37, 679, 661],⟨areaIndex (2,7,8),true,(22101/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 673, 688, 32, 23, 21],⟨areaIndex (3,4,8),true,(114183/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 674, 689, 33, 23, 20],⟨areaIndex (4,8,9),true,(131591/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[644, 37, 686, 7, 687, 35, 647],⟨areaIndex (5,7,8),true,(51733/500000)⟩⟩]

def state52 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(51733/500000)⟩, ⟨areaIndex (4,8,9),true,(131591/1000000)⟩, ⟨areaIndex (3,4,8),true,(114183/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(22101/200000)⟩, ⟨areaIndex (2,5,8),false,(75197/200000)⟩, ⟨areaIndex (0,1,7),false,(195587/500000)⟩,
   ⟨areaIndex (2,3,4),false,(645617/1000000)⟩, ⟨areaIndex (1,4,7),true,(72479/500000)⟩, ⟨areaIndex (0,1,7),true,(210593/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(484587/1000000)⟩, ⟨areaIndex (2,5,9),false,(342801/500000)⟩, ⟨areaIndex (2,4,5),false,(603497/1000000)⟩] ++ state51

theorem steps52_checked : replayFast facts clauses state51 steps52 = some state52 := by decide +kernel

def steps53 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[644, 84, 687, 41, 694, 71, 17],⟨areaIndex (3,5,7),true,(366359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[645, 85, 688, 42, 694, 22, 44],⟨areaIndex (3,7,8),true,(31591/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 693, 695, 17, 14],⟨areaIndex (1,3,8),false,(274243/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 694, 696, 690, 657, 43],⟨areaIndex (7,8,9),true,(106801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,0,4, false⟩,[16, 38, 11, 682, 17, 18],⟨areaIndex (0,4,7),false,(469289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 39, 12, 683, 686, 672, 24],⟨areaIndex (2,7,9),true,(139683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[18, 40, 13, 684, 18],⟨areaIndex (3,4,7),false,(5729/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[648, 6, 87, 685, 57, 78],⟨areaIndex (2,3,7),true,(54609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 87, 686, 711, 702, 696],⟨areaIndex (0,5,7),true,(139259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 43, 674, 1, 60, 81, 32],⟨areaIndex (1,5,7),true,(30717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 44, 675, 2, 87, 72, 686],⟨areaIndex (1,7,8),true,(27583/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[21, 44, 5, 50, 678, 28],⟨areaIndex (3,7,9),true,(23759/250000)⟩⟩]

def state53 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(23759/250000)⟩, ⟨areaIndex (1,7,8),true,(27583/200000)⟩, ⟨areaIndex (1,5,7),true,(30717/125000)⟩,
   ⟨areaIndex (0,5,7),true,(139259/1000000)⟩, ⟨areaIndex (2,3,7),true,(54609/500000)⟩, ⟨areaIndex (3,4,7),false,(5729/15625)⟩,
   ⟨areaIndex (2,7,9),true,(139683/1000000)⟩, ⟨areaIndex (0,4,7),false,(469289/1000000)⟩, ⟨areaIndex (7,8,9),true,(106801/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(274243/500000)⟩, ⟨areaIndex (3,7,8),true,(31591/200000)⟩, ⟨areaIndex (3,5,7),true,(366359/1000000)⟩] ++ state52

theorem steps53_checked : replayFast facts clauses state52 steps53 = some state53 := by decide +kernel

def steps54 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 660, 13, 664, 42, 715, 41],⟨areaIndex (0,1,8),true,(212269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,2, false⟩,[22, 661, 14, 665, 41, 65, 40],⟨areaIndex (0,2,8),true,(113637/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[23, 662, 15, 666, 79, 5, 701],⟨areaIndex (0,7,8),true,(19041/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[24, 663, 16, 667, 35, 33],⟨areaIndex (2,5,8),true,(166927/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[5, 16],⟨areaIndex (1,3,5),true,(748231/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 17],⟨areaIndex (2,3,5),true,(720821/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[26, 60, 696],⟨areaIndex (0,1,3),true,(521621/1000000)⟩⟩, .regular ⟨.polynomial 33,[6, 710, 695],⟨areaIndex (0,1,4),true,(398269/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[61, 62, 12],⟨areaIndex (0,2,3),true,(264951/500000)⟩⟩, .regular ⟨.polynomial 35,[7, 712, 58],⟨areaIndex (0,2,4),true,(418089/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[715, 713, 24],⟨areaIndex (0,3,4),true,(300183/1000000)⟩⟩, .regular ⟨.polynomial 37,[714, 8, 673],⟨areaIndex (0,4,7),true,(42291/125000)⟩⟩]

def state54 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(42291/125000)⟩, ⟨areaIndex (0,3,4),true,(300183/1000000)⟩, ⟨areaIndex (0,2,4),true,(418089/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(264951/500000)⟩, ⟨areaIndex (0,1,4),true,(398269/1000000)⟩, ⟨areaIndex (0,1,3),true,(521621/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(720821/1000000)⟩, ⟨areaIndex (1,3,5),true,(748231/1000000)⟩, ⟨areaIndex (2,5,8),true,(166927/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(19041/125000)⟩, ⟨areaIndex (0,2,8),true,(113637/500000)⟩, ⟨areaIndex (0,1,8),true,(212269/1000000)⟩] ++ state53

theorem steps54_checked : replayFast facts clauses state53 steps54 = some state54 := by decide +kernel

def steps55 : List Step :=
  [.regular ⟨.polynomial 62,[715, 56, 25],⟨areaIndex (0,4,9),true,(50879/125000)⟩⟩, .regular ⟨.polynomial 38,[703, 32, 59],⟨areaIndex (1,3,4),true,(210379/500000)⟩⟩,
   .regular ⟨.polynomial 71,[33, 64, 66],⟨areaIndex (1,4,9),true,(423757/1000000)⟩⟩, .regular ⟨.polynomial 82,[17, 65, 60],⟨areaIndex (1,5,9),true,(257747/500000)⟩⟩,
   .regular ⟨.polynomial 63,[20, 693, 62],⟨areaIndex (2,3,4),true,(192509/500000)⟩⟩, .regular ⟨.polynomial 76,[21, 32, 27],⟨areaIndex (2,3,8),true,(188839/500000)⟩⟩,
   .regular ⟨.polynomial 40,[67, 14, 682],⟨areaIndex (2,4,5),true,(178871/500000)⟩⟩, .regular ⟨.polynomial 42,[70, 25, 64],⟨areaIndex (2,5,9),true,(516401/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[35, 26, 28],⟨areaIndex (2,8,9),true,(356989/1000000)⟩⟩, .regular ⟨.polynomial 45,[685, 683, 33],⟨areaIndex (4,5,7),true,(144733/500000)⟩⟩,
   .regular ⟨.polynomial 77,[686, 35, 682],⟨areaIndex (4,5,9),true,(317591/1000000)⟩⟩, .regular ⟨.polynomial 78,[740, 729, 738, 14, 50],⟨areaIndex (0,2,5),true,(107131/1000000)⟩⟩]

def state55 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(107131/1000000)⟩, ⟨areaIndex (4,5,9),true,(317591/1000000)⟩, ⟨areaIndex (4,5,7),true,(144733/500000)⟩,
   ⟨areaIndex (2,8,9),true,(356989/1000000)⟩, ⟨areaIndex (2,5,9),true,(516401/1000000)⟩, ⟨areaIndex (2,4,5),true,(178871/500000)⟩,
   ⟨areaIndex (2,3,8),true,(188839/500000)⟩, ⟨areaIndex (2,3,4),true,(192509/500000)⟩, ⟨areaIndex (1,5,9),true,(257747/500000)⟩,
   ⟨areaIndex (1,4,9),true,(423757/1000000)⟩, ⟨areaIndex (1,3,4),true,(210379/500000)⟩, ⟨areaIndex (0,4,9),true,(50879/125000)⟩] ++ state54

theorem steps55_checked : replayFast facts clauses state54 steps55 = some state55 := by decide +kernel

def steps56 : List Step :=
  [.regular ⟨.polynomial 46,[741, 19, 739, 86, 51],⟨areaIndex (1,2,5),true,(2849/25000)⟩⟩, .regular ⟨.polynomial 75,[742, 44, 17, 720, 42],⟨areaIndex (1,2,4),true,(129149/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[1, 705, 719, 20, 48],⟨areaIndex (1,2,3),true,(22647/200000)⟩⟩, .regular ⟨.polynomial 49,[0, 38, 717, 21, 680],⟨areaIndex (2,3,7),true,(27433/250000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 57, 23, 707, 645],⟨areaIndex (1,3,9),true,(122009/1000000)⟩⟩, .regular ⟨.polynomial 64,[18, 717, 732, 15, 54],⟨areaIndex (3,4,8),true,(28773/250000)⟩⟩,
   .regular ⟨.polynomial 72,[733, 15, 17, 718, 55],⟨areaIndex (4,8,9),true,(132629/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 60, 737, 11, 648],⟨areaIndex (0,5,9),true,(6303/31250)⟩⟩,
   .regular ⟨.polynomial 83,[13, 692, 12, 696, 53],⟨areaIndex (2,5,8),true,(83881/500000)⟩⟩, .regular ⟨.polynomial 79,[15, 693, 12, 701, 49],⟨areaIndex (3,8,9),true,(4543/25000)⟩⟩,
   .regular ⟨.polynomial 5,[28, 733, 63, 87, 713, 37, 56],⟨areaIndex (0,3,7),true,(111947/500000)⟩⟩, .regular ⟨.polynomial 53,[25, 725, 712, 28, 23, 8, 59],⟨areaIndex (0,2,7),true,(207907/1000000)⟩⟩]

def state56 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(207907/1000000)⟩, ⟨areaIndex (0,3,7),true,(111947/500000)⟩, ⟨areaIndex (3,8,9),true,(4543/25000)⟩,
   ⟨areaIndex (2,5,8),true,(83881/500000)⟩, ⟨areaIndex (0,5,9),true,(6303/31250)⟩, ⟨areaIndex (4,8,9),true,(132629/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28773/250000)⟩, ⟨areaIndex (1,3,9),true,(122009/1000000)⟩, ⟨areaIndex (2,3,7),true,(27433/250000)⟩,
   ⟨areaIndex (1,2,3),true,(22647/200000)⟩, ⟨areaIndex (1,2,4),true,(129149/1000000)⟩, ⟨areaIndex (1,2,5),true,(2849/25000)⟩] ++ state55

theorem steps56_checked : replayFast facts clauses state55 steps56 = some state56 := by decide +kernel

def steps57 : List Step :=
  [.regular ⟨.polynomial 7,[24, 7, 735, 22, 23, 726, 63],⟨areaIndex (4,7,9),true,(84209/500000)⟩⟩, .regular ⟨.polynomial 9,[18, 727, 15, 10, 714, 32, 61],⟨areaIndex (2,5,7),true,(22433/100000)⟩⟩,
   .regular ⟨.polynomial 65,[67, 733, 18, 728, 717, 40, 655],⟨areaIndex (1,7,9),true,(57671/500000)⟩⟩, .regular ⟨.polynomial 80,[756, 9, 12, 742, 30, 727, 66],⟨areaIndex (2,4,8),true,(5021/50000)⟩⟩,
   .regular ⟨.polynomial 84,[26, 52, 59, 708, 730, 704, 45],⟨areaIndex (1,5,8),true,(179089/1000000)⟩⟩, .regular ⟨.polynomial 85,[33, 701, 729, 9, 744, 25, 62],⟨areaIndex (0,1,8),true,(107037/500000)⟩⟩,
   .regular ⟨.polynomial 13,[25, 87, 719, 71, 14, 19, 64],⟨areaIndex (3,4,7),true,(187513/1000000)⟩⟩, .regular ⟨.polynomial 87,[15, 703, 58, 72, 25, 88, 65],⟨areaIndex (3,7,8),true,(159161/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[39, 743, 750, 5, 759, 44, 71],⟨areaIndex (5,7,9),true,(15751/100000)⟩⟩, .regular ⟨.polynomial 15,[36, 705, 751, 24, 21, 11, 662],⟨areaIndex (0,8,9),true,(18561/100000)⟩⟩,
   .regular ⟨.polynomial 16,[66, 11, 736],⟨areaIndex (0,1,3),true,(527487/1000000)⟩⟩, .regular ⟨.polynomial 86,[5, 750, 735],⟨areaIndex (0,1,4),true,(200037/500000)⟩⟩]

def state57 : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(200037/500000)⟩, ⟨areaIndex (0,1,3),true,(527487/1000000)⟩, ⟨areaIndex (0,8,9),true,(18561/100000)⟩,
   ⟨areaIndex (5,7,9),true,(15751/100000)⟩, ⟨areaIndex (3,7,8),true,(159161/1000000)⟩, ⟨areaIndex (3,4,7),true,(187513/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(107037/500000)⟩, ⟨areaIndex (1,5,8),true,(179089/1000000)⟩, ⟨areaIndex (2,4,8),true,(5021/50000)⟩,
   ⟨areaIndex (1,7,9),true,(57671/500000)⟩, ⟨areaIndex (2,5,7),true,(22433/100000)⟩, ⟨areaIndex (4,7,9),true,(84209/500000)⟩] ++ state56

theorem steps57_checked : replayFast facts clauses state56 steps57 = some state57 := by decide +kernel

def steps58 : List Step :=
  [.regular ⟨.polynomial 67,[68, 747, 9],⟨areaIndex (0,1,9),true,(83787/200000)⟩⟩, .regular ⟨.polynomial 68,[754, 752, 19],⟨areaIndex (0,3,4),true,(75273/250000)⟩⟩,
   .regular ⟨.polynomial 17,[753, 4, 19],⟨areaIndex (0,4,9),true,(411239/1000000)⟩⟩, .regular ⟨.polynomial 56,[741, 70, 8],⟨areaIndex (1,3,4),true,(425471/1000000)⟩⟩,
   .regular ⟨.polynomial 88,[742, 53, 8],⟨areaIndex (1,3,8),true,(97519/250000)⟩⟩, .regular ⟨.polynomial 18,[741, 12, 717],⟨areaIndex (1,4,5),true,(365089/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[73, 15, 17],⟨areaIndex (1,4,9),true,(214359/500000)⟩⟩, .regular ⟨.polynomial 69,[27, 70, 11],⟨areaIndex (2,3,8),true,(189699/500000)⟩⟩,
   .regular ⟨.polynomial 20,[16, 23, 720],⟨areaIndex (2,4,5),true,(180591/500000)⟩⟩, .regular ⟨.polynomial 58,[734, 63, 20],⟨areaIndex (2,4,9),true,(401101/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[20, 64, 13],⟨areaIndex (2,5,9),true,(521523/1000000)⟩⟩, .regular ⟨.polynomial 22,[727, 25, 719],⟨areaIndex (3,5,9),true,(9193/25000)⟩⟩]

def state58 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(9193/25000)⟩, ⟨areaIndex (2,5,9),true,(521523/1000000)⟩, ⟨areaIndex (2,4,9),true,(401101/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(180591/500000)⟩, ⟨areaIndex (2,3,8),true,(189699/500000)⟩, ⟨areaIndex (1,4,9),true,(214359/500000)⟩,
   ⟨areaIndex (1,4,5),true,(365089/1000000)⟩, ⟨areaIndex (1,3,8),true,(97519/250000)⟩, ⟨areaIndex (1,3,4),true,(425471/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(411239/1000000)⟩, ⟨areaIndex (0,3,4),true,(75273/250000)⟩, ⟨areaIndex (0,1,9),true,(83787/200000)⟩] ++ state57

theorem steps58_checked : replayFast facts clauses state57 steps58 = some state58 := by decide +kernel

def steps59 : List Step :=
  [.regular ⟨.polynomial 59,[724, 29, 720],⟨areaIndex (4,5,9),true,(318629/1000000)⟩⟩, .regular ⟨.polynomial 23,[11],⟨areaIndex (0,1,3),false,(174727/250000)⟩⟩,
   .regular ⟨.polynomial 23,[15],⟨areaIndex (0,3,4),false,(472513/1000000)⟩⟩, .regular ⟨.polynomial 24,[11],⟨areaIndex (0,1,4),false,(574529/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[16],⟨areaIndex (1,3,4),false,(299963/500000)⟩⟩, .regular ⟨.polynomial 25,[7],⟨areaIndex (2,4,5),false,(598899/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5],⟨areaIndex (2,5,9),false,(681371/1000000)⟩⟩, .regular ⟨.polynomial 26,[8],⟨areaIndex (4,5,9),false,(478477/1000000)⟩⟩,
   .support 74 ⟨areaIndex (0,1,4), areaIndex (0,4,7), areaIndex (0,1,7), (1023/1000)⟩ [20, 75] ⟨areaIndex (0,1,7),true,(6767/31250)⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [57, 5] ⟨areaIndex (1,4,7),true,(74159/500000)⟩,
   .regular ⟨.polynomial 29,[13],⟨areaIndex (2,3,4),false,(319409/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, false⟩,[9, 761, 36, 2, 7, 8],⟨areaIndex (0,4,7),false,(58309/125000)⟩⟩]

def state59 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(58309/125000)⟩, ⟨areaIndex (2,3,4),false,(319409/500000)⟩, ⟨areaIndex (1,4,7),true,(74159/500000)⟩,
   ⟨areaIndex (0,1,7),true,(6767/31250)⟩, ⟨areaIndex (4,5,9),false,(478477/1000000)⟩, ⟨areaIndex (2,5,9),false,(681371/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(598899/1000000)⟩, ⟨areaIndex (1,3,4),false,(299963/500000)⟩, ⟨areaIndex (0,1,4),false,(574529/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(472513/1000000)⟩, ⟨areaIndex (0,1,3),false,(174727/250000)⟩, ⟨areaIndex (4,5,9),true,(318629/1000000)⟩] ++ state58

theorem steps59_checked : replayFast facts clauses state58 steps59 = some state59 := by decide +kernel

def steps60 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[8, 760, 775, 30, 48, 47, 6],⟨areaIndex (2,5,8),false,(369221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 761, 776, 31, 37, 768, 750],⟨areaIndex (2,7,8),true,(279/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,4, false⟩,[10, 762, 777, 32, 24, 22],⟨areaIndex (3,4,8),true,(11761/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,4,9, true⟩,[11, 763, 778, 33, 24, 20],⟨areaIndex (4,8,9),true,(27193/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,5,8, true⟩,[733, 37, 775, 7, 776, 35, 736],⟨areaIndex (5,7,8),true,(26099/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,5, false⟩,[733, 83, 776, 41, 783, 71, 17],⟨areaIndex (3,5,7),true,(46099/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[734, 84, 777, 42, 783, 22, 44],⟨areaIndex (3,7,8),true,(5031/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, true⟩,[16, 4, 782, 784, 17, 14],⟨areaIndex (1,3,8),false,(135467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,7,9, false⟩,[17, 5, 783, 785, 779, 80, 43],⟨areaIndex (7,8,9),true,(27061/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[9, 743, 78, 784, 798, 55, 776],⟨areaIndex (1,2,8),true,(26201/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[17, 39, 12, 772, 775, 761, 24],⟨areaIndex (2,7,9),true,(140761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 7,3,4, true⟩,[18, 40, 13, 773, 18],⟨areaIndex (3,4,7),false,(22413/62500)⟩⟩]

def state60 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(22413/62500)⟩, ⟨areaIndex (2,7,9),true,(140761/1000000)⟩, ⟨areaIndex (1,2,8),true,(26201/250000)⟩,
   ⟨areaIndex (7,8,9),true,(27061/250000)⟩, ⟨areaIndex (1,3,8),false,(135467/250000)⟩, ⟨areaIndex (3,7,8),true,(5031/31250)⟩,
   ⟨areaIndex (3,5,7),true,(46099/125000)⟩, ⟨areaIndex (5,7,8),true,(26099/250000)⟩, ⟨areaIndex (4,8,9),true,(27193/200000)⟩,
   ⟨areaIndex (3,4,8),true,(11761/100000)⟩, ⟨areaIndex (2,7,8),true,(279/2500)⟩, ⟨areaIndex (2,5,8),false,(369221/1000000)⟩] ++ state59

theorem steps60_checked : replayFast facts clauses state59 steps60 = some state60 := by decide +kernel

def steps61 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,3, false⟩,[737, 6, 86, 774, 57, 78],⟨areaIndex (2,3,7),true,(11001/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,0,5, true⟩,[5, 6, 86, 775, 800, 791, 785],⟨areaIndex (0,5,7),true,(7017/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,1,5, true⟩,[15, 43, 763, 1, 61, 81, 32],⟨areaIndex (1,5,7),true,(31193/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,8, true⟩,[16, 44, 764, 2, 5, 34, 775],⟨areaIndex (1,7,8),true,(139713/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[21, 43, 5, 50, 767, 28],⟨areaIndex (3,7,9),true,(97463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,1, false⟩,[21, 749, 13, 753, 41, 804, 40],⟨areaIndex (0,1,8),true,(43207/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[22, 750, 14, 754, 78, 4, 789],⟨areaIndex (0,7,8),true,(30827/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[23, 751, 15, 755, 34, 32],⟨areaIndex (2,5,8),true,(10723/62500)⟩⟩,
   .regular ⟨.polynomial 30,[4, 15],⟨areaIndex (1,3,5),true,(750959/1000000)⟩⟩, .regular ⟨.polynomial 31,[19, 16],⟨areaIndex (2,3,5),true,(361423/500000)⟩⟩,
   .regular ⟨.polynomial 33,[4, 797, 782],⟨areaIndex (0,1,4),true,(80407/200000)⟩⟩, .regular ⟨.polynomial 60,[59, 60, 10],⟨areaIndex (0,2,3),true,(541811/1000000)⟩⟩]

def state61 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(541811/1000000)⟩, ⟨areaIndex (0,1,4),true,(80407/200000)⟩, ⟨areaIndex (2,3,5),true,(361423/500000)⟩,
   ⟨areaIndex (1,3,5),true,(750959/1000000)⟩, ⟨areaIndex (2,5,8),true,(10723/62500)⟩, ⟨areaIndex (0,7,8),true,(30827/200000)⟩,
   ⟨areaIndex (0,1,8),true,(43207/200000)⟩, ⟨areaIndex (3,7,9),true,(97463/1000000)⟩, ⟨areaIndex (1,7,8),true,(139713/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(31193/125000)⟩, ⟨areaIndex (0,5,7),true,(7017/50000)⟩, ⟨areaIndex (2,3,7),true,(11001/100000)⟩] ++ state60

theorem steps61_checked : replayFast facts clauses state60 steps61 = some state61 := by decide +kernel

def steps62 : List Step :=
  [.regular ⟨.polynomial 37,[799, 5, 758],⟨areaIndex (0,4,7),true,(68027/200000)⟩⟩, .regular ⟨.polynomial 62,[800, 51, 21],⟨areaIndex (0,4,9),true,(16583/40000)⟩⟩,
   .regular ⟨.polynomial 38,[788, 28, 55],⟨areaIndex (1,3,4),true,(428831/1000000)⟩⟩, .regular ⟨.polynomial 71,[29, 60, 62],⟨areaIndex (1,4,9),true,(216039/500000)⟩⟩,
   .regular ⟨.polynomial 82,[13, 61, 55],⟨areaIndex (1,5,9),true,(130599/250000)⟩⟩, .regular ⟨.polynomial 63,[16, 778, 58],⟨areaIndex (2,3,4),true,(390523/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 28, 23],⟨areaIndex (2,3,8),true,(191301/500000)⟩⟩, .regular ⟨.polynomial 40,[63, 11, 767],⟨areaIndex (2,4,5),true,(91247/250000)⟩⟩,
   .regular ⟨.polynomial 42,[66, 21, 59],⟨areaIndex (2,5,9),true,(522601/1000000)⟩⟩, .regular ⟨.polynomial 43,[31, 22, 24],⟨areaIndex (2,8,9),true,(72121/200000)⟩⟩,
   .regular ⟨.polynomial 45,[770, 768, 29],⟨areaIndex (4,5,7),true,(72599/250000)⟩⟩, .regular ⟨.polynomial 77,[771, 31, 767],⟨areaIndex (4,5,9),true,(64393/200000)⟩⟩]

def state62 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(64393/200000)⟩, ⟨areaIndex (4,5,7),true,(72599/250000)⟩, ⟨areaIndex (2,8,9),true,(72121/200000)⟩,
   ⟨areaIndex (2,5,9),true,(522601/1000000)⟩, ⟨areaIndex (2,4,5),true,(91247/250000)⟩, ⟨areaIndex (2,3,8),true,(191301/500000)⟩,
   ⟨areaIndex (2,3,4),true,(390523/1000000)⟩, ⟨areaIndex (1,5,9),true,(130599/250000)⟩, ⟨areaIndex (1,4,9),true,(216039/500000)⟩,
   ⟨areaIndex (1,3,4),true,(428831/1000000)⟩, ⟨areaIndex (0,4,9),true,(16583/40000)⟩, ⟨areaIndex (0,4,7),true,(68027/200000)⟩] ++ state61

theorem steps62_checked : replayFast facts clauses state61 steps62 = some state62 := by decide +kernel

def steps63 : List Step :=
  [.regular ⟨.polynomial 78,[825, 814, 823, 12, 46],⟨areaIndex (0,2,5),true,(5461/50000)⟩⟩, .regular ⟨.polynomial 46,[826, 16, 824, 82, 47],⟨areaIndex (1,2,5),true,(114993/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[0, 789, 803, 16, 43],⟨areaIndex (1,2,3),true,(28589/250000)⟩⟩, .regular ⟨.polynomial 49,[0, 33, 801, 17, 764],⟨areaIndex (2,3,7),true,(110619/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[1, 52, 19, 791, 729],⟨areaIndex (1,3,9),true,(61681/500000)⟩⟩, .regular ⟨.polynomial 72,[816, 13, 15, 801, 49],⟨areaIndex (4,8,9),true,(137049/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[5, 54, 820, 9, 731],⟨areaIndex (0,5,9),true,(51259/250000)⟩⟩, .regular ⟨.polynomial 79,[12, 775, 9, 783, 42],⟨areaIndex (3,8,9),true,(117/625)⟩⟩,
   .regular ⟨.polynomial 7,[19, 3, 815, 17, 18, 806, 54],⟨areaIndex (4,7,9),true,(172263/1000000)⟩⟩, .regular ⟨.polynomial 9,[13, 807, 10, 6, 794, 24, 52],⟨areaIndex (2,5,7),true,(228347/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[58, 813, 13, 808, 797, 31, 735],⟨areaIndex (1,7,9),true,(116877/1000000)⟩⟩, .regular ⟨.polynomial 84,[20, 42, 49, 787, 809, 783, 35],⟨areaIndex (1,5,8),true,(187421/1000000)⟩⟩]

def state63 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(187421/1000000)⟩, ⟨areaIndex (1,7,9),true,(116877/1000000)⟩, ⟨areaIndex (2,5,7),true,(228347/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(172263/1000000)⟩, ⟨areaIndex (3,8,9),true,(117/625)⟩, ⟨areaIndex (0,5,9),true,(51259/250000)⟩,
   ⟨areaIndex (4,8,9),true,(137049/1000000)⟩, ⟨areaIndex (1,3,9),true,(61681/500000)⟩, ⟨areaIndex (2,3,7),true,(110619/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(28589/250000)⟩, ⟨areaIndex (1,2,5),true,(114993/1000000)⟩, ⟨areaIndex (0,2,5),true,(5461/50000)⟩] ++ state62

theorem steps63_checked : replayFast facts clauses state62 steps63 = some state63 := by decide +kernel

def steps64 : List Step :=
  [.regular ⟨.polynomial 85,[25, 780, 808, 5, 823, 19, 52],⟨areaIndex (0,1,8),true,(21953/100000)⟩⟩, .regular ⟨.polynomial 13,[19, 76, 798, 61, 9, 13, 54],⟨areaIndex (3,4,7),true,(38547/200000)⟩⟩,
   .regular ⟨.polynomial 14,[29, 821, 828, 3, 837, 33, 60],⟨areaIndex (5,7,9),true,(159551/1000000)⟩⟩, .regular ⟨.polynomial 15,[27, 783, 829, 17, 14, 7, 740],⟨areaIndex (0,8,9),true,(94511/500000)⟩⟩,
   .regular ⟨.polynomial 86,[3, 827, 812],⟨areaIndex (0,1,4),true,(40553/100000)⟩⟩, .regular ⟨.polynomial 67,[56, 824, 6],⟨areaIndex (0,1,9),true,(426421/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[816, 56, 4],⟨areaIndex (1,3,4),true,(434053/1000000)⟩⟩, .regular ⟨.polynomial 18,[815, 7, 791],⟨areaIndex (1,4,5),true,(373421/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[805, 45, 11],⟨areaIndex (2,4,9),true,(50753/125000)⟩⟩, .regular ⟨.polynomial 22,[797, 13, 789],⟨areaIndex (3,5,9),true,(933/2500)⟩⟩,
   .regular ⟨.polynomial 59,[794, 16, 790],⟨areaIndex (4,5,9),true,(323049/1000000)⟩⟩, .regular ⟨.polynomial 24,[4],⟨areaIndex (0,1,4),false,(565947/1000000)⟩⟩]

def state64 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(565947/1000000)⟩, ⟨areaIndex (4,5,9),true,(323049/1000000)⟩, ⟨areaIndex (3,5,9),true,(933/2500)⟩,
   ⟨areaIndex (2,4,9),true,(50753/125000)⟩, ⟨areaIndex (1,4,5),true,(373421/1000000)⟩, ⟨areaIndex (1,3,4),true,(434053/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(426421/1000000)⟩, ⟨areaIndex (0,1,4),true,(40553/100000)⟩, ⟨areaIndex (0,8,9),true,(94511/500000)⟩,
   ⟨areaIndex (5,7,9),true,(159551/1000000)⟩, ⟨areaIndex (3,4,7),true,(38547/200000)⟩, ⟨areaIndex (0,1,8),true,(21953/100000)⟩] ++ state63

theorem steps64_checked : replayFast facts clauses state63 steps64 = some state64 := by decide +kernel

def steps65 : List Step :=
  [.regular ⟨.polynomial 24,[7],⟨areaIndex (1,3,4),false,(59447/100000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (2,4,5),false,(74247/125000)⟩⟩,
   .regular ⟨.polynomial 26,[3],⟨areaIndex (2,5,9),false,(676951/1000000)⟩⟩, .support 70 ⟨areaIndex (0,4,7), areaIndex (0,1,4), areaIndex (1,4,7), (1023/1000)⟩ [38, 3] ⟨areaIndex (1,4,7),true,(37991/250000)⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 7,2,9, false⟩,[3, 14, 0, 826, 829, 815, 7],⟨areaIndex (2,7,9),true,(14197/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, true⟩,[2, 14, 0, 19, 816, 7],⟨areaIndex (3,7,9),true,(50093/500000)⟩⟩]

def state65 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(50093/500000)⟩, ⟨areaIndex (2,7,9),true,(14197/100000)⟩, ⟨areaIndex (1,4,7),true,(37991/250000)⟩,
   ⟨areaIndex (2,5,9),false,(676951/1000000)⟩, ⟨areaIndex (2,4,5),false,(74247/125000)⟩, ⟨areaIndex (1,3,4),false,(59447/100000)⟩] ++ state64

theorem steps65_checked : replayFast facts clauses state64 steps65 = some state65 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,9),true,(426421/1000000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(94511/500000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(750959/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(373421/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),false,(74247/125000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(228347/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(933/2500)⟩, ⟨areaIndex (3,7,9),true,(50093/500000)⟩]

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


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpmpmppppmStage1
