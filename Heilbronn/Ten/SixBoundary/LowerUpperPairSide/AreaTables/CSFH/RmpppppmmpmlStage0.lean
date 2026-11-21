module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay


/-! The scalar stage CS_FH/rmpppppmmpmL-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((119863/1000000),(756997/2000000)), ((21139/200000),(290301/500000)), ((493/1000),(881577/1000000)), ((83193/200000),(907/1000)), ((493/1000),(881577/1000000)), ((482729/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8811/31250),(788577/1000000)), ((193601/1000000),(666129/1000000)), ((21133/200000),(580459/1000000)), ((85523/200000),(448587/500000)), ((71/100),(1)), ((119863/1000000),(557673/1000000))]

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
   Bracket.fact (4,5,9) true, Bracket.fact (3,4,5) true, Bracket.fact (0,1,6) true,
   Bracket.fact (1,2,6) true, Bracket.fact (2,6,9) false, Bracket.fact (3,6,9) true,
   Bracket.fact (3,4,6) true, Bracket.fact (4,5,6) true, Bracket.fact (0,5,6) false,
   Bracket.fact (2,5,6) true, Bracket.fact (0,1,7) true, Bracket.fact (1,2,7) true,
   Bracket.fact (2,7,9) false, Bracket.fact (3,7,9) true, Bracket.fact (3,4,7) true,
   Bracket.fact (4,5,7) true, Bracket.fact (0,5,7) false, Bracket.fact (2,5,7) false,
   Bracket.fact (2,3,7) true, Bracket.fact (0,1,8) true, Bracket.fact (1,2,8) true,
   Bracket.fact (2,8,9) false, Bracket.fact (3,8,9) true, Bracket.fact (3,4,8) true,
   Bracket.fact (4,5,8) true, Bracket.fact (0,5,8) false, Bracket.fact (2,5,8) false,
   Bracket.fact (2,3,8) true, Bracket.fact (2,3,6) true, Bracket.fact (0,7,8) true,
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) false, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (6,7,8) true,
   Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (5,6,9) true,
   Bracket.fact (2,4,6) true, Bracket.fact (4,6,9) true, Bracket.fact (2,6,7) false,
   Bracket.fact (2,6,8) false, Bracket.fact (5,6,7) true, Bracket.fact (5,6,8) true,
   Bracket.fact (6,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(814107/1000000)⟩, ⟨areaIndex (2,5,9),false,(781932789/1000000000)⟩, ⟨areaIndex (2,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(954151/1000000)⟩, ⟨areaIndex (1,8,9),false,(40118196213/50000000000)⟩, ⟨areaIndex (1,4,5),false,(881577/1000000)⟩,
   ⟨areaIndex (1,3,5),false,(198034073/200000000)⟩, ⟨areaIndex (0,4,9),false,(880137/1000000)⟩, ⟨areaIndex (0,4,5),false,(775908536049/1000000000000)⟩,
   ⟨areaIndex (0,2,4),false,(881577/1000000)⟩, ⟨areaIndex (0,2,3),false,(1688826533731/2000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,6),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(118423/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(279/1000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,6),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(311173466269/2000000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(493/1000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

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
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (781932789/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (954151/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (40118196213/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (775908536049/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (881577/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (1688826533731/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (118423/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (311173466269/2000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (493/1000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 8 1 3 4 5

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 2 4 3 5 8 9

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 2 8 1 3 5 7

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .six 4 7 0 1 3 5

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .affine (0,3,5,8)

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .affine (1,3,5,8)

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .affine (2,5,7,9)

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .affine (3,5,8,9)

def clause13 : Clause := [(relation13.index facts false).getD []]

def terms14 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause14 : Clause := [(terms14.index facts).getD []]

theorem clause14_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause14).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms14 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms14,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms15 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause15 : Clause := [(terms15.index facts).getD []]

theorem clause15_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause15).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms15 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms15,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms16 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause16 : Clause := [(terms16.index facts).getD []]

theorem clause16_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause16).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms16 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms16,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms17 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause17 : Clause := [(terms17.index facts).getD []]

theorem clause17_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause17).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms17 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms17,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation18 : Relation := .fan (0,1,3) 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .fan (1,2,4) 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .fan (1,3,4) 7

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .fan (2,4,8) 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .fan (2,5,9) 7

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .fan (2,8,9) 7

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .fan (3,5,7) 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .fan (3,5,9) 8

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .fan (4,5,7) 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 1 7 2 3 5 9

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 2 5 0 3 4 8

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .six 5 8 1 3 4 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .six 7 9 2 3 4 5

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .affine (1,3,5,7)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (1,3,5) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 3 2 5 7 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (0,3,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   clause14_holds S hs,
   clause15_holds S hs,
   clause16_holds S hs,
   clause17_holds S hs,
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[3, 29, 19],⟨areaIndex (2,3,8),false,(768151/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 30, 17],⟨areaIndex (2,4,8),false,(695577/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[40, 30, 36, 35, 5],⟨areaIndex (2,4,9),true,(102271/1000000)⟩⟩, .regular ⟨.polynomial 3,[36, 30, 35, 32, 1],⟨areaIndex (2,5,7),true,(105223/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[47, 16, 44, 23, 4],⟨areaIndex (1,5,8),true,(111151/1000000)⟩⟩, .regular ⟨.polynomial 5,[42, 17, 33, 24, 5],⟨areaIndex (2,5,8),true,(111151/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 56, 30, 65, 49, 58, 11],⟨areaIndex (0,3,8),true,(22491/200000)⟩⟩, .regular ⟨.polynomial 7,[26, 4, 19, 45, 25, 38, 9],⟨areaIndex (3,8,9),true,(111579/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[51, 35, 28, 54, 50, 2, 7],⟨areaIndex (1,5,7),true,(65629/500000)⟩⟩, .regular ⟨.polynomial 9,[71, 26, 64, 50, 70, 32, 15],⟨areaIndex (0,4,7),true,(113553/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 60, 29],⟨areaIndex (0,3,5),true,(59691/200000)⟩⟩, .regular ⟨.polynomial 11,[17, 6, 30],⟨areaIndex (1,3,8),false,(39301/50000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,8),false,(39301/50000)⟩, ⟨areaIndex (0,3,5),true,(59691/200000)⟩, ⟨areaIndex (0,4,7),true,(113553/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(65629/500000)⟩, ⟨areaIndex (3,8,9),true,(111579/1000000)⟩, ⟨areaIndex (0,3,8),true,(22491/200000)⟩,
   ⟨areaIndex (2,5,8),true,(111151/1000000)⟩, ⟨areaIndex (1,5,8),true,(111151/1000000)⟩, ⟨areaIndex (2,5,7),true,(105223/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(102271/1000000)⟩, ⟨areaIndex (2,4,8),false,(695577/1000000)⟩, ⟨areaIndex (2,3,8),false,(768151/1000000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[8, 38, 25],⟨areaIndex (2,5,9),true,(291223/1000000)⟩⟩, .regular ⟨.polynomial 13,[32, 5, 25],⟨areaIndex (3,5,9),true,(297579/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[67],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 15,[39],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 15,[53],⟨areaIndex (3,4,5),false,(153/500)⟩⟩, .regular ⟨.polynomial 16,[50],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[28, 54, 72, 75, 70, 49, 40],⟨areaIndex (4,7,8),true,(22697/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[27, 35, 69, 71, 79, 60, 10],⟨areaIndex (1,7,8),true,(19517/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[28, 36, 70, 72, 74, 43, 40],⟨areaIndex (3,7,8),true,(115293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[28, 36, 70, 11, 84, 69, 66],⟨areaIndex (1,2,7),true,(112653/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[10, 1, 2, 64, 67, 56, 47],⟨areaIndex (2,7,9),true,(115007/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[27, 34, 62, 3, 67, 45, 44],⟨areaIndex (3,4,7),true,(57279/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(57279/500000)⟩, ⟨areaIndex (2,7,9),true,(115007/1000000)⟩, ⟨areaIndex (1,2,7),true,(112653/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115293/1000000)⟩, ⟨areaIndex (1,7,8),true,(19517/200000)⟩, ⟨areaIndex (4,7,8),true,(22697/200000)⟩,
   ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(297579/1000000)⟩, ⟨areaIndex (2,5,9),true,(291223/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 43, 18, 59, 87, 86, 85],⟨areaIndex (0,1,8),true,(115793/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[9, 44, 19, 60, 9],⟨areaIndex (2,3,8),false,(702849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[10, 45, 20, 61, 64, 28],⟨areaIndex (2,4,8),false,(167159/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[1, 6, 54, 63, 90, 89, 2],⟨areaIndex (0,1,7),true,(120627/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,2,5, true⟩,[2, 7, 55, 64, 65, 22],⟨areaIndex (2,5,7),true,(13317/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[31, 46, 0, 61, 13, 53],⟨areaIndex (3,5,7),false,(690471/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[32, 47, 1, 62, 64, 51, 16],⟨areaIndex (3,7,9),true,(114581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[33, 48, 2, 63, 33],⟨areaIndex (4,5,7),false,(682041/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[34, 48, 26, 63, 14, 15],⟨areaIndex (3,4,8),false,(267419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[35, 49, 27, 64, 67, 54, 19],⟨areaIndex (3,8,9),true,(9859/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 15, 61, 66, 67, 28],⟨areaIndex (2,5,7),true,(111987/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[8, 16, 62, 67, 17, 2],⟨areaIndex (3,4,7),false,(258073/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(258073/1000000)⟩, ⟨areaIndex (2,5,7),true,(111987/1000000)⟩, ⟨areaIndex (3,8,9),true,(9859/62500)⟩,
   ⟨areaIndex (3,4,8),false,(267419/1000000)⟩, ⟨areaIndex (4,5,7),false,(682041/1000000)⟩, ⟨areaIndex (3,7,9),true,(114581/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(690471/1000000)⟩, ⟨areaIndex (2,5,7),true,(13317/125000)⟩, ⟨areaIndex (0,1,7),true,(120627/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(167159/250000)⟩, ⟨areaIndex (2,3,8),false,(702849/1000000)⟩, ⟨areaIndex (0,1,8),true,(115793/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[6, 50, 15, 55, 98, 97, 8],⟨areaIndex (0,1,8),true,(121773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,3, true⟩,[37, 49, 3, 56, 21, 71],⟨areaIndex (2,3,8),false,(689153/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[38, 50, 4, 57, 76, 40, 35],⟨areaIndex (2,4,8),false,(654951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[39, 51, 5, 58, 76, 26],⟨areaIndex (2,5,8),true,(112547/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[8, 54, 21, 56, 98, 25, 97],⟨areaIndex (0,2,8),true,(17849/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[9, 55, 22, 57, 24, 5],⟨areaIndex (3,4,8),false,(257741/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[22, 56],⟨areaIndex (1,3,5),true,(139487/200000)⟩⟩, .regular ⟨.polynomial 18,[15, 97, 85],⟨areaIndex (0,1,3),true,(306627/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[22, 85, 76],⟨areaIndex (1,2,4),true,(298653/1000000)⟩⟩, .regular ⟨.polynomial 20,[87, 86, 21],⟨areaIndex (1,3,4),true,(150279/500000)⟩⟩,
   .regular ⟨.polynomial 21,[78, 73, 27],⟨areaIndex (2,4,8),true,(59897/200000)⟩⟩, .regular ⟨.polynomial 22,[12, 24, 60],⟨areaIndex (2,5,9),true,(159997/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(159997/500000)⟩, ⟨areaIndex (2,4,8),true,(59897/200000)⟩, ⟨areaIndex (1,3,4),true,(150279/500000)⟩,
   ⟨areaIndex (1,2,4),true,(298653/1000000)⟩, ⟨areaIndex (0,1,3),true,(306627/1000000)⟩, ⟨areaIndex (1,3,5),true,(139487/200000)⟩,
   ⟨areaIndex (3,4,8),false,(257741/1000000)⟩, ⟨areaIndex (0,2,8),true,(17849/100000)⟩, ⟨areaIndex (2,5,8),true,(112547/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(654951/1000000)⟩, ⟨areaIndex (2,3,8),false,(689153/1000000)⟩, ⟨areaIndex (0,1,8),true,(121773/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 23,[75, 25, 59],⟨areaIndex (2,8,9),true,(301007/1000000)⟩⟩, .regular ⟨.polynomial 24,[68, 28, 63],⟨areaIndex (3,5,7),true,(301293/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[69, 16, 62],⟨areaIndex (3,5,9),true,(5371/15625)⟩⟩, .regular ⟨.polynomial 26,[67, 32, 65],⟨areaIndex (4,5,7),true,(59897/200000)⟩⟩,
   .regular ⟨.polynomial 27,[115, 85, 37, 7, 61],⟨areaIndex (1,2,5),true,(167729/1000000)⟩⟩, .regular ⟨.polynomial 28,[111, 80, 12, 85, 14],⟨areaIndex (0,2,7),true,(23837/250000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 88, 99, 91, 55],⟨areaIndex (1,2,3),true,(10249/100000)⟩⟩, .regular ⟨.polynomial 2,[93, 7, 89, 88, 39],⟨areaIndex (2,4,9),true,(5647/50000)⟩⟩,
   .regular ⟨.polynomial 3,[89, 83, 88, 16, 17],⟨areaIndex (2,5,7),true,(4581/40000)⟩⟩, .regular ⟨.polynomial 30,[2, 7, 99, 94, 63],⟨areaIndex (2,3,7),true,(6023/62500)⟩⟩,
   .regular ⟨.polynomial 5,[95, 70, 10, 77, 58],⟨areaIndex (2,5,8),true,(57917/500000)⟩⟩, .regular ⟨.polynomial 31,[101, 7, 100, 9, 23],⟨areaIndex (1,5,7),true,(108249/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(108249/500000)⟩, ⟨areaIndex (2,5,8),true,(57917/500000)⟩, ⟨areaIndex (2,3,7),true,(6023/62500)⟩,
   ⟨areaIndex (2,5,7),true,(4581/40000)⟩, ⟨areaIndex (2,4,9),true,(5647/50000)⟩, ⟨areaIndex (1,2,3),true,(10249/100000)⟩,
   ⟨areaIndex (0,2,7),true,(23837/250000)⟩, ⟨areaIndex (1,2,5),true,(167729/1000000)⟩, ⟨areaIndex (4,5,7),true,(59897/200000)⟩,
   ⟨areaIndex (3,5,9),true,(5371/15625)⟩, ⟨areaIndex (3,5,7),true,(301293/1000000)⟩, ⟨areaIndex (2,8,9),true,(301007/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 32,[9, 38, 12, 102, 94, 0, 44],⟨areaIndex (1,7,9),true,(12213/125000)⟩⟩, .regular ⟨.polynomial 33,[117, 2, 83, 46, 113, 98, 63],⟨areaIndex (0,3,8),true,(123087/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[18, 10, 51, 103, 123, 38, 68],⟨areaIndex (0,4,7),true,(131533/1000000)⟩⟩, .regular ⟨.polynomial 34,[17, 77, 104, 82, 105, 79, 27],⟨areaIndex (1,5,8),true,(175337/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[102, 77, 88, 41, 97, 33, 48],⟨areaIndex (4,7,9),true,(111607/1000000)⟩⟩, .regular ⟨.polynomial 10,[3, 115, 84],⟨areaIndex (0,3,5),true,(309087/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[72, 108, 6],⟨areaIndex (3,5,7),false,(680673/1000000)⟩⟩, .regular ⟨.polynomial 11,[73, 3, 86],⟨areaIndex (1,3,8),false,(360917/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[78, 10, 122, 14, 120, 21, 90],⟨areaIndex (4,7,8),true,(115741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[77, 85, 119, 121, 41, 110, 9],⟨areaIndex (1,7,8),true,(111113/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[78, 86, 120, 122, 124, 46, 20],⟨areaIndex (3,7,8),true,(120549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[78, 6, 120, 8, 134, 26, 116],⟨areaIndex (1,2,7),true,(11473/100000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(11473/100000)⟩, ⟨areaIndex (3,7,8),true,(120549/1000000)⟩, ⟨areaIndex (1,7,8),true,(111113/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115741/1000000)⟩, ⟨areaIndex (1,3,8),false,(360917/500000)⟩, ⟨areaIndex (3,5,7),false,(680673/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(309087/1000000)⟩, ⟨areaIndex (4,7,9),true,(111607/1000000)⟩, ⟨areaIndex (1,5,8),true,(175337/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(131533/1000000)⟩, ⟨areaIndex (0,3,8),true,(123087/1000000)⟩, ⟨areaIndex (1,7,9),true,(12213/125000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,4,5, true⟩,[78, 22, 12, 114, 77, 55],⟨areaIndex (4,5,7),false,(672929/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[5, 2, 3, 115, 118, 107, 24],⟨areaIndex (2,7,9),true,(119799/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[78, 85, 13, 4, 28, 96, 95],⟨areaIndex (3,4,7),true,(117057/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[37, 4, 102, 17, 138, 31, 38],⟨areaIndex (0,1,7),true,(31463/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[38, 5, 103, 18, 23, 33, 12],⟨areaIndex (1,5,7),true,(9611/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[79, 25, 20, 109, 111, 98, 26],⟨areaIndex (3,7,9),true,(119451/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[80, 94, 19, 31, 112, 99, 27],⟨areaIndex (3,8,9),true,(178181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[40, 10, 106, 111, 112, 20],⟨areaIndex (2,5,7),true,(7187/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[41, 11, 107, 112, 62, 38],⟨areaIndex (3,4,7),false,(255697/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[14, 95, 10, 100, 37, 142, 5],⟨areaIndex (0,1,8),true,(31669/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[82, 94, 3, 101, 120, 84, 26],⟨areaIndex (2,4,8),false,(653733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[10, 97, 14, 99, 141, 68, 29],⟨areaIndex (0,2,8),true,(181891/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(181891/1000000)⟩, ⟨areaIndex (2,4,8),false,(653733/1000000)⟩, ⟨areaIndex (0,1,8),true,(31669/250000)⟩,
   ⟨areaIndex (3,4,7),false,(255697/1000000)⟩, ⟨areaIndex (2,5,7),true,(7187/62500)⟩, ⟨areaIndex (3,8,9),true,(178181/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(119451/1000000)⟩, ⟨areaIndex (1,5,7),true,(9611/40000)⟩, ⟨areaIndex (0,1,7),true,(31463/250000)⟩,
   ⟨areaIndex (3,4,7),true,(117057/1000000)⟩, ⟨areaIndex (2,7,9),true,(119799/1000000)⟩, ⟨areaIndex (4,5,7),false,(672929/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,3,4, true⟩,[11, 98, 15, 100, 67, 3],⟨areaIndex (3,4,8),false,(256759/1000000)⟩⟩, .regular ⟨.polynomial 17,[15, 99],⟨areaIndex (1,3,5),true,(710963/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[10, 140, 128],⟨areaIndex (0,1,3),true,(77963/250000)⟩⟩, .regular ⟨.polynomial 19,[15, 128, 119],⟨areaIndex (1,2,4),true,(30073/100000)⟩⟩,
   .regular ⟨.polynomial 20,[130, 129, 13],⟨areaIndex (1,3,4),true,(303057/1000000)⟩⟩, .regular ⟨.polynomial 37,[95, 131, 12],⟨areaIndex (3,5,7),false,(10264/15625)⟩⟩,
   .regular ⟨.polynomial 21,[122, 117, 21],⟨areaIndex (2,4,8),true,(301741/1000000)⟩⟩, .regular ⟨.polynomial 22,[11, 17, 104],⟨areaIndex (2,5,9),true,(327791/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[119, 18, 103],⟨areaIndex (2,8,9),true,(305799/1000000)⟩⟩, .regular ⟨.polynomial 24,[112, 22, 107],⟨areaIndex (3,5,7),true,(306549/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[113, 15, 106],⟨areaIndex (3,5,9),true,(364181/1000000)⟩⟩, .regular ⟨.polynomial 26,[111, 26, 109],⟨areaIndex (4,5,7),true,(301741/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(301741/1000000)⟩, ⟨areaIndex (3,5,9),true,(364181/1000000)⟩, ⟨areaIndex (3,5,7),true,(306549/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(305799/1000000)⟩, ⟨areaIndex (2,5,9),true,(327791/1000000)⟩, ⟨areaIndex (2,4,8),true,(301741/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(10264/15625)⟩, ⟨areaIndex (1,3,4),true,(303057/1000000)⟩, ⟨areaIndex (1,2,4),true,(30073/100000)⟩,
   ⟨areaIndex (0,1,3),true,(77963/250000)⟩, ⟨areaIndex (1,3,5),true,(710963/1000000)⟩, ⟨areaIndex (3,4,8),false,(256759/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 27,[159, 129, 81, 8, 105],⟨areaIndex (1,2,5),true,(84193/500000)⟩⟩, .regular ⟨.polynomial 28,[155, 124, 13, 129, 14],⟨areaIndex (0,2,7),true,(96009/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[1, 132, 143, 135, 99],⟨areaIndex (1,2,3),true,(12821/125000)⟩⟩, .regular ⟨.polynomial 2,[137, 7, 133, 132, 83],⟨areaIndex (2,4,9),true,(56979/500000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 6, 142, 137, 106],⟨areaIndex (2,3,7),true,(12117/125000)⟩⟩, .regular ⟨.polynomial 5,[138, 113, 9, 120, 101],⟨areaIndex (2,5,8),true,(29181/250000)⟩⟩,
   .regular ⟨.polynomial 38,[116, 3, 129, 16, 0, 144, 34],⟨areaIndex (2,5,7),true,(29963/250000)⟩⟩, .regular ⟨.polynomial 32,[8, 31, 11, 145, 137, 26, 87],⟨areaIndex (1,7,9),true,(104313/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[160, 2, 126, 89, 156, 141, 106],⟨areaIndex (0,3,8),true,(30811/250000)⟩⟩, .regular ⟨.polynomial 9,[18, 9, 39, 146, 166, 30, 111],⟨areaIndex (0,4,7),true,(135057/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[17, 120, 147, 125, 148, 122, 25],⟨areaIndex (1,5,8),true,(1423/8000)⟩⟩, .regular ⟨.polynomial 35,[145, 120, 131, 33, 140, 29, 91],⟨areaIndex (4,7,9),true,(4633/40000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(4633/40000)⟩, ⟨areaIndex (1,5,8),true,(1423/8000)⟩, ⟨areaIndex (0,4,7),true,(135057/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(30811/250000)⟩, ⟨areaIndex (1,7,9),true,(104313/1000000)⟩, ⟨areaIndex (2,5,7),true,(29963/250000)⟩,
   ⟨areaIndex (2,5,8),true,(29181/250000)⟩, ⟨areaIndex (2,3,7),true,(12117/125000)⟩, ⟨areaIndex (2,4,9),true,(56979/500000)⟩,
   ⟨areaIndex (1,2,3),true,(12821/125000)⟩, ⟨areaIndex (0,2,7),true,(96009/1000000)⟩, ⟨areaIndex (1,2,5),true,(84193/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 10,[3, 158, 127],⟨areaIndex (0,3,5),true,(77311/250000)⟩⟩, .regular ⟨.polynomial 11,[115, 2, 128],⟨areaIndex (1,3,8),false,(11239/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[120, 9, 164, 12, 162, 19, 132],⟨areaIndex (4,7,8),true,(115989/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[119, 127, 161, 163, 35, 152, 34],⟨areaIndex (1,7,8),true,(114589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[120, 128, 162, 164, 166, 37, 18],⟨areaIndex (3,7,8),true,(121479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[120, 5, 162, 7, 176, 25, 158],⟨areaIndex (1,2,7),true,(114949/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 2, 156, 159, 148, 21],⟨areaIndex (2,7,9),true,(120513/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[119, 126, 11, 3, 26, 137, 136],⟨areaIndex (3,4,7),true,(117347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[78, 3, 143, 15, 179, 29, 34],⟨areaIndex (0,1,7),true,(12727/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[79, 4, 144, 16, 20, 31, 10],⟨areaIndex (1,5,7),true,(12147/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[120, 22, 15, 150, 176, 103],⟨areaIndex (0,2,7),true,(12057/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[121, 23, 16, 151, 153, 140, 24],⟨areaIndex (3,7,9),true,(121607/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(121607/1000000)⟩, ⟨areaIndex (0,2,7),true,(12057/125000)⟩, ⟨areaIndex (1,5,7),true,(12147/50000)⟩,
   ⟨areaIndex (0,1,7),true,(12727/100000)⟩, ⟨areaIndex (3,4,7),true,(117347/1000000)⟩, ⟨areaIndex (2,7,9),true,(120513/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(114949/1000000)⟩, ⟨areaIndex (3,7,8),true,(121479/1000000)⟩, ⟨areaIndex (1,7,8),true,(114589/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(115989/1000000)⟩, ⟨areaIndex (1,3,8),false,(11239/15625)⟩, ⟨areaIndex (0,3,5),true,(77311/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[122, 136, 18, 29, 154, 141, 25],⟨areaIndex (3,8,9),true,(92909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[38, 10, 148, 153, 103, 36],⟨areaIndex (3,4,7),false,(31933/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[32, 136, 9, 141, 35, 183, 5],⟨areaIndex (0,1,8),true,(25767/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[33, 137, 10, 142, 106, 1],⟨areaIndex (3,4,8),false,(63881/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[124, 136, 3, 143, 162, 126, 24],⟨areaIndex (2,4,8),false,(40851/62500)⟩⟩, .regular ⟨.polynomial 17,[13, 139],⟨areaIndex (1,3,5),true,(714439/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[9, 180, 168],⟨areaIndex (0,1,3),true,(31327/100000)⟩⟩, .regular ⟨.polynomial 19,[13, 168, 159],⟨areaIndex (1,2,4),true,(300949/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[170, 169, 12],⟨areaIndex (1,3,4),true,(303347/1000000)⟩⟩, .regular ⟨.polynomial 37,[135, 171, 11],⟨areaIndex (3,5,7),false,(654231/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[162, 157, 19],⟨areaIndex (2,4,8),true,(301989/1000000)⟩⟩, .regular ⟨.polynomial 22,[28, 16, 144],⟨areaIndex (2,5,9),true,(66673/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(66673/200000)⟩, ⟨areaIndex (2,4,8),true,(301989/1000000)⟩, ⟨areaIndex (3,5,7),false,(654231/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(303347/1000000)⟩, ⟨areaIndex (1,2,4),true,(300949/1000000)⟩, ⟨areaIndex (0,1,3),true,(31327/100000)⟩,
   ⟨areaIndex (1,3,5),true,(714439/1000000)⟩, ⟨areaIndex (2,4,8),false,(40851/62500)⟩, ⟨areaIndex (3,4,8),false,(63881/250000)⟩,
   ⟨areaIndex (0,1,8),true,(25767/200000)⟩, ⟨areaIndex (3,4,7),false,(31933/125000)⟩, ⟨areaIndex (3,8,9),true,(92909/500000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 23,[159, 17, 143],⟨areaIndex (2,8,9),true,(306513/1000000)⟩⟩, .regular ⟨.polynomial 24,[152, 20, 147],⟨areaIndex (3,5,7),true,(307479/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[153, 13, 146],⟨areaIndex (3,5,9),true,(185909/500000)⟩⟩, .regular ⟨.polynomial 26,[151, 24, 149],⟨areaIndex (4,5,7),true,(301989/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[199, 169, 121, 8, 145],⟨areaIndex (1,2,5),true,(33691/200000)⟩⟩, .regular ⟨.polynomial 29,[0, 171, 182, 174, 138],⟨areaIndex (1,2,3),true,(6411/62500)⟩⟩,
   .regular ⟨.polynomial 2,[176, 6, 172, 171, 122],⟨areaIndex (2,4,9),true,(22937/200000)⟩⟩, .regular ⟨.polynomial 30,[1, 5, 181, 176, 145],⟨areaIndex (2,3,7),true,(19407/200000)⟩⟩,
   .regular ⟨.polynomial 5,[177, 152, 8, 159, 140],⟨areaIndex (2,5,8),true,(117361/1000000)⟩⟩, .regular ⟨.polynomial 38,[155, 3, 168, 15, 0, 183, 31],⟨areaIndex (2,5,7),true,(15101/125000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 28, 10, 184, 176, 24, 126],⟨areaIndex (1,7,9),true,(53107/500000)⟩⟩, .regular ⟨.polynomial 33,[199, 2, 165, 128, 195, 180, 145],⟨areaIndex (0,3,8),true,(123357/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(123357/1000000)⟩, ⟨areaIndex (1,7,9),true,(53107/500000)⟩, ⟨areaIndex (2,5,7),true,(15101/125000)⟩,
   ⟨areaIndex (2,5,8),true,(117361/1000000)⟩, ⟨areaIndex (2,3,7),true,(19407/200000)⟩, ⟨areaIndex (2,4,9),true,(22937/200000)⟩,
   ⟨areaIndex (1,2,3),true,(6411/62500)⟩, ⟨areaIndex (1,2,5),true,(33691/200000)⟩, ⟨areaIndex (4,5,7),true,(301989/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(185909/500000)⟩, ⟨areaIndex (3,5,7),true,(307479/1000000)⟩, ⟨areaIndex (2,8,9),true,(306513/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 9,[17, 8, 35, 185, 205, 28, 150],⟨areaIndex (0,4,7),true,(13561/100000)⟩⟩, .regular ⟨.polynomial 34,[16, 159, 186, 164, 187, 161, 23],⟨areaIndex (1,5,8),true,(178143/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[184, 159, 170, 31, 179, 26, 130],⟨areaIndex (4,7,9),true,(29387/250000)⟩⟩, .regular ⟨.polynomial 10,[3, 197, 166],⟨areaIndex (0,3,5),true,(309357/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[154, 2, 167],⟨areaIndex (1,3,8),false,(179757/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[159, 9, 203, 30, 201, 18, 171],⟨areaIndex (4,7,8),true,(116017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[158, 166, 200, 202, 33, 191, 32],⟨areaIndex (1,7,8),true,(115079/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[159, 167, 201, 203, 205, 35, 17],⟨areaIndex (3,7,8),true,(973/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[159, 5, 201, 7, 215, 24, 197],⟨areaIndex (1,2,7),true,(114973/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 2, 195, 198, 187, 20],⟨areaIndex (2,7,9),true,(15077/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[158, 165, 11, 3, 25, 176, 175],⟨areaIndex (3,4,7),true,(5869/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[117, 3, 182, 15, 218, 28, 32],⟨areaIndex (0,1,7),true,(12777/100000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(12777/100000)⟩, ⟨areaIndex (3,4,7),true,(5869/50000)⟩, ⟨areaIndex (2,7,9),true,(15077/125000)⟩,
   ⟨areaIndex (1,2,7),true,(114973/1000000)⟩, ⟨areaIndex (3,7,8),true,(973/8000)⟩, ⟨areaIndex (1,7,8),true,(115079/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(116017/1000000)⟩, ⟨areaIndex (1,3,8),false,(179757/250000)⟩, ⟨areaIndex (0,3,5),true,(309357/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(29387/250000)⟩, ⟨areaIndex (1,5,8),true,(178143/1000000)⟩, ⟨areaIndex (0,4,7),true,(13561/100000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[118, 4, 183, 16, 19, 30, 10],⟨areaIndex (1,5,7),true,(121749/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,2, false⟩,[159, 21, 15, 189, 215, 142],⟨areaIndex (0,2,7),true,(96991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[160, 22, 16, 190, 192, 179, 23],⟨areaIndex (3,7,9),true,(122413/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[161, 175, 18, 28, 193, 180, 24],⟨areaIndex (3,8,9),true,(18851/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[35, 10, 187, 192, 142, 36],⟨areaIndex (3,4,7),false,(255279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[31, 175, 9, 180, 34, 222, 5],⟨areaIndex (0,1,8),true,(64627/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[32, 176, 10, 181, 145, 1],⟨areaIndex (3,4,8),false,(63823/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[163, 175, 3, 182, 201, 165, 24],⟨areaIndex (2,4,8),false,(653533/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[13, 178],⟨areaIndex (1,3,5),true,(714929/1000000)⟩⟩, .regular ⟨.polynomial 18,[9, 219, 207],⟨areaIndex (0,1,3),true,(31377/100000)⟩⟩,
   .regular ⟨.polynomial 19,[13, 207, 198],⟨areaIndex (1,2,4),true,(300973/1000000)⟩⟩, .regular ⟨.polynomial 20,[209, 208, 12],⟨areaIndex (1,3,4),true,(15169/50000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(15169/50000)⟩, ⟨areaIndex (1,2,4),true,(300973/1000000)⟩, ⟨areaIndex (0,1,3),true,(31377/100000)⟩,
   ⟨areaIndex (1,3,5),true,(714929/1000000)⟩, ⟨areaIndex (2,4,8),false,(653533/1000000)⟩, ⟨areaIndex (3,4,8),false,(63823/250000)⟩,
   ⟨areaIndex (0,1,8),true,(64627/500000)⟩, ⟨areaIndex (3,4,7),false,(255279/1000000)⟩, ⟨areaIndex (3,8,9),true,(18851/100000)⟩,
   ⟨areaIndex (3,7,9),true,(122413/1000000)⟩, ⟨areaIndex (0,2,7),true,(96991/1000000)⟩, ⟨areaIndex (1,5,7),true,(121749/500000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 37,[174, 210, 11],⟨areaIndex (3,5,7),false,(653673/1000000)⟩⟩, .regular ⟨.polynomial 21,[201, 196, 19],⟨areaIndex (2,4,8),true,(302017/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[28, 16, 183],⟨areaIndex (2,5,9),true,(41803/125000)⟩⟩, .regular ⟨.polynomial 23,[198, 17, 182],⟨areaIndex (2,8,9),true,(38327/125000)⟩⟩,
   .regular ⟨.polynomial 24,[191, 20, 186],⟨areaIndex (3,5,7),true,(2461/8000)⟩⟩, .regular ⟨.polynomial 25,[192, 13, 185],⟨areaIndex (3,5,9),true,(37451/100000)⟩⟩,
   .regular ⟨.polynomial 26,[190, 24, 188],⟨areaIndex (4,5,7),true,(302017/1000000)⟩⟩, .regular ⟨.polynomial 27,[238, 208, 160, 8, 184],⟨areaIndex (1,2,5),true,(168463/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[0, 210, 221, 213, 177],⟨areaIndex (1,2,3),true,(102577/1000000)⟩⟩, .regular ⟨.polynomial 2,[215, 6, 211, 210, 161],⟨areaIndex (2,4,9),true,(14353/125000)⟩⟩,
   .regular ⟨.polynomial 30,[1, 5, 220, 215, 184],⟨areaIndex (2,3,7),true,(97051/1000000)⟩⟩, .regular ⟨.polynomial 5,[216, 191, 8, 198, 179],⟨areaIndex (2,5,8),true,(58741/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(58741/500000)⟩, ⟨areaIndex (2,3,7),true,(97051/1000000)⟩, ⟨areaIndex (2,4,9),true,(14353/125000)⟩,
   ⟨areaIndex (1,2,3),true,(102577/1000000)⟩, ⟨areaIndex (1,2,5),true,(168463/1000000)⟩, ⟨areaIndex (4,5,7),true,(302017/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(37451/100000)⟩, ⟨areaIndex (3,5,7),true,(2461/8000)⟩, ⟨areaIndex (2,8,9),true,(38327/125000)⟩,
   ⟨areaIndex (2,5,9),true,(41803/125000)⟩, ⟨areaIndex (2,4,8),true,(302017/1000000)⟩, ⟨areaIndex (3,5,7),false,(653673/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 38,[194, 3, 207, 15, 0, 222, 31],⟨areaIndex (2,5,7),true,(30233/250000)⟩⟩, .regular ⟨.polynomial 32,[7, 28, 10, 223, 215, 24, 165],⟨areaIndex (1,7,9),true,(106731/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[16, 7, 34, 223, 243, 27, 188],⟨areaIndex (0,4,7),true,(27157/200000)⟩⟩, .regular ⟨.polynomial 34,[15, 197, 224, 202, 225, 199, 22],⟨areaIndex (1,5,8),true,(44571/250000)⟩⟩,
   .regular ⟨.polynomial 35,[222, 197, 208, 30, 217, 25, 168],⟨areaIndex (4,7,9),true,(4727/40000)⟩⟩, .regular ⟨.polynomial 11,[191, 1, 204],⟨areaIndex (1,3,8),false,(718887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,8, false⟩,[196, 7, 240, 28, 238, 16, 208],⟨areaIndex (4,7,8),true,(5801/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[195, 203, 237, 239, 31, 228, 30],⟨areaIndex (1,7,8),true,(57603/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[196, 204, 238, 240, 242, 33, 15],⟨areaIndex (3,7,8),true,(121647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[196, 4, 238, 6, 252, 22, 234],⟨areaIndex (1,2,7),true,(4599/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[4, 1, 2, 232, 235, 224, 18],⟨areaIndex (2,7,9),true,(60317/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[195, 202, 9, 3, 23, 213, 212],⟨areaIndex (3,4,7),true,(14673/125000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(14673/125000)⟩, ⟨areaIndex (2,7,9),true,(60317/500000)⟩, ⟨areaIndex (1,2,7),true,(4599/40000)⟩,
   ⟨areaIndex (3,7,8),true,(121647/1000000)⟩, ⟨areaIndex (1,7,8),true,(57603/500000)⟩, ⟨areaIndex (4,7,8),true,(5801/50000)⟩,
   ⟨areaIndex (1,3,8),false,(718887/1000000)⟩, ⟨areaIndex (4,7,9),true,(4727/40000)⟩, ⟨areaIndex (1,5,8),true,(44571/250000)⟩,
   ⟨areaIndex (0,4,7),true,(27157/200000)⟩, ⟨areaIndex (1,7,9),true,(106731/1000000)⟩, ⟨areaIndex (2,5,7),true,(30233/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[154, 3, 219, 13, 255, 26, 30],⟨areaIndex (0,1,7),true,(63949/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[155, 4, 220, 14, 17, 28, 9],⟨areaIndex (1,5,7),true,(24359/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[196, 210, 14, 24, 228, 215, 20],⟨areaIndex (3,8,9),true,(189441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[31, 8, 222, 227, 177, 32],⟨areaIndex (3,4,7),false,(6381/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[27, 210, 7, 215, 30, 257, 3],⟨areaIndex (0,1,8),true,(64687/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[28, 211, 8, 216, 180, 1],⟨areaIndex (3,4,8),false,(255243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[198, 210, 3, 217, 236, 200, 20],⟨areaIndex (2,4,8),false,(653517/1000000)⟩⟩, .regular ⟨.polynomial 17,[11, 213],⟨areaIndex (1,3,5),true,(44691/62500)⟩⟩,
   .regular ⟨.polynomial 18,[7, 254, 242],⟨areaIndex (0,1,3),true,(156949/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 242, 233],⟨areaIndex (1,2,4),true,(12039/40000)⟩⟩,
   .regular ⟨.polynomial 20,[244, 243, 10],⟨areaIndex (1,3,4),true,(37923/125000)⟩⟩, .regular ⟨.polynomial 37,[209, 245, 9],⟨areaIndex (3,5,7),false,(653581/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(653581/1000000)⟩, ⟨areaIndex (1,3,4),true,(37923/125000)⟩, ⟨areaIndex (1,2,4),true,(12039/40000)⟩,
   ⟨areaIndex (0,1,3),true,(156949/500000)⟩, ⟨areaIndex (1,3,5),true,(44691/62500)⟩, ⟨areaIndex (2,4,8),false,(653517/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(255243/1000000)⟩, ⟨areaIndex (0,1,8),true,(64687/500000)⟩, ⟨areaIndex (3,4,7),false,(6381/25000)⟩,
   ⟨areaIndex (3,8,9),true,(189441/1000000)⟩, ⟨areaIndex (1,5,7),true,(24359/100000)⟩, ⟨areaIndex (0,1,7),true,(63949/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 21,[236, 231, 17],⟨areaIndex (2,4,8),true,(15101/50000)⟩⟩, .regular ⟨.polynomial 22,[24, 14, 218],⟨areaIndex (2,5,9),true,(167283/500000)⟩⟩,
   .regular ⟨.polynomial 23,[233, 15, 217],⟨areaIndex (2,8,9),true,(153317/500000)⟩⟩, .regular ⟨.polynomial 24,[226, 18, 221],⟨areaIndex (3,5,7),true,(307647/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[227, 13, 220],⟨areaIndex (3,5,9),true,(375441/1000000)⟩⟩, .regular ⟨.polynomial 26,[225, 22, 223],⟨areaIndex (4,5,7),true,(15101/50000)⟩⟩,
   .regular ⟨.polynomial 27,[273, 243, 195, 8, 219],⟨areaIndex (1,2,5),true,(10529/62500)⟩⟩, .regular ⟨.polynomial 29,[0, 245, 256, 248, 212],⟨areaIndex (1,2,3),true,(51289/500000)⟩⟩,
   .regular ⟨.polynomial 2,[250, 6, 246, 245, 196],⟨areaIndex (2,4,9),true,(57421/500000)⟩⟩, .regular ⟨.polynomial 30,[1, 5, 255, 250, 219],⟨areaIndex (2,3,7),true,(97053/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[251, 226, 8, 233, 214],⟨areaIndex (2,5,8),true,(58749/500000)⟩⟩, .regular ⟨.polynomial 38,[229, 3, 242, 15, 0, 257, 29],⟨areaIndex (2,5,7),true,(60487/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(60487/500000)⟩, ⟨areaIndex (2,5,8),true,(58749/500000)⟩, ⟨areaIndex (2,3,7),true,(97053/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(57421/500000)⟩, ⟨areaIndex (1,2,3),true,(51289/500000)⟩, ⟨areaIndex (1,2,5),true,(10529/62500)⟩,
   ⟨areaIndex (4,5,7),true,(15101/50000)⟩, ⟨areaIndex (3,5,9),true,(375441/1000000)⟩, ⟨areaIndex (3,5,7),true,(307647/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(153317/500000)⟩, ⟨areaIndex (2,5,9),true,(167283/500000)⟩, ⟨areaIndex (2,4,8),true,(15101/50000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 32,[7, 26, 10, 258, 250, 22, 200],⟨areaIndex (1,7,9),true,(53437/500000)⟩⟩, .regular ⟨.polynomial 34,[14, 231, 258, 236, 259, 233, 21],⟨areaIndex (1,5,8),true,(178313/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[224, 0, 237],⟨areaIndex (1,3,8),false,(359429/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[227, 235, 269, 271, 26, 260, 25],⟨areaIndex (1,7,8),true,(3601/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[228, 236, 270, 272, 274, 28, 12],⟨areaIndex (3,7,8),true,(2433/20000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,8), 7,2,9, false⟩,[2, 0, 1, 263, 266, 255, 14],⟨areaIndex (2,7,9),true,(60319/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[226, 233, 5, 2, 19, 244, 243],⟨areaIndex (3,4,7),true,(23477/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[185, 2, 250, 9, 286, 22, 26],⟨areaIndex (0,1,7),true,(31983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[226, 240, 9, 19, 258, 245, 15],⟨areaIndex (3,8,9),true,(189761/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[26, 38, 252, 257, 207, 27],⟨areaIndex (3,4,7),false,(3988/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[22, 240, 5, 245, 25, 287, 2],⟨areaIndex (0,1,8),true,(64701/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,3,4, true⟩,[23, 241, 6, 246, 210, 1],⟨areaIndex (3,4,8),false,(51047/200000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(51047/200000)⟩, ⟨areaIndex (0,1,8),true,(64701/500000)⟩, ⟨areaIndex (3,4,7),false,(3988/15625)⟩,
   ⟨areaIndex (3,8,9),true,(189761/1000000)⟩, ⟨areaIndex (0,1,7),true,(31983/250000)⟩, ⟨areaIndex (3,4,7),true,(23477/200000)⟩,
   ⟨areaIndex (2,7,9),true,(60319/500000)⟩, ⟨areaIndex (3,7,8),true,(2433/20000)⟩, ⟨areaIndex (1,7,8),true,(3601/31250)⟩,
   ⟨areaIndex (1,3,8),false,(359429/500000)⟩, ⟨areaIndex (1,5,8),true,(178313/1000000)⟩, ⟨areaIndex (1,7,9),true,(53437/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 8,2,4, true⟩,[228, 240, 3, 247, 266, 230, 15],⟨areaIndex (2,4,8),false,(130703/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 243],⟨areaIndex (1,3,5),true,(357541/500000)⟩⟩,
   .regular ⟨.polynomial 18,[6, 284, 272],⟨areaIndex (0,1,3),true,(78483/250000)⟩⟩, .regular ⟨.polynomial 20,[273, 272, 8],⟨areaIndex (1,3,4),true,(60677/200000)⟩⟩,
   .regular ⟨.polynomial 22,[16, 10, 245],⟨areaIndex (2,5,9),true,(83653/250000)⟩⟩, .regular ⟨.polynomial 24,[252, 12, 247],⟨areaIndex (3,5,7),true,(6153/20000)⟩⟩,
   .regular ⟨.polynomial 25,[253, 9, 246],⟨areaIndex (3,5,9),true,(375761/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 1, 277, 272, 241],⟨areaIndex (2,3,7),true,(48527/500000)⟩⟩,
   .regular ⟨.polynomial 5,[273, 248, 3, 255, 236],⟨areaIndex (2,5,8),true,(1836/15625)⟩⟩, .regular ⟨.polynomial 38,[251, 25, 264, 7, 0, 279, 18],⟨areaIndex (2,5,7),true,(120983/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 252, 279, 257, 280, 254, 12],⟨areaIndex (1,5,8),true,(178319/1000000)⟩⟩, .regular ⟨.polynomial 12,[1, 17, 252],⟨areaIndex (2,5,9),true,(334621/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(334621/1000000)⟩, ⟨areaIndex (1,5,8),true,(178319/1000000)⟩, ⟨areaIndex (2,5,7),true,(120983/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(1836/15625)⟩, ⟨areaIndex (2,3,7),true,(48527/500000)⟩, ⟨areaIndex (3,5,9),true,(375761/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(6153/20000)⟩, ⟨areaIndex (2,5,9),true,(83653/250000)⟩, ⟨areaIndex (1,3,4),true,(60677/200000)⟩,
   ⟨areaIndex (0,1,3),true,(78483/250000)⟩, ⟨areaIndex (1,3,5),true,(357541/500000)⟩, ⟨areaIndex (2,4,8),false,(130703/200000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[202, 19, 267, 4, 303, 9, 13],⟨areaIndex (0,1,7),true,(6397/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[203, 20, 268, 5, 30, 11, 2],⟨areaIndex (1,5,7),true,(243617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[244, 258, 5, 37, 276, 263, 7],⟨areaIndex (3,8,9),true,(189871/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[14, 56, 270, 275, 225, 15],⟨areaIndex (3,4,7),false,(25523/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,2,5, true⟩,[244, 256, 1, 263, 281, 4],⟨areaIndex (2,5,8),true,(23501/200000)⟩⟩, .regular ⟨.polynomial 25,[264, 2, 257],⟨areaIndex (3,5,9),true,(375871/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 260, 287, 265, 288, 262, 2],⟨areaIndex (1,5,8),true,(2229/12500)⟩⟩, .regular ⟨.polynomial 11,[253, 0, 266],⟨areaIndex (1,3,8),false,(718851/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,7, false⟩,[256, 264, 298, 300, 7, 289, 6],⟨areaIndex (1,7,8),true,(2881/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[251, 265, 4, 44, 283, 270, 3],⟨areaIndex (3,8,9),true,(47477/250000)⟩⟩,
   .regular ⟨.polynomial 17,[1, 264],⟨areaIndex (1,3,5),true,(71509/100000)⟩⟩, .regular ⟨.polynomial 25,[270, 1, 263],⟨areaIndex (3,5,9),true,(93977/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(93977/250000)⟩, ⟨areaIndex (1,3,5),true,(71509/100000)⟩, ⟨areaIndex (3,8,9),true,(47477/250000)⟩,
   ⟨areaIndex (1,7,8),true,(2881/25000)⟩, ⟨areaIndex (1,3,8),false,(718851/1000000)⟩, ⟨areaIndex (1,5,8),true,(2229/12500)⟩,
   ⟨areaIndex (3,5,9),true,(375871/1000000)⟩, ⟨areaIndex (2,5,8),true,(23501/200000)⟩, ⟨areaIndex (3,4,7),false,(25523/100000)⟩,
   ⟨areaIndex (3,8,9),true,(189871/1000000)⟩, ⟨areaIndex (1,5,7),true,(243617/1000000)⟩, ⟨areaIndex (0,1,7),true,(6397/50000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 38,[266, 40, 279, 1, 7, 294, 4],⟨areaIndex (2,5,7),true,(60493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[255, 43, 0, 285, 287, 274, 1],⟨areaIndex (3,7,9),true,(30711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[256, 270, 9, 49, 288, 275, 2],⟨areaIndex (3,8,9),true,(189921/1000000)⟩⟩, .regular ⟨.polynomial 39,[309, 304, 1],⟨areaIndex (0,3,9),true,(77211/250000)⟩⟩,
   .regular ⟨.polynomial 25,[275, 1, 268],⟨areaIndex (3,5,9),true,(375921/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(375921/1000000)⟩, ⟨areaIndex (0,3,9),true,(77211/250000)⟩, ⟨areaIndex (3,8,9),true,(189921/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(30711/250000)⟩, ⟨areaIndex (2,5,7),true,(60493/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(77211/250000)⟩, ⟨areaIndex (0,5,6),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,6),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(15101/50000)⟩, ⟨areaIndex (2,5,6),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(153/500)⟩, ⟨areaIndex (3,5,9),true,(375921/1000000)⟩, ⟨areaIndex (4,5,7),true,(15101/50000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hs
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
  have hsub : exported.all (state21.contains) = true := by decide +kernel
  intro e he
  exact hb22 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmmpmlStage0
