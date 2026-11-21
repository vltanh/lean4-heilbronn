module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_EF/rmmpmpmppp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmpppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((13499/31250),(168467/200000)), ((163723/1000000),(589857/1000000)), ((93/250),(110043/125000)), ((539813/1000000),(907/1000)), ((359427/1000000),(413729/500000)), ((589633/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((221041/1000000),(153827/250000)), ((5191/40000),(53539/100000)), ((480881/1000000),(907/1000)), ((266321/1000000),(807987/1000000)), ((14469/20000),(1)), ((32443/250000),(157/250))]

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
   Bracket.fact (1,7,8) false, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false,
   Bracket.fact (0,4,8) false, Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (2,4,7) true,
   Bracket.fact (2,4,8) false, Bracket.fact (0,7,9) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (1,5,8) false, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,2,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false, Bracket.fact (1,4,8) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(53851/62500)⟩, ⟨areaIndex (2,4,9),false,(158973961/250000000)⟩, ⟨areaIndex (2,4,5),false,(424580334581/500000000000)⟩,
   ⟨areaIndex (2,3,9),false,(30506199/62500000)⟩, ⟨areaIndex (2,3,5),false,(241351/250000)⟩, ⟨areaIndex (2,3,4),false,(639403711/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(234773761/250000000)⟩, ⟨areaIndex (1,4,5),false,(413729/500000)⟩, ⟨areaIndex (1,3,5),false,(984773761/1000000000)⟩,
   ⟨areaIndex (0,5,9),false,(17751/31250)⟩, ⟨areaIndex (0,2,9),false,(347/500)⟩, ⟨areaIndex (0,2,5),false,(1953373293/3906250000)⟩,
   ⟨areaIndex (0,2,4),false,(13398420943/15625000000)⟩, ⟨areaIndex (0,2,3),false,(22481561119/25000000000)⟩, ⟨areaIndex (0,1,5),false,(10470551607/31250000000)⟩,
   ⟨areaIndex (0,1,4),false,(157999327667/200000000000)⟩, ⟨areaIndex (0,1,3),false,(176095620581/200000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(33426711/250000000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(359427/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,9),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(279/1000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,4),true,(10415742843/100000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(72281864409/200000000000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (53851/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (158973961/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (424580334581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (30506199/62500000) (by decide) (by decide +kernel) (by decide +kernel)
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
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (639403711/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (234773761/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (413729/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (984773761/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (17751/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cap_seed hs (0,2,9) true (347/500) (by decide) (by decide +kernel) (by
        have hc := S.acs_ceiling
        norm_num [pointAt,cloud,Bracket.eval,sgArea] at hc ⊢
        unfold sarea at hc ⊢
        linarith only [hc]),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (1953373293/3906250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (13398420943/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (22481561119/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (10470551607/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (157999327667/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (33426711/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (359427/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (10415742843/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (72281864409/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,5,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,3,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,1,3,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 0 2 1 3 4 7

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 0 3 1 2 4 7

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 3 1 2 5 7

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 4 0 3 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 2 4 0 5 8 9

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 2 4 3 5 7 8

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 2 5 0 1 3 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 5 1 4 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 7 0 1 2 3

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 9 1 2 3 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 5 9 1 2 4 8

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 3 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 5 9 2 3 7 8

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 0 1 2 3

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,1,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,1,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,5,8,9)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,7,8)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((-1),[(3,4,7),(0,3,7)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(0,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 4) (c := 5) (d := 0) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(0,3,9),(0,5,9)]), ((1023/1000),[(0,3,9)]), ((1023/1000),[(3,5,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 3) (c := 4) (d := 5) (e := 0) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(0,1,3)]), ((1),[(1,7,8)]), ((1),[(3,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 1 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((1),[(1,7,8)]), ((1),[(7,8,9)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 1 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms42 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms43 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((1),[(2,7,8)]), ((1),[(7,8,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 9 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (0,1,8) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (1,3,4) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (1,4,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (2,3,4) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (2,4,5) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (2,4,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (2,5,8) 7

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .fan (3,4,7) 8

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (3,5,7) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .plucker ⟨2,1,4,7,9⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨3,0,2,4,5⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 2 4 3 5 8 9

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .six 2 7 0 1 5 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 3 7 2 5 8 9

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 7 8 2 3 5 9

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 8 9 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (2,4,5,7)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (4,7,8,9)

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .fan (0,2,4) 7

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .fan (1,5,8) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,1,2,4,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 3 7 1 5 8 9

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .affine (0,1,3,8)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,5,8,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (2,4,8,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (5,7,8,9)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .fan (0,2,8) 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (1,5,9) 8

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .six 0 8 2 3 4 5

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .six 2 4 3 7 8 9

def clause78 : Clause := [(relation78.index facts false).getD []]

def relation79 : Relation := .six 3 7 1 2 5 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 3 8 2 4 5 7

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .affine (0,2,4,7)

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .affine (0,3,5,7)

def clause82 : Clause := [(relation82.index facts false).getD []]

def relation83 : Relation := .affine (0,4,8,9)

def clause83 : Clause := [(relation83.index facts true).getD []]

def relation84 : Relation := .affine (2,5,8,9)

def clause84 : Clause := [(relation84.index facts true).getD []]

def terms85 : SignedPoly := [((1),[(2,3,4),(3,4,7)]), ((-1023/1000),[(2,3,4)]), ((1023/1000),[(2,3,7)])]

def clause85 : Clause := [(terms85.index facts).getD []]

theorem clause85_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause85).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms85 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 2) (c := 1) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms85,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation86 : Relation := .fan (2,3,5) 7

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .fan (2,5,9) 8

def clause87 : Clause := [(relation87.index facts false).getD []]

def relation88 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause89 : Clause := [(relation89.index facts false).getD []]

def relation90 : Relation := .plucker ⟨7,1,3,4,5⟩

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨8,0,2,5,9⟩

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .plucker ⟨8,0,3,5,7⟩

def clause92 : Clause := [(relation92.index facts true).getD []]

def relation93 : Relation := .affine (1,4,5,7)

def clause93 : Clause := [(relation93.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   clause85_holds S hs,
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[9, 50, 18],⟨areaIndex (0,5,8),false,(23877/62500)⟩⟩, .regular ⟨.polynomial 1,[1, 36, 32],⟨areaIndex (5,7,9),false,(21113/31250)⟩⟩,
   .regular ⟨.polynomial 2,[64, 54, 63, 58, 17],⟨areaIndex (0,3,5),true,(2349/25000)⟩⟩, .regular ⟨.polynomial 3,[66, 41, 63, 49, 13],⟨areaIndex (1,2,3),true,(52731/500000)⟩⟩,
   .regular ⟨.polynomial 4,[67, 37, 62, 50, 14],⟨areaIndex (1,2,5),true,(52731/500000)⟩⟩, .regular ⟨.polynomial 5,[67, 43, 58, 1, 18],⟨areaIndex (1,3,9),true,(26123/250000)⟩⟩,
   .regular ⟨.polynomial 6,[45, 33, 44, 36, 11],⟨areaIndex (3,5,9),true,(114467/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 40, 58, 2, 13],⟨areaIndex (0,2,5),true,(5003/50000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 26, 42, 1, 8],⟨areaIndex (3,5,8),true,(111973/1000000)⟩⟩, .regular ⟨.polynomial 9,[47, 32, 42, 36, 10],⟨areaIndex (3,5,9),true,(30263/250000)⟩⟩,
   .regular ⟨.polynomial 10,[55, 67, 39, 73, 53, 70, 22],⟨areaIndex (1,3,7),true,(27157/200000)⟩⟩, .regular ⟨.polynomial 11,[60, 66, 54, 71, 59, 67, 27],⟨areaIndex (2,4,7),true,(56887/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(56887/500000)⟩, ⟨areaIndex (1,3,7),true,(27157/200000)⟩, ⟨areaIndex (3,5,9),true,(30263/250000)⟩,
   ⟨areaIndex (3,5,8),true,(111973/1000000)⟩, ⟨areaIndex (0,2,5),true,(5003/50000)⟩, ⟨areaIndex (3,5,9),true,(114467/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(26123/250000)⟩, ⟨areaIndex (1,2,5),true,(52731/500000)⟩, ⟨areaIndex (1,2,3),true,(52731/500000)⟩,
   ⟨areaIndex (0,3,5),true,(2349/25000)⟩, ⟨areaIndex (5,7,9),false,(21113/31250)⟩, ⟨areaIndex (0,5,8),false,(23877/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[7, 67, 47, 74, 60, 9, 25],⟨areaIndex (1,5,7),true,(114209/1000000)⟩⟩, .regular ⟨.polynomial 13,[68, 49, 38, 72, 67, 1, 18],⟨areaIndex (0,7,8),true,(54847/500000)⟩⟩,
   .regular ⟨.polynomial 14,[32, 73, 64, 51, 65, 50, 15],⟨areaIndex (0,5,8),true,(73113/500000)⟩⟩, .regular ⟨.polynomial 15,[41, 51, 40, 52, 6, 3, 20],⟨areaIndex (5,7,8),true,(56391/500000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 51, 5, 8, 71, 11, 20],⟨areaIndex (0,1,7),true,(55703/500000)⟩⟩, .regular ⟨.polynomial 17,[73, 52, 46, 9, 72, 54, 21],⟨areaIndex (0,4,7),true,(17853/125000)⟩⟩,
   .regular ⟨.polynomial 18,[63, 53, 47, 13, 61, 57, 20],⟨areaIndex (1,3,7),true,(141213/1000000)⟩⟩, .regular ⟨.polynomial 19,[62, 52, 40, 14, 61, 54, 21],⟨areaIndex (1,7,9),true,(141213/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[83, 49, 16, 2, 80, 63, 36],⟨areaIndex (2,4,7),true,(119879/1000000)⟩⟩, .regular ⟨.polynomial 21,[17, 40, 2, 54, 69, 11, 27],⟨areaIndex (2,3,7),true,(147677/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[71, 40, 58, 63, 69, 45, 22],⟨areaIndex (1,4,8),true,(49689/500000)⟩⟩, .regular ⟨.polynomial 23,[4, 41, 48, 64, 63, 13, 21],⟨areaIndex (1,3,8),true,(131631/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(131631/1000000)⟩, ⟨areaIndex (1,4,8),true,(49689/500000)⟩, ⟨areaIndex (2,3,7),true,(147677/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(119879/1000000)⟩, ⟨areaIndex (1,7,9),true,(141213/1000000)⟩, ⟨areaIndex (1,3,7),true,(141213/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(17853/125000)⟩, ⟨areaIndex (0,1,7),true,(55703/500000)⟩, ⟨areaIndex (5,7,8),true,(56391/500000)⟩,
   ⟨areaIndex (0,5,8),true,(73113/500000)⟩, ⟨areaIndex (0,7,8),true,(54847/500000)⟩, ⟨areaIndex (1,5,7),true,(114209/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[2, 42, 49, 57, 56, 14, 22],⟨areaIndex (2,3,8),true,(132521/1000000)⟩⟩, .regular ⟨.polynomial 25,[88, 50, 21, 11, 85, 65, 41],⟨areaIndex (2,7,8),true,(19253/200000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 9, 7],⟨areaIndex (0,3,7),false,(31393/50000)⟩⟩, .regular ⟨.polynomial 27,[10, 13, 67],⟨areaIndex (0,1,8),true,(3141/10000)⟩⟩,
   .regular ⟨.polynomial 28,[85, 14, 2],⟨areaIndex (0,2,8),true,(298959/1000000)⟩⟩, .regular ⟨.polynomial 29,[83, 15, 54],⟨areaIndex (0,3,7),true,(147847/500000)⟩⟩,
   .regular ⟨.polynomial 30,[15, 80, 48],⟨areaIndex (0,5,9),true,(166113/500000)⟩⟩, .regular ⟨.polynomial 31,[18, 71, 15],⟨areaIndex (1,5,8),true,(319991/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 68, 60],⟨areaIndex (2,3,4),true,(318521/1000000)⟩⟩, .regular ⟨.polynomial 33,[68, 7, 17],⟨areaIndex (2,5,8),true,(302047/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[25, 59, 18],⟨areaIndex (3,5,7),true,(63551/200000)⟩⟩, .support 35 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [64, 8] ⟨areaIndex (0,3,4),true,(21553/200000)⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(21553/200000)⟩, ⟨areaIndex (3,5,7),true,(63551/200000)⟩, ⟨areaIndex (2,5,8),true,(302047/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(318521/1000000)⟩, ⟨areaIndex (1,5,8),true,(319991/1000000)⟩, ⟨areaIndex (0,5,9),true,(166113/500000)⟩,
   ⟨areaIndex (0,3,7),true,(147847/500000)⟩, ⟨areaIndex (0,2,8),true,(298959/1000000)⟩, ⟨areaIndex (0,1,8),true,(3141/10000)⟩,
   ⟨areaIndex (0,3,7),false,(31393/50000)⟩, ⟨areaIndex (2,7,8),true,(19253/200000)⟩, ⟨areaIndex (2,3,8),true,(132521/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 36 ⟨areaIndex (0,3,9), areaIndex (0,5,9), areaIndex (3,5,9), (1023/1000)⟩ [89, 45] ⟨areaIndex (3,5,9),true,(62041/500000)⟩, .regular ⟨.polynomial 37,[67],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(681479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,0,2, true⟩,[55, 15, 93, 11, 102, 52],⟨areaIndex (0,2,8),false,(660017/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[55, 83, 22, 23, 100, 36, 7],⟨areaIndex (2,3,7),true,(204791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[56, 84, 23, 24, 12, 88, 77],⟨areaIndex (2,7,8),true,(23449/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,9, true⟩,[55, 1, 12, 99, 52, 45],⟨areaIndex (2,7,9),false,(444507/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[56, 2, 13, 100, 95, 80, 73],⟨areaIndex (4,5,7),true,(90303/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[4, 2, 30, 101, 97, 82, 68],⟨areaIndex (3,7,9),true,(3151/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,0,2, true⟩,[54, 63, 95, 30, 56, 55],⟨areaIndex (0,2,8),false,(4389/8000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,1,5, false⟩,[55, 64, 96, 31, 107, 52],⟨areaIndex (1,5,8),false,(308183/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[55, 38, 15, 23, 93, 85, 80],⟨areaIndex (2,8,9),true,(173333/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(173333/1000000)⟩, ⟨areaIndex (1,5,8),false,(308183/500000)⟩, ⟨areaIndex (0,2,8),false,(4389/8000)⟩,
   ⟨areaIndex (3,7,9),true,(3151/25000)⟩, ⟨areaIndex (4,5,7),true,(90303/500000)⟩, ⟨areaIndex (2,7,9),false,(444507/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(23449/200000)⟩, ⟨areaIndex (2,3,7),true,(204791/1000000)⟩, ⟨areaIndex (0,2,8),false,(660017/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(681479/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (3,5,9),true,(62041/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,8,5), 7,2,9, false⟩,[1, 32, 88, 35, 94, 81, 0],⟨areaIndex (2,7,9),true,(99283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[11, 14, 84, 8, 112, 111, 110],⟨areaIndex (0,1,7),true,(2416/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[12, 15, 85, 9, 12],⟨areaIndex (3,5,7),false,(609209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[13, 16, 86, 10, 51, 14],⟨areaIndex (5,7,9),false,(566003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,1,7, true⟩,[53, 72, 4, 88, 100, 95, 32],⟨areaIndex (1,7,8),true,(100051/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,5, false⟩,[53, 71, 5, 19, 92, 16],⟨areaIndex (3,5,8),true,(59203/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[3, 38, 79, 0, 50, 49, 102],⟨areaIndex (1,2,8),true,(97209/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,3, false⟩,[4, 39, 80, 1, 99, 36],⟨areaIndex (1,3,8),true,(13339/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[5, 40, 81, 2, 50, 97, 36],⟨areaIndex (1,8,9),true,(201621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,3, false⟩,[6, 41, 82, 3, 96, 16],⟨areaIndex (2,3,8),true,(145747/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[7, 42, 83, 4, 96, 91, 9],⟨areaIndex (2,8,9),true,(12829/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[7, 76, 77, 43, 89, 88, 86],⟨areaIndex (3,4,8),true,(123561/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(123561/1000000)⟩, ⟨areaIndex (2,8,9),true,(12829/62500)⟩, ⟨areaIndex (2,3,8),true,(145747/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(201621/1000000)⟩, ⟨areaIndex (1,3,8),true,(13339/100000)⟩, ⟨areaIndex (1,2,8),true,(97209/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(59203/500000)⟩, ⟨areaIndex (1,7,8),true,(100051/1000000)⟩, ⟨areaIndex (5,7,9),false,(566003/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(609209/1000000)⟩, ⟨areaIndex (0,1,7),true,(2416/15625)⟩, ⟨areaIndex (2,7,9),true,(99283/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[7, 85],⟨areaIndex (0,1,3),true,(699901/1000000)⟩⟩, .regular ⟨.polynomial 40,[19, 86],⟨areaIndex (0,2,3),true,(143419/200000)⟩⟩,
   .regular ⟨.polynomial 41,[9, 79],⟨areaIndex (1,5,9),true,(699901/1000000)⟩⟩, .regular ⟨.polynomial 42,[21, 88],⟨areaIndex (2,3,5),true,(143419/200000)⟩⟩,
   .regular ⟨.polynomial 43,[22, 81],⟨areaIndex (2,5,9),true,(143419/200000)⟩⟩, .regular ⟨.polynomial 44,[15, 51, 12],⟨areaIndex (0,1,8),true,(364369/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[10, 43, 6],⟨areaIndex (1,3,4),true,(356329/1000000)⟩⟩, .regular ⟨.polynomial 46,[44, 10, 87],⟨areaIndex (1,4,9),true,(393999/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[10, 104, 8],⟨areaIndex (2,3,4),true,(90577/250000)⟩⟩, .regular ⟨.polynomial 48,[48, 104, 25],⟨areaIndex (2,4,5),true,(78697/200000)⟩⟩,
   .regular ⟨.polynomial 49,[106, 11, 90],⟨areaIndex (2,4,9),true,(12227/31250)⟩⟩, .regular ⟨.polynomial 50,[106, 29, 55],⟨areaIndex (2,5,8),true,(323027/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(323027/1000000)⟩, ⟨areaIndex (2,4,9),true,(12227/31250)⟩, ⟨areaIndex (2,4,5),true,(78697/200000)⟩,
   ⟨areaIndex (2,3,4),true,(90577/250000)⟩, ⟨areaIndex (1,4,9),true,(393999/1000000)⟩, ⟨areaIndex (1,3,4),true,(356329/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(364369/1000000)⟩, ⟨areaIndex (2,5,9),true,(143419/200000)⟩, ⟨areaIndex (2,3,5),true,(143419/200000)⟩,
   ⟨areaIndex (1,5,9),true,(699901/1000000)⟩, ⟨areaIndex (0,2,3),true,(143419/200000)⟩, ⟨areaIndex (0,1,3),true,(699901/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 51,[12, 97, 94],⟨areaIndex (3,4,7),true,(309561/1000000)⟩⟩, .regular ⟨.polynomial 52,[19, 98, 57],⟨areaIndex (3,5,7),true,(81047/250000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 126, 135, 38, 89],⟨areaIndex (0,3,5),true,(2377/25000)⟩⟩, .regular ⟨.polynomial 3,[138, 113, 13, 121, 85],⟨areaIndex (1,2,3),true,(108557/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[139, 11, 68, 122, 86],⟨areaIndex (1,2,5),true,(109503/1000000)⟩⟩, .regular ⟨.polynomial 53,[125, 6, 123, 56, 34],⟨areaIndex (1,2,4),true,(106941/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[17, 116, 131, 2, 91],⟨areaIndex (1,3,9),true,(53031/500000)⟩⟩, .regular ⟨.polynomial 54,[17, 109, 4, 10, 41],⟨areaIndex (0,3,4),true,(27877/250000)⟩⟩,
   .regular ⟨.polynomial 7,[141, 15, 49, 3, 86],⟨areaIndex (0,2,5),true,(54877/500000)⟩⟩, .regular ⟨.polynomial 55,[0, 111, 133, 17, 42],⟨areaIndex (0,3,5),true,(56419/500000)⟩⟩,
   .regular ⟨.polynomial 8,[18, 100, 10, 45, 82],⟨areaIndex (3,5,8),true,(1549/12500)⟩⟩, .regular ⟨.polynomial 9,[121, 106, 18, 110, 84],⟨areaIndex (3,5,9),true,(12443/100000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(12443/100000)⟩, ⟨areaIndex (3,5,8),true,(1549/12500)⟩, ⟨areaIndex (0,3,5),true,(56419/500000)⟩,
   ⟨areaIndex (0,2,5),true,(54877/500000)⟩, ⟨areaIndex (0,3,4),true,(27877/250000)⟩, ⟨areaIndex (1,3,9),true,(53031/500000)⟩,
   ⟨areaIndex (1,2,4),true,(106941/1000000)⟩, ⟨areaIndex (1,2,5),true,(109503/1000000)⟩, ⟨areaIndex (1,2,3),true,(108557/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(2377/25000)⟩, ⟨areaIndex (3,5,7),true,(81047/250000)⟩, ⟨areaIndex (3,4,7),true,(309561/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 11,[6, 54, 127, 22, 132, 4, 100],⟨areaIndex (2,4,7),true,(24687/200000)⟩⟩, .regular ⟨.polynomial 12,[8, 55, 120, 24, 133, 3, 98],⟨areaIndex (1,5,7),true,(60029/500000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 122, 111, 145, 140, 1, 91],⟨areaIndex (0,7,8),true,(113527/1000000)⟩⟩, .regular ⟨.polynomial 14,[105, 146, 137, 17, 56, 123, 88],⟨areaIndex (0,5,8),true,(158991/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[14, 124, 113, 18, 5, 3, 93],⟨areaIndex (5,7,8),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 56,[107, 20, 113, 19, 5, 125, 90],⟨areaIndex (3,5,8),true,(32183/250000)⟩⟩,
   .regular ⟨.polynomial 17,[10, 125, 17, 9, 60, 20, 52],⟨areaIndex (0,4,7),true,(88587/500000)⟩⟩, .regular ⟨.polynomial 18,[24, 126, 18, 14, 134, 27, 52],⟨areaIndex (1,3,7),true,(196229/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[135, 27, 113, 15, 24, 127, 53],⟨areaIndex (1,7,9),true,(196459/1000000)⟩⟩, .regular ⟨.polynomial 57,[154, 51, 5, 141, 27, 128, 46],⟨areaIndex (0,2,7),true,(96657/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[22, 49, 112, 53, 29, 119, 43],⟨areaIndex (2,8,9),true,(207563/1000000)⟩⟩, .regular ⟨.polynomial 20,[158, 22, 19, 4, 33, 138, 111],⟨areaIndex (2,4,7),true,(32571/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(32571/250000)⟩, ⟨areaIndex (2,8,9),true,(207563/1000000)⟩, ⟨areaIndex (0,2,7),true,(96657/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(196459/1000000)⟩, ⟨areaIndex (1,3,7),true,(196229/1000000)⟩, ⟨areaIndex (0,4,7),true,(88587/500000)⟩,
   ⟨areaIndex (3,5,8),true,(32183/250000)⟩, ⟨areaIndex (5,7,8),true,(64153/500000)⟩, ⟨areaIndex (0,5,8),true,(158991/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(113527/1000000)⟩, ⟨areaIndex (1,5,7),true,(60029/500000)⟩, ⟨areaIndex (2,4,7),true,(24687/200000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 22,[18, 114, 132, 33, 41, 119, 96],⟨areaIndex (1,4,8),true,(25543/250000)⟩⟩, .regular ⟨.polynomial 23,[5, 115, 122, 34, 44, 13, 45],⟨areaIndex (1,3,8),true,(84619/500000)⟩⟩,
   .regular ⟨.polynomial 24,[57, 116, 123, 33, 56, 14, 46],⟨areaIndex (2,3,8),true,(709/4000)⟩⟩, .regular ⟨.polynomial 59,[15, 57, 34, 124, 137, 10, 61],⟨areaIndex (7,8,9),true,(6423/62500)⟩⟩,
   .regular ⟨.polynomial 60,[31, 118, 130, 5, 30, 124, 62],⟨areaIndex (4,8,9),true,(49389/500000)⟩⟩, .regular ⟨.polynomial 26,[117, 51, 9],⟨areaIndex (0,3,7),false,(264813/500000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 15, 60],⟨areaIndex (0,2,8),true,(327429/1000000)⟩⟩, .regular ⟨.polynomial 29,[157, 16, 128],⟨areaIndex (0,3,7),true,(299527/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[16, 154, 122],⟨areaIndex (0,5,9),true,(344991/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 141, 45],⟨areaIndex (2,3,4),true,(393811/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[10, 141, 62],⟨areaIndex (2,4,5),true,(40389/100000)⟩⟩, .regular ⟨.polynomial 33,[142, 65, 18],⟨areaIndex (2,5,8),true,(338551/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(338551/1000000)⟩, ⟨areaIndex (2,4,5),true,(40389/100000)⟩, ⟨areaIndex (2,3,4),true,(393811/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(344991/1000000)⟩, ⟨areaIndex (0,3,7),true,(299527/1000000)⟩, ⟨areaIndex (0,2,8),true,(327429/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(264813/500000)⟩, ⟨areaIndex (4,8,9),true,(49389/500000)⟩, ⟨areaIndex (7,8,9),true,(6423/62500)⟩,
   ⟨areaIndex (2,3,8),true,(709/4000)⟩, ⟨areaIndex (1,3,8),true,(84619/500000)⟩, ⟨areaIndex (1,4,8),true,(25543/250000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 34,[18, 133, 19],⟨areaIndex (3,5,7),true,(175019/500000)⟩⟩, .regular ⟨.polynomial 62,[131, 8, 9],⟨areaIndex (4,7,9),true,(147273/500000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [37, 8] ⟨areaIndex (0,3,4),true,(29859/200000)⟩, .regular ⟨.polynomial 38,[5],⟨areaIndex (2,4,5),false,(606189/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[5],⟨areaIndex (2,3,4),false,(59611/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[128, 156, 22, 63, 51, 37, 7],⟨areaIndex (2,3,7),true,(236027/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[129, 157, 23, 64, 11, 59, 150],⟨areaIndex (2,7,8),true,(121541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,9, true⟩,[128, 1, 11, 21, 125, 118],⟨areaIndex (2,7,9),false,(440711/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[129, 2, 12, 22, 168, 9, 146],⟨areaIndex (4,5,7),true,(196551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[71, 2, 30, 23, 170, 155, 141],⟨areaIndex (3,7,9),true,(26841/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[126, 9, 32, 26, 164, 156, 53],⟨areaIndex (2,7,9),true,(217359/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[126, 2, 33, 162, 64, 155, 11],⟨areaIndex (2,7,8),true,(121597/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(121597/1000000)⟩, ⟨areaIndex (2,7,9),true,(217359/1000000)⟩, ⟨areaIndex (3,7,9),true,(26841/200000)⟩,
   ⟨areaIndex (4,5,7),true,(196551/1000000)⟩, ⟨areaIndex (2,7,9),false,(440711/1000000)⟩, ⟨areaIndex (2,7,8),true,(121541/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(236027/1000000)⟩, ⟨areaIndex (2,3,4),false,(59611/100000)⟩, ⟨areaIndex (2,4,5),false,(606189/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(29859/200000)⟩, ⟨areaIndex (4,7,9),true,(147273/500000)⟩, ⟨areaIndex (3,5,7),true,(175019/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 60, 156, 21, 168, 28, 163],⟨areaIndex (1,7,8),true,(6819/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[83, 12, 156, 7, 184, 60, 182],⟨areaIndex (0,1,7),true,(155229/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[84, 13, 157, 8, 60, 41],⟨areaIndex (0,2,7),true,(102089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[11, 6, 158, 27, 85, 153],⟨areaIndex (3,5,7),false,(69831/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[12, 7, 159, 28, 124, 147],⟨areaIndex (5,7,9),false,(104747/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[1, 36, 150, 35, 49, 48, 173],⟨areaIndex (1,2,8),true,(2483/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[2, 37, 151, 36, 47, 63, 33],⟨areaIndex (1,8,9),true,(903/4000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,2,9, false⟩,[3, 38, 152, 37, 165, 62, 8],⟨areaIndex (2,8,9),true,(225551/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[3, 28, 146, 39, 158, 55, 155],⟨areaIndex (3,4,8),true,(65727/500000)⟩⟩, .regular ⟨.polynomial 39,[8, 154],⟨areaIndex (0,1,3),true,(354477/500000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 155],⟨areaIndex (0,2,3),true,(721447/1000000)⟩⟩, .regular ⟨.polynomial 41,[10, 31],⟨areaIndex (1,5,9),true,(359361/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(359361/500000)⟩, ⟨areaIndex (0,2,3),true,(721447/1000000)⟩, ⟨areaIndex (0,1,3),true,(354477/500000)⟩,
   ⟨areaIndex (3,4,8),true,(65727/500000)⟩, ⟨areaIndex (2,8,9),true,(225551/1000000)⟩, ⟨areaIndex (1,8,9),true,(903/4000)⟩,
   ⟨areaIndex (1,2,8),true,(2483/25000)⟩, ⟨areaIndex (5,7,9),false,(104747/200000)⟩, ⟨areaIndex (3,5,7),false,(69831/125000)⟩,
   ⟨areaIndex (0,2,7),true,(102089/1000000)⟩, ⟨areaIndex (0,1,7),true,(155229/1000000)⟩, ⟨areaIndex (1,7,8),true,(6819/62500)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 42,[12, 157],⟨areaIndex (2,3,5),true,(721447/1000000)⟩⟩, .regular ⟨.polynomial 43,[13, 33],⟨areaIndex (2,5,9),true,(146243/200000)⟩⟩,
   .regular ⟨.polynomial 63,[11, 43, 38],⟨areaIndex (0,2,4),true,(409547/1000000)⟩⟩, .regular ⟨.polynomial 45,[37, 38, 6],⟨areaIndex (1,3,4),true,(25179/62500)⟩⟩,
   .regular ⟨.polynomial 46,[39, 9, 35],⟨areaIndex (1,4,9),true,(4267/10000)⟩⟩, .regular ⟨.polynomial 64,[51, 16, 48],⟨areaIndex (1,5,8),true,(89367/250000)⟩⟩,
   .regular ⟨.polynomial 47,[39, 174, 9],⟨areaIndex (2,3,4),true,(50213/125000)⟩⟩, .regular ⟨.polynomial 48,[43, 174, 22],⟨areaIndex (2,4,5),true,(83967/200000)⟩⟩,
   .regular ⟨.polynomial 49,[176, 12, 39],⟨areaIndex (2,4,9),true,(417329/1000000)⟩⟩, .regular ⟨.polynomial 50,[176, 21, 52],⟨areaIndex (2,5,8),true,(342903/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 167, 164],⟨areaIndex (3,4,7),true,(158727/500000)⟩⟩, .regular ⟨.polynomial 3,[206, 181, 12, 189, 153],⟨areaIndex (1,2,3),true,(5457/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(5457/50000)⟩, ⟨areaIndex (3,4,7),true,(158727/500000)⟩, ⟨areaIndex (2,5,8),true,(342903/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(417329/1000000)⟩, ⟨areaIndex (2,4,5),true,(83967/200000)⟩, ⟨areaIndex (2,3,4),true,(50213/125000)⟩,
   ⟨areaIndex (1,5,8),true,(89367/250000)⟩, ⟨areaIndex (1,4,9),true,(4267/10000)⟩, ⟨areaIndex (1,3,4),true,(25179/62500)⟩,
   ⟨areaIndex (0,2,4),true,(409547/1000000)⟩, ⟨areaIndex (2,5,9),true,(146243/200000)⟩, ⟨areaIndex (2,3,5),true,(721447/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 4,[207, 10, 63, 190, 154],⟨areaIndex (1,2,5),true,(56347/500000)⟩⟩, .regular ⟨.polynomial 65,[14, 180, 64, 31, 107],⟨areaIndex (0,2,7),true,(20507/200000)⟩⟩,
   .regular ⟨.polynomial 53,[194, 5, 192, 50, 30],⟨areaIndex (1,2,4),true,(57779/500000)⟩⟩, .regular ⟨.polynomial 5,[17, 185, 200, 3, 160],⟨areaIndex (1,3,9),true,(107179/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 175, 186, 178, 35],⟨areaIndex (3,5,9),true,(127063/1000000)⟩⟩, .regular ⟨.polynomial 7,[210, 15, 44, 4, 155],⟨areaIndex (0,2,5),true,(113813/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[0, 180, 202, 17, 38],⟨areaIndex (0,3,5),true,(128143/1000000)⟩⟩, .regular ⟨.polynomial 66,[157, 39, 6, 174, 17],⟨areaIndex (1,4,5),false,(757919/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[12, 3, 18, 182, 114],⟨areaIndex (4,5,9),true,(133791/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 49, 196, 22, 201, 42, 169],⟨areaIndex (2,4,7),true,(65641/500000)⟩⟩,
   .regular ⟨.polynomial 12,[9, 50, 189, 24, 202, 3, 167],⟨areaIndex (1,5,7),true,(124107/1000000)⟩⟩, .regular ⟨.polynomial 13,[51, 191, 180, 20, 209, 1, 42],⟨areaIndex (0,7,8),true,(26221/200000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(26221/200000)⟩, ⟨areaIndex (1,5,7),true,(124107/1000000)⟩, ⟨areaIndex (2,4,7),true,(65641/500000)⟩,
   ⟨areaIndex (4,5,9),true,(133791/1000000)⟩, ⟨areaIndex (1,4,5),false,(757919/1000000)⟩, ⟨areaIndex (0,3,5),true,(128143/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(113813/1000000)⟩, ⟨areaIndex (3,5,9),true,(127063/1000000)⟩, ⟨areaIndex (1,3,9),true,(107179/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(57779/500000)⟩, ⟨areaIndex (0,2,7),true,(20507/200000)⟩, ⟨areaIndex (1,2,5),true,(56347/500000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 14,[174, 21, 206, 16, 51, 192, 157],⟨areaIndex (0,5,8),true,(21469/125000)⟩⟩, .regular ⟨.polynomial 15,[48, 193, 182, 17, 67, 3, 44],⟨areaIndex (5,7,8),true,(148459/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[176, 19, 182, 18, 9, 194, 159],⟨areaIndex (3,5,8),true,(138733/1000000)⟩⟩, .regular ⟨.polynomial 17,[48, 194, 16, 9, 55, 19, 121],⟨areaIndex (0,4,7),true,(193789/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[24, 195, 17, 15, 203, 27, 48],⟨areaIndex (1,3,7),true,(46301/200000)⟩⟩, .regular ⟨.polynomial 19,[204, 27, 51, 16, 24, 196, 49],⟨areaIndex (1,7,9),true,(116201/500000)⟩⟩,
   .regular ⟨.polynomial 68,[24, 44, 180, 1, 30, 187, 38],⟨areaIndex (1,8,9),true,(122031/500000)⟩⟩, .regular ⟨.polynomial 58,[21, 45, 181, 49, 29, 188, 39],⟨areaIndex (2,8,9),true,(60849/250000)⟩⟩,
   .regular ⟨.polynomial 20,[227, 21, 20, 4, 33, 207, 180],⟨areaIndex (2,4,7),true,(66877/500000)⟩⟩, .regular ⟨.polynomial 22,[18, 183, 201, 33, 39, 12, 165],⟨areaIndex (1,4,8),true,(105471/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 184, 191, 34, 45, 17, 41],⟨areaIndex (1,3,8),true,(97601/500000)⟩⟩, .regular ⟨.polynomial 24,[53, 185, 192, 33, 47, 18, 42],⟨areaIndex (2,3,8),true,(100627/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(100627/500000)⟩, ⟨areaIndex (1,3,8),true,(97601/500000)⟩, ⟨areaIndex (1,4,8),true,(105471/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(66877/500000)⟩, ⟨areaIndex (2,8,9),true,(60849/250000)⟩, ⟨areaIndex (1,8,9),true,(122031/500000)⟩,
   ⟨areaIndex (1,7,9),true,(116201/500000)⟩, ⟨areaIndex (1,3,7),true,(46301/200000)⟩, ⟨areaIndex (0,4,7),true,(193789/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(138733/1000000)⟩, ⟨areaIndex (5,7,8),true,(148459/1000000)⟩, ⟨areaIndex (0,5,8),true,(21469/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 59,[19, 48, 34, 193, 206, 10, 130],⟨areaIndex (7,8,9),true,(3351/31250)⟩⟩, .regular ⟨.polynomial 60,[30, 187, 199, 5, 29, 193, 131],⟨areaIndex (4,8,9),true,(109193/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[186, 48, 9],⟨areaIndex (0,3,7),false,(98749/200000)⟩⟩, .regular ⟨.polynomial 69,[187, 225, 4],⟨areaIndex (0,1,8),false,(592277/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[26, 16, 52],⟨areaIndex (0,2,8),true,(355237/1000000)⟩⟩, .regular ⟨.polynomial 29,[227, 17, 198],⟨areaIndex (0,3,7),true,(63421/200000)⟩⟩,
   .regular ⟨.polynomial 30,[17, 224, 192],⟨areaIndex (0,5,9),true,(44719/125000)⟩⟩, .regular ⟨.polynomial 31,[20, 54, 17],⟨areaIndex (1,5,8),true,(38167/100000)⟩⟩,
   .regular ⟨.polynomial 70,[182, 13, 194],⟨areaIndex (1,5,8),false,(301017/500000)⟩⟩, .regular ⟨.polynomial 70,[1, 14, 195],⟨areaIndex (1,5,9),true,(179683/250000)⟩⟩,
   .regular ⟨.polynomial 32,[10, 214, 49],⟨areaIndex (2,3,4),true,(106427/250000)⟩⟩, .regular ⟨.polynomial 61,[14, 214, 62],⟨areaIndex (2,4,5),true,(84661/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(84661/200000)⟩, ⟨areaIndex (2,3,4),true,(106427/250000)⟩, ⟨areaIndex (1,5,9),true,(179683/250000)⟩,
   ⟨areaIndex (1,5,8),false,(301017/500000)⟩, ⟨areaIndex (1,5,8),true,(38167/100000)⟩, ⟨areaIndex (0,5,9),true,(44719/125000)⟩,
   ⟨areaIndex (0,3,7),true,(63421/200000)⟩, ⟨areaIndex (0,2,8),true,(355237/1000000)⟩, ⟨areaIndex (0,1,8),false,(592277/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(98749/200000)⟩, ⟨areaIndex (4,8,9),true,(109193/1000000)⟩, ⟨areaIndex (7,8,9),true,(3351/31250)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 71,[216, 16, 10],⟨areaIndex (2,4,9),true,(445589/1000000)⟩⟩, .regular ⟨.polynomial 33,[216, 61, 23],⟨areaIndex (2,5,8),true,(22691/62500)⟩⟩,
   .regular ⟨.polynomial 34,[23, 207, 24],⟨areaIndex (3,5,7),true,(11881/31250)⟩⟩, .regular ⟨.polynomial 72,[25, 201, 14],⟨areaIndex (5,7,9),true,(348691/1000000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [41, 13] ⟨areaIndex (0,3,4),true,(41059/250000)⟩, .regular ⟨.polynomial 37,[52],⟨areaIndex (3,4,5),false,(278553/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[7],⟨areaIndex (2,4,5),false,(143573/250000)⟩⟩, .regular ⟨.polynomial 38,[7],⟨areaIndex (2,3,4),false,(115339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[203, 231, 28, 66, 15, 62, 224],⟨areaIndex (2,7,8),true,(125421/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,2,3, false⟩,[17, 68, 33, 67, 58, 45, 21],⟨areaIndex (2,3,7),true,(9843/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[203, 0, 16, 44, 242, 10, 220],⟨areaIndex (4,5,7),true,(104737/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,9, true⟩,[145, 2, 35, 45, 244, 229, 215],⟨areaIndex (3,7,9),true,(135521/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(135521/1000000)⟩, ⟨areaIndex (4,5,7),true,(104737/500000)⟩, ⟨areaIndex (2,3,7),true,(9843/40000)⟩,
   ⟨areaIndex (2,7,8),true,(125421/1000000)⟩, ⟨areaIndex (2,3,4),false,(115339/200000)⟩, ⟨areaIndex (2,4,5),false,(143573/250000)⟩,
   ⟨areaIndex (3,4,5),false,(278553/1000000)⟩, ⟨areaIndex (0,3,4),true,(41059/250000)⟩, ⟨areaIndex (5,7,9),true,(348691/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(11881/31250)⟩, ⟨areaIndex (2,5,8),true,(22691/62500)⟩, ⟨areaIndex (2,4,9),true,(445589/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[200, 9, 37, 31, 238, 230, 58],⟨areaIndex (2,7,9),true,(121517/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[41, 2, 38, 236, 67, 229, 11],⟨areaIndex (2,7,8),true,(127883/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[17, 36, 73, 39, 208, 193],⟨areaIndex (0,5,7),false,(60243/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,7, true⟩,[7, 66, 231, 27, 243, 34, 238],⟨areaIndex (1,7,8),true,(23067/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[158, 13, 231, 6, 259, 66, 257],⟨areaIndex (0,1,7),true,(156157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[159, 14, 232, 7, 66, 47],⟨areaIndex (0,2,7),true,(26213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,4, true⟩,[11, 7, 233, 33, 10, 12],⟨areaIndex (3,4,7),false,(103467/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[12, 8, 234, 34, 161, 229],⟨areaIndex (3,5,7),false,(533819/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[13, 9, 235, 35, 200, 47],⟨areaIndex (5,7,9),false,(499749/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[201, 17, 8, 236, 163, 239],⟨areaIndex (2,3,7),false,(216003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[202, 18, 9, 237, 202],⟨areaIndex (2,7,9),false,(16797/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,2, false⟩,[4, 225, 228, 74, 59, 56, 251],⟨areaIndex (1,2,8),true,(20339/200000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(20339/200000)⟩, ⟨areaIndex (2,7,9),false,(16797/40000)⟩, ⟨areaIndex (2,3,7),false,(216003/500000)⟩,
   ⟨areaIndex (5,7,9),false,(499749/1000000)⟩, ⟨areaIndex (3,5,7),false,(533819/1000000)⟩, ⟨areaIndex (3,4,7),false,(103467/250000)⟩,
   ⟨areaIndex (0,2,7),true,(26213/250000)⟩, ⟨areaIndex (0,1,7),true,(156157/1000000)⟩, ⟨areaIndex (1,7,8),true,(23067/200000)⟩,
   ⟨areaIndex (0,5,7),false,(60243/200000)⟩, ⟨areaIndex (2,7,8),true,(127883/1000000)⟩, ⟨areaIndex (2,7,9),true,(121517/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,9, false⟩,[4, 46, 229, 45, 56, 26, 42],⟨areaIndex (1,8,9),true,(49253/200000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[4, 36, 223, 47, 235, 62, 232],⟨areaIndex (3,4,8),true,(134769/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[12, 231],⟨areaIndex (0,2,3),true,(727733/1000000)⟩⟩, .regular ⟨.polynomial 41,[11, 38],⟨areaIndex (1,5,9),true,(729417/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[14, 233],⟨areaIndex (2,3,5),true,(727733/1000000)⟩⟩, .regular ⟨.polynomial 43,[15, 40],⟨areaIndex (2,5,9),true,(148393/200000)⟩⟩,
   .regular ⟨.polynomial 44,[13, 54, 14],⟨areaIndex (0,1,8),true,(402597/1000000)⟩⟩, .regular ⟨.polynomial 63,[13, 51, 46],⟨areaIndex (0,2,4),true,(86479/200000)⟩⟩,
   .regular ⟨.polynomial 73,[14, 56, 18],⟨areaIndex (0,2,8),true,(1137/3125)⟩⟩, .regular ⟨.polynomial 45,[46, 47, 7],⟨areaIndex (1,3,4),true,(217721/500000)⟩⟩,
   .regular ⟨.polynomial 64,[59, 18, 56],⟨areaIndex (1,5,8),true,(387901/1000000)⟩⟩, .regular ⟨.polynomial 74,[221, 10, 233],⟨areaIndex (1,5,8),false,(599831/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,5,8),false,(599831/1000000)⟩, ⟨areaIndex (1,5,8),true,(387901/1000000)⟩, ⟨areaIndex (1,3,4),true,(217721/500000)⟩,
   ⟨areaIndex (0,2,8),true,(1137/3125)⟩, ⟨areaIndex (0,2,4),true,(86479/200000)⟩, ⟨areaIndex (0,1,8),true,(402597/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(148393/200000)⟩, ⟨areaIndex (2,3,5),true,(727733/1000000)⟩, ⟨areaIndex (1,5,9),true,(729417/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(727733/1000000)⟩, ⟨areaIndex (3,4,8),true,(134769/1000000)⟩, ⟨areaIndex (1,8,9),true,(49253/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[48, 252, 10],⟨areaIndex (2,3,4),true,(429023/1000000)⟩⟩, .regular ⟨.polynomial 47,[29, 253, 11],⟨areaIndex (2,3,8),false,(174463/500000)⟩⟩,
   .regular ⟨.polynomial 48,[53, 253, 27],⟨areaIndex (2,4,5),true,(109057/250000)⟩⟩, .regular ⟨.polynomial 50,[254, 25, 61],⟨areaIndex (2,5,8),true,(184671/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 245, 242],⟨areaIndex (3,4,7),true,(320769/1000000)⟩⟩, .regular ⟨.polynomial 4,[284, 11, 71, 267, 231],⟨areaIndex (1,2,5),true,(114679/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[270, 41, 268, 57, 19],⟨areaIndex (1,2,4),true,(64153/500000)⟩⟩, .regular ⟨.polynomial 6,[14, 250, 261, 253, 35],⟨areaIndex (3,5,9),true,(66177/500000)⟩⟩,
   .regular ⟨.polynomial 75,[5, 251, 43, 254, 36],⟨areaIndex (4,5,9),true,(28441/200000)⟩⟩, .regular ⟨.polynomial 7,[286, 15, 50, 3, 231],⟨areaIndex (0,2,5),true,(23433/200000)⟩⟩,
   .regular ⟨.polynomial 66,[232, 39, 4, 1, 16],⟨areaIndex (1,4,5),false,(140979/200000)⟩⟩, .regular ⟨.polynomial 76,[275, 44, 66, 262, 25],⟨areaIndex (1,5,7),true,(65841/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(65841/500000)⟩, ⟨areaIndex (1,4,5),false,(140979/200000)⟩, ⟨areaIndex (0,2,5),true,(23433/200000)⟩,
   ⟨areaIndex (4,5,9),true,(28441/200000)⟩, ⟨areaIndex (3,5,9),true,(66177/500000)⟩, ⟨areaIndex (1,2,4),true,(64153/500000)⟩,
   ⟨areaIndex (1,2,5),true,(114679/1000000)⟩, ⟨areaIndex (3,4,7),true,(320769/1000000)⟩, ⟨areaIndex (2,5,8),true,(184671/500000)⟩,
   ⟨areaIndex (2,4,5),true,(109057/250000)⟩, ⟨areaIndex (2,3,8),false,(174463/500000)⟩, ⟨areaIndex (2,3,4),true,(429023/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 11,[5, 54, 271, 21, 276, 43, 244],⟨areaIndex (2,4,7),true,(140423/1000000)⟩⟩, .regular ⟨.polynomial 77,[12, 72, 259, 16, 10, 283, 191],⟨areaIndex (0,4,8),true,(40819/250000)⟩⟩,
   .regular ⟨.polynomial 13,[56, 266, 255, 18, 284, 1, 42],⟨areaIndex (0,7,8),true,(17939/125000)⟩⟩, .regular ⟨.polynomial 14,[249, 19, 281, 12, 56, 267, 232],⟨areaIndex (0,5,8),true,(179357/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[49, 268, 257, 13, 73, 3, 44],⟨areaIndex (5,7,8),true,(165439/1000000)⟩⟩, .regular ⟨.polynomial 56,[251, 16, 257, 14, 9, 269, 234],⟨areaIndex (3,5,8),true,(1459/10000)⟩⟩,
   .regular ⟨.polynomial 78,[259, 53, 258, 5, 42, 270, 46],⟨areaIndex (7,8,9),true,(116357/1000000)⟩⟩, .regular ⟨.polynomial 17,[50, 270, 14, 9, 61, 16, 197],⟨areaIndex (0,4,7),true,(21079/100000)⟩⟩,
   .regular ⟨.polynomial 18,[22, 271, 15, 14, 279, 27, 49],⟨areaIndex (1,3,7),true,(3944/15625)⟩⟩, .regular ⟨.polynomial 57,[298, 43, 5, 285, 26, 272, 21],⟨areaIndex (0,2,7),true,(22011/200000)⟩⟩,
   .regular ⟨.polynomial 79,[16, 46, 28, 1, 284, 55, 244],⟨areaIndex (2,3,7),true,(25363/100000)⟩⟩, .regular ⟨.polynomial 68,[24, 47, 257, 2, 31, 264, 39],⟨areaIndex (1,8,9),true,(33691/125000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(33691/125000)⟩, ⟨areaIndex (2,3,7),true,(25363/100000)⟩, ⟨areaIndex (0,2,7),true,(22011/200000)⟩,
   ⟨areaIndex (1,3,7),true,(3944/15625)⟩, ⟨areaIndex (0,4,7),true,(21079/100000)⟩, ⟨areaIndex (7,8,9),true,(116357/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(1459/10000)⟩, ⟨areaIndex (5,7,8),true,(165439/1000000)⟩, ⟨areaIndex (0,5,8),true,(179357/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(17939/125000)⟩, ⟨areaIndex (0,4,8),true,(40819/250000)⟩, ⟨areaIndex (2,4,7),true,(140423/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 58,[20, 48, 258, 1, 30, 265, 40],⟨areaIndex (2,8,9),true,(133607/500000)⟩⟩, .regular ⟨.polynomial 80,[22, 266, 276, 35, 12, 7, 23],⟨areaIndex (4,5,7),true,(42181/200000)⟩⟩,
   .regular ⟨.polynomial 23,[5, 260, 267, 34, 46, 18, 41],⟨areaIndex (1,3,8),true,(106629/500000)⟩⟩, .regular ⟨.polynomial 24,[4, 261, 268, 33, 49, 19, 42],⟨areaIndex (2,3,8),true,(109571/500000)⟩⟩,
   .regular ⟨.polynomial 60,[27, 262, 274, 3, 25, 268, 206],⟨areaIndex (4,8,9),true,(58059/500000)⟩⟩, .regular ⟨.polynomial 26,[48, 71, 8],⟨areaIndex (0,1,3),true,(362839/500000)⟩⟩,
   .regular ⟨.polynomial 26,[262, 49, 9],⟨areaIndex (0,3,7),false,(235953/500000)⟩⟩, .regular ⟨.polynomial 69,[263, 301, 4],⟨areaIndex (0,1,8),false,(574221/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[51, 17, 52],⟨areaIndex (0,1,8),true,(103751/250000)⟩⟩, .regular ⟨.polynomial 81,[11, 13, 20],⟨areaIndex (0,2,4),true,(115317/250000)⟩⟩,
   .regular ⟨.polynomial 82,[76, 55, 50],⟨areaIndex (0,3,5),false,(517929/1000000)⟩⟩, .regular ⟨.polynomial 29,[305, 20, 276],⟨areaIndex (0,3,7),true,(41189/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(41189/125000)⟩, ⟨areaIndex (0,3,5),false,(517929/1000000)⟩, ⟨areaIndex (0,2,4),true,(115317/250000)⟩,
   ⟨areaIndex (0,1,8),true,(103751/250000)⟩, ⟨areaIndex (0,1,8),false,(574221/1000000)⟩, ⟨areaIndex (0,3,7),false,(235953/500000)⟩,
   ⟨areaIndex (0,1,3),true,(362839/500000)⟩, ⟨areaIndex (4,8,9),true,(58059/500000)⟩, ⟨areaIndex (2,3,8),true,(109571/500000)⟩,
   ⟨areaIndex (1,3,8),true,(106629/500000)⟩, ⟨areaIndex (4,5,7),true,(42181/200000)⟩, ⟨areaIndex (2,8,9),true,(133607/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 83,[22, 302, 7],⟨areaIndex (0,4,9),true,(186197/500000)⟩⟩, .regular ⟨.polynomial 30,[21, 303, 271],⟨areaIndex (0,5,9),true,(365357/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[260, 14, 272],⟨areaIndex (1,5,8),false,(72071/125000)⟩⟩, .regular ⟨.polynomial 32,[11, 291, 49],⟨areaIndex (2,3,4),true,(446911/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[27, 291, 14],⟨areaIndex (2,4,5),true,(55541/125000)⟩⟩, .regular ⟨.polynomial 71,[293, 16, 12],⟨areaIndex (2,4,9),true,(119083/250000)⟩⟩,
   .regular ⟨.polynomial 33,[293, 64, 25],⟨areaIndex (2,5,8),true,(193161/500000)⟩⟩, .regular ⟨.polynomial 84,[0, 18, 277],⟨areaIndex (2,5,9),true,(93317/125000)⟩⟩,
   .regular ⟨.polynomial 34,[26, 285, 27],⟨areaIndex (3,5,7),true,(404339/1000000)⟩⟩, .regular ⟨.polynomial 72,[28, 279, 26],⟨areaIndex (5,7,9),true,(93699/250000)⟩⟩,
   .support 35 ⟨areaIndex (3,4,7), areaIndex (0,3,7), areaIndex (0,3,4), (1023/1000)⟩ [41, 15] ⟨areaIndex (0,3,4),true,(172799/1000000)⟩, .support 85 ⟨areaIndex (2,3,4), areaIndex (3,4,7), areaIndex (2,3,7), (1023/1000)⟩ [7, 64] ⟨areaIndex (2,3,7),true,(266107/1000000)⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(266107/1000000)⟩, ⟨areaIndex (0,3,4),true,(172799/1000000)⟩, ⟨areaIndex (5,7,9),true,(93699/250000)⟩,
   ⟨areaIndex (3,5,7),true,(404339/1000000)⟩, ⟨areaIndex (2,5,9),true,(93317/125000)⟩, ⟨areaIndex (2,5,8),true,(193161/500000)⟩,
   ⟨areaIndex (2,4,9),true,(119083/250000)⟩, ⟨areaIndex (2,4,5),true,(55541/125000)⟩, ⟨areaIndex (2,3,4),true,(446911/1000000)⟩,
   ⟨areaIndex (1,5,8),false,(72071/125000)⟩, ⟨areaIndex (0,5,9),true,(365357/1000000)⟩, ⟨areaIndex (0,4,9),true,(186197/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[8],⟨areaIndex (2,4,5),false,(553089/1000000)⟩⟩, .regular ⟨.polynomial 38,[8],⟨areaIndex (2,3,4),false,(69459/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,0,5, false⟩,[282, 23, 320, 17, 280, 15],⟨areaIndex (0,5,8),false,(23323/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,8), 7,0,5, false⟩,[19, 71, 36, 70, 281, 0],⟨areaIndex (0,5,7),false,(288691/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[281, 4, 16, 30, 320, 11, 298],⟨areaIndex (4,5,7),true,(44347/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,3), 8,0,5, false⟩,[22, 294, 38, 323, 18, 1],⟨areaIndex (0,5,8),false,(370683/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[43, 1, 42, 313, 66, 306, 11],⟨areaIndex (2,7,8),true,(67217/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,8,5), 7,0,5, false⟩,[16, 38, 75, 43, 285, 1],⟨areaIndex (0,5,7),false,(286311/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[234, 11, 307, 8, 335, 26, 333],⟨areaIndex (0,1,7),true,(9867/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,9, false⟩,[8, 4, 308, 44, 283, 20, 19],⟨areaIndex (0,7,9),false,(245731/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,9, false⟩,[9, 5, 309, 45, 16, 14],⟨areaIndex (2,7,9),true,(26963/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[10, 6, 310, 46, 10],⟨areaIndex (4,5,7),false,(159833/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(159833/500000)⟩, ⟨areaIndex (2,7,9),true,(26963/100000)⟩, ⟨areaIndex (0,7,9),false,(245731/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(9867/62500)⟩, ⟨areaIndex (0,5,7),false,(286311/1000000)⟩, ⟨areaIndex (2,7,8),true,(67217/500000)⟩,
   ⟨areaIndex (0,5,8),false,(370683/1000000)⟩, ⟨areaIndex (4,5,7),true,(44347/200000)⟩, ⟨areaIndex (0,5,7),false,(288691/1000000)⟩,
   ⟨areaIndex (0,5,8),false,(23323/62500)⟩, ⟨areaIndex (2,3,4),false,(69459/125000)⟩, ⟨areaIndex (2,4,5),false,(553089/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,5,9, false⟩,[11, 7, 311, 47, 276, 51],⟨areaIndex (5,7,9),false,(474073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,3, true⟩,[277, 15, 2, 312, 239, 315],⟨areaIndex (2,3,7),false,(202263/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,4, true⟩,[278, 16, 3, 313, 13, 20],⟨areaIndex (2,4,7),false,(50347/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,2,9, true⟩,[279, 17, 4, 314, 279],⟨areaIndex (2,7,9),false,(19691/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,0,7, true⟩,[3, 45, 298, 47, 8, 6],⟨areaIndex (0,7,8),false,(13499/62500)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,3,4, false⟩,[4, 46, 299, 48, 311, 60, 308],⟨areaIndex (3,4,8),true,(137681/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 307],⟨areaIndex (0,2,3),true,(183571/250000)⟩⟩, .regular ⟨.polynomial 73,[45, 52, 12],⟨areaIndex (0,2,8),true,(388001/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[40, 320, 2],⟨areaIndex (2,3,4),true,(449823/1000000)⟩⟩, .regular ⟨.polynomial 47,[19, 321, 3],⟨areaIndex (2,3,8),false,(324991/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[22, 321, 25],⟨areaIndex (2,3,5),true,(381723/500000)⟩⟩, .regular ⟨.polynomial 48,[58, 322, 18],⟨areaIndex (2,4,5),true,(227579/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(227579/500000)⟩, ⟨areaIndex (2,3,5),true,(381723/500000)⟩, ⟨areaIndex (2,3,8),false,(324991/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(449823/1000000)⟩, ⟨areaIndex (0,2,8),true,(388001/1000000)⟩, ⟨areaIndex (0,2,3),true,(183571/250000)⟩,
   ⟨areaIndex (3,4,8),true,(137681/1000000)⟩, ⟨areaIndex (0,7,8),false,(13499/62500)⟩, ⟨areaIndex (2,7,9),false,(19691/50000)⟩,
   ⟨areaIndex (2,4,7),false,(50347/250000)⟩, ⟨areaIndex (2,3,7),false,(202263/500000)⟩, ⟨areaIndex (5,7,9),false,(474073/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 50,[323, 17, 55],⟨areaIndex (2,5,8),true,(392873/1000000)⟩⟩, .regular ⟨.polynomial 87,[289, 0, 307],⟨areaIndex (2,8,9),false,(375743/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[8, 315, 312],⟨areaIndex (3,4,7),true,(323681/1000000)⟩⟩, .regular ⟨.polynomial 53,[339, 33, 337, 62, 11],⟨areaIndex (1,2,4),true,(29129/200000)⟩⟩,
   .regular ⟨.polynomial 88,[7, 327, 5, 63, 27],⟨areaIndex (2,3,7),true,(134733/500000)⟩⟩, .regular ⟨.polynomial 89,[341, 2, 336, 0, 14],⟨areaIndex (1,3,7),true,(34239/125000)⟩⟩,
   .regular ⟨.polynomial 76,[342, 33, 0, 329, 16],⟨areaIndex (1,5,7),true,(155929/1000000)⟩⟩, .regular ⟨.polynomial 90,[338, 34, 0, 4, 19],⟨areaIndex (1,3,7),true,(275521/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[12, 314, 346, 7, 6],⟨areaIndex (0,5,8),true,(193273/1000000)⟩⟩, .regular ⟨.polynomial 92,[351, 64, 0, 322, 16],⟨areaIndex (3,5,8),true,(19307/125000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 46, 341, 15, 346, 35, 314],⟨areaIndex (2,4,7),true,(37579/250000)⟩⟩, .regular ⟨.polynomial 13,[47, 335, 324, 49, 353, 0, 33],⟨areaIndex (0,7,8),true,(78753/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(78753/500000)⟩, ⟨areaIndex (2,4,7),true,(37579/250000)⟩, ⟨areaIndex (3,5,8),true,(19307/125000)⟩,
   ⟨areaIndex (0,5,8),true,(193273/1000000)⟩, ⟨areaIndex (1,3,7),true,(275521/1000000)⟩, ⟨areaIndex (1,5,7),true,(155929/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(34239/125000)⟩, ⟨areaIndex (2,3,7),true,(134733/500000)⟩, ⟨areaIndex (1,2,4),true,(29129/200000)⟩,
   ⟨areaIndex (3,4,7),true,(323681/1000000)⟩, ⟨areaIndex (2,8,9),false,(375743/1000000)⟩, ⟨areaIndex (2,5,8),true,(392873/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 80,[12, 325, 335, 18, 1, 2, 14],⟨areaIndex (4,5,7),true,(241087/1000000)⟩⟩, .regular ⟨.polynomial 80,[13, 326, 336, 19, 2, 3, 25],⟨areaIndex (2,3,8),true,(245103/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[356, 2, 327],⟨areaIndex (0,3,7),true,(171753/500000)⟩⟩, .regular ⟨.polynomial 93,[346, 8, 2],⟨areaIndex (1,4,5),true,(15313/31250)⟩⟩,
   .regular ⟨.polynomial 32,[2, 340, 22],⟨areaIndex (2,3,4),true,(59473/125000)⟩⟩, .regular ⟨.polynomial 61,[6, 340, 4],⟨areaIndex (2,4,5),true,(484403/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[1],⟨areaIndex (2,4,5),false,(65527/125000)⟩⟩, .regular ⟨.polynomial 38,[1],⟨areaIndex (2,3,4),false,(515597/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[324, 12, 5, 35, 360, 4, 338],⟨areaIndex (4,5,7),true,(24789/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,2,3, true⟩,[1, 27, 345, 7, 1],⟨areaIndex (2,3,8),false,(71229/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,8, true⟩,[3, 1, 345, 11, 0, 28, 12],⟨areaIndex (3,7,8),false,(83957/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(83957/1000000)⟩, ⟨areaIndex (2,3,8),false,(71229/250000)⟩, ⟨areaIndex (4,5,7),true,(24789/100000)⟩,
   ⟨areaIndex (2,3,4),false,(515597/1000000)⟩, ⟨areaIndex (2,4,5),false,(65527/125000)⟩, ⟨areaIndex (2,4,5),true,(484403/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(59473/125000)⟩, ⟨areaIndex (1,4,5),true,(15313/31250)⟩, ⟨areaIndex (0,3,7),true,(171753/500000)⟩,
   ⟨areaIndex (2,3,8),true,(245103/1000000)⟩, ⟨areaIndex (4,5,7),true,(241087/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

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
  have hb19 := replay_sound hs hx hr hb18 steps18_checked
  have hb20 := replay_sound hs hx hr hb19 steps19_checked
  have hb21 := replay_sound hs hx hr hb20 steps20_checked
  have hb22 := replay_sound hs hx hr hb21 steps21_checked
  have hb23 := replay_sound hs hx hr hb22 steps22_checked
  have hb24 := replay_sound hs hx hr hb23 steps23_checked
  have hb25 := replay_sound hs hx hr hb24 steps24_checked
  have hb26 := replay_sound hs hx hr hb25 steps25_checked
  exact false_of_endpoints (l := 336) (u := 0)
    (index := areaIndex (3,7,8)) (low := (93/1000))
    (high := (83957/1000000)) hb26
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABEF.RmmpmpmpppStage0
