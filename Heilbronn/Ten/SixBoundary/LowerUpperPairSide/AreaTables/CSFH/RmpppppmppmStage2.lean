module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmppm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage2

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((120773/1000000),(617213/1000000)), ((52887/500000),(589857/1000000)), ((178083/250000),(35031/40000)), ((586421/1000000),(907/1000)), ((178083/250000),(35031/40000)), ((586421/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((80329/200000),(673207/1000000)), ((265117/1000000),(308391/500000)), ((144711/1000000),(25203/50000)), ((466469/1000000),(446771/500000)), ((432547/500000),(1)), ((158361/1000000),(510031/1000000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) true,
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(380592629/500000000)⟩, ⟨areaIndex (2,8,9),false,(546547746307/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(162744850573/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(71917/250000)⟩, ⟨areaIndex (2,4,5),false,(35031/40000)⟩, ⟨areaIndex (2,3,9),false,(53839870963/250000000000)⟩,
   ⟨areaIndex (2,3,5),false,(233438281/250000000)⟩, ⟨areaIndex (2,3,4),false,(71917/250000)⟩, ⟨areaIndex (1,8,9),false,(158572477247/200000000000)⟩,
   ⟨areaIndex (1,5,9),false,(474087009497/500000000000)⟩, ⟨areaIndex (1,4,9),false,(399085434281/500000000000)⟩, ⟨areaIndex (1,4,5),false,(35031/40000)⟩,
   ⟨areaIndex (1,3,8),false,(155239002803/200000000000)⟩, ⟨areaIndex (1,3,5),false,(495081509/500000000)⟩, ⟨areaIndex (0,4,9),false,(53278241549/62500000000)⟩,
   ⟨areaIndex (0,4,5),false,(30800201037/40000000000)⟩, ⟨areaIndex (0,2,9),false,(67607978947/125000000000)⟩, ⟨areaIndex (0,2,4),false,(35031/40000)⟩,
   ⟨areaIndex (0,1,4),false,(383164653267/500000000000)⟩, ⟨areaIndex (0,1,3),false,(788145890459/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(87255149427/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,7),true,(279/1000)⟩, ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(279/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩,
   ⟨areaIndex (2,4,5),true,(178083/250000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(4969/40000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩,
   ⟨areaIndex (1,5,8),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(279/1000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(347/500)⟩,
   ⟨areaIndex (1,3,4),true,(75407687/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,4),true,(4899/40000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(5159951603/40000000000)⟩, ⟨areaIndex (0,2,4),true,(178083/250000)⟩,
   ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (380592629/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (546547746307/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (162744850573/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (71917/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (35031/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (53839870963/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (233438281/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (71917/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (158572477247/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (474087009497/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (399085434281/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (35031/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (155239002803/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (495081509/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (53278241549/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (30800201037/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (67607978947/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (35031/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (383164653267/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (788145890459/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (87255149427/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (178083/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (4969/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (75407687/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (4899/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (5159951603/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (178083/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,1,2,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨4,1,5,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 1 3 2 5 7 8

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 3 5 7

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 4 2 5 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 2 5 0 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 5 1 3 4 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 8 1 4 5 7

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 5 9 2 4 7 8

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 1 2 4 5

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 7 8 2 3 4 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,5,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,3,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,4,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (2,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,7,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,5,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,7,8)

def clause31 : Clause := [(relation31.index facts true).getD []]

def terms32 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation38 : Relation := .fan (0,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (1,5,9) 7

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .fan (2,3,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,4,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (2,5,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (2,8,9) 7

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .fan (3,5,9) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (4,5,7) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .six 1 7 2 4 5 9

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .six 4 8 2 3 5 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .six 5 9 2 3 7 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 2 3 4 5

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .affine (4,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .affine (0,4,5,8)

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .affine (1,4,7,9)

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .fan (0,4,5) 8

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def terms61 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation62 : Relation := .fan (2,3,5) 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .affine (2,3,5,8)

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause64 : Clause := [(relation64.index facts false).getD []]

def terms65 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause65 : Clause := [(terms65.index facts).getD []]

theorem clause65_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause65).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms65 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms65,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation66 : Relation := .fan (1,4,5) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .six 1 7 2 3 4 5

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (1,2,4,7)

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .affine (1,3,4,7)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,3,7,8)

def clause71 : Clause := [(relation71.index facts false).getD []]

def relation72 : Relation := .affine (1,5,7,9)

def clause72 : Clause := [(relation72.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   clause32_holds S hbox hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   clause65_holds S hs,
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 48, 26],⟨areaIndex (1,4,8),false,(27591/40000)⟩⟩, .regular ⟨.polynomial 1,[5, 40, 27],⟨areaIndex (2,4,8),false,(27591/40000)⟩⟩,
   .regular ⟨.polynomial 2,[70, 64, 69, 67, 20],⟨areaIndex (0,2,5),true,(24061/200000)⟩⟩, .regular ⟨.polynomial 3,[71, 54, 70, 60, 21],⟨areaIndex (1,2,5),true,(19817/200000)⟩⟩,
   .regular ⟨.polynomial 4,[72, 44, 69, 59, 20],⟨areaIndex (1,2,4),true,(69237/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 48, 60, 49, 7],⟨areaIndex (1,2,3),true,(113301/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 44, 49, 48, 12],⟨areaIndex (2,4,9),true,(3377/31250)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 57, 49, 18],⟨areaIndex (2,4,7),true,(59879/500000)⟩⟩,
   .regular ⟨.polynomial 8,[3, 33, 59, 1, 12],⟨areaIndex (1,4,9),true,(7041/50000)⟩⟩, .regular ⟨.polynomial 9,[58, 34, 0, 35, 20],⟨areaIndex (4,8,9),true,(126143/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[63, 31, 57, 39, 10],⟨areaIndex (1,5,8),true,(118879/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 32, 49, 40, 11],⟨areaIndex (2,5,8),true,(118879/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(118879/1000000)⟩, ⟨areaIndex (1,5,8),true,(118879/1000000)⟩, ⟨areaIndex (4,8,9),true,(126143/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(7041/50000)⟩, ⟨areaIndex (2,4,7),true,(59879/500000)⟩, ⟨areaIndex (2,4,9),true,(3377/31250)⟩,
   ⟨areaIndex (1,2,3),true,(113301/1000000)⟩, ⟨areaIndex (1,2,4),true,(69237/500000)⟩, ⟨areaIndex (1,2,5),true,(19817/200000)⟩,
   ⟨areaIndex (0,2,5),true,(24061/200000)⟩, ⟨areaIndex (2,4,8),false,(27591/40000)⟩, ⟨areaIndex (1,4,8),false,(27591/40000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[55, 2, 47, 43, 15],⟨areaIndex (3,8,9),true,(65489/500000)⟩⟩, .regular ⟨.polynomial 13,[36, 7, 50, 66, 1, 65, 25],⟨areaIndex (2,5,7),true,(11097/100000)⟩⟩,
   .regular ⟨.polynomial 14,[58, 64, 44, 9, 0, 68, 25],⟨areaIndex (2,3,7),true,(136921/1000000)⟩⟩, .regular ⟨.polynomial 15,[43, 10, 53, 69, 58, 66, 21],⟨areaIndex (1,4,9),true,(155559/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[39, 11, 53, 67, 4, 66, 15],⟨areaIndex (2,5,7),true,(128267/1000000)⟩⟩, .regular ⟨.polynomial 17,[81, 0, 50, 14, 80, 59, 23],⟨areaIndex (0,4,7),true,(100649/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[72, 1, 51, 14, 68, 62, 22],⟨areaIndex (1,3,7),true,(106307/1000000)⟩⟩, .regular ⟨.polynomial 19,[70, 56, 46, 75, 69, 7, 17],⟨areaIndex (1,5,7),true,(73607/500000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 41, 57, 45, 61, 42, 22],⟨areaIndex (4,7,8),true,(26707/250000)⟩⟩, .regular ⟨.polynomial 21,[16, 44, 72, 58, 17, 0, 25],⟨areaIndex (1,7,8),true,(12561/125000)⟩⟩,
   .regular ⟨.polynomial 22,[67, 42, 53, 59, 65, 1, 25],⟨areaIndex (3,7,8),true,(52381/500000)⟩⟩, .regular ⟨.polynomial 23,[89, 86, 4],⟨areaIndex (0,1,3),true,(292307/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(292307/1000000)⟩, ⟨areaIndex (3,7,8),true,(52381/500000)⟩, ⟨areaIndex (1,7,8),true,(12561/125000)⟩,
   ⟨areaIndex (4,7,8),true,(26707/250000)⟩, ⟨areaIndex (1,5,7),true,(73607/500000)⟩, ⟨areaIndex (1,3,7),true,(106307/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(100649/1000000)⟩, ⟨areaIndex (2,5,7),true,(128267/1000000)⟩, ⟨areaIndex (1,4,9),true,(155559/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(136921/1000000)⟩, ⟨areaIndex (2,5,7),true,(11097/100000)⟩, ⟨areaIndex (3,8,9),true,(65489/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[35, 13, 50],⟨areaIndex (1,4,8),false,(82987/125000)⟩⟩, .regular ⟨.polynomial 25,[75, 3, 4],⟨areaIndex (1,4,8),true,(75079/250000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 63, 3],⟨areaIndex (2,3,8),true,(334683/1000000)⟩⟩, .regular ⟨.polynomial 27,[19, 64, 6],⟨areaIndex (2,4,8),true,(159793/500000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 64, 50],⟨areaIndex (2,5,9),true,(314267/1000000)⟩⟩, .regular ⟨.polynomial 29,[58, 6, 52],⟨areaIndex (3,5,7),true,(145381/500000)⟩⟩,
   .regular ⟨.polynomial 30,[59, 17, 51],⟨areaIndex (3,5,9),true,(158489/500000)⟩⟩, .regular ⟨.polynomial 31,[57, 10, 54],⟨areaIndex (4,5,7),true,(73207/250000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(685733/1000000)⟩⟩, .support 33 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [5, 34] ⟨areaIndex (4,8,9),true,(37211/250000)⟩,
   .regular ⟨.polynomial 34,[28],⟨areaIndex (1,2,5),true,(113301/1000000)⟩⟩, .regular ⟨.polynomial 35,[97],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(113301/1000000)⟩, ⟨areaIndex (4,8,9),true,(37211/250000)⟩,
   ⟨areaIndex (4,5,9),false,(685733/1000000)⟩, ⟨areaIndex (4,5,7),true,(73207/250000)⟩, ⟨areaIndex (3,5,9),true,(158489/500000)⟩,
   ⟨areaIndex (3,5,7),true,(145381/500000)⟩, ⟨areaIndex (2,5,9),true,(314267/1000000)⟩, ⟨areaIndex (2,4,8),true,(159793/500000)⟩,
   ⟨areaIndex (2,3,8),true,(334683/1000000)⟩, ⟨areaIndex (1,4,8),true,(75079/250000)⟩, ⟨areaIndex (1,4,8),false,(82987/125000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[70],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[56, 18, 100, 103, 98, 11, 69],⟨areaIndex (4,7,8),true,(58731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[53, 64, 98, 99, 101, 71, 8],⟨areaIndex (3,7,8),true,(23377/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[53, 63, 97, 21, 107, 34, 94],⟨areaIndex (1,2,7),true,(97961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[51, 8, 20, 90, 34, 85, 84],⟨areaIndex (2,3,7),true,(88401/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[52, 9, 21, 91, 36, 83],⟨areaIndex (2,4,7),true,(15243/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[17, 4, 20, 92, 97, 35, 77],⟨areaIndex (2,7,9),true,(24267/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[51, 63, 89, 21, 97, 75, 74],⟨areaIndex (3,4,7),true,(99781/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 73, 32, 17, 112, 20, 111],⟨areaIndex (0,1,8),true,(59561/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 74, 33, 18, 8],⟨areaIndex (2,3,8),false,(695121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 75, 34, 19, 91, 50],⟨areaIndex (2,4,8),false,(654909/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[10, 76, 35, 20, 52, 49],⟨areaIndex (2,8,9),false,(105427/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(105427/200000)⟩, ⟨areaIndex (2,4,8),false,(654909/1000000)⟩, ⟨areaIndex (2,3,8),false,(695121/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(59561/500000)⟩, ⟨areaIndex (3,4,7),true,(99781/1000000)⟩, ⟨areaIndex (2,7,9),true,(24267/200000)⟩,
   ⟨areaIndex (2,4,7),true,(15243/125000)⟩, ⟨areaIndex (2,3,7),true,(88401/500000)⟩, ⟨areaIndex (1,2,7),true,(97961/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(23377/200000)⟩, ⟨areaIndex (4,7,8),true,(58731/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 9, 85, 7, 116, 24, 3],⟨areaIndex (0,1,7),true,(126309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[53, 17, 32, 7, 92, 80, 18],⟨areaIndex (3,7,9),true,(62093/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[54, 76, 38, 22, 93, 81, 19],⟨areaIndex (3,8,9),true,(174733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 13, 88, 9, 16, 102, 40],⟨areaIndex (1,5,7),true,(196801/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 72, 9, 89, 16, 112, 111],⟨areaIndex (0,5,7),true,(15863/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[20, 74, 19, 79, 64, 37],⟨areaIndex (1,4,8),false,(617131/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 75, 20, 80, 58, 47],⟨areaIndex (2,4,8),false,(155893/250000)⟩⟩, .regular ⟨.polynomial 37,[33, 78],⟨areaIndex (1,4,5),true,(350169/500000)⟩⟩,
   .regular ⟨.polynomial 38,[3, 114, 78],⟨areaIndex (0,5,9),true,(34463/100000)⟩⟩, .regular ⟨.polynomial 39,[5, 103, 79],⟨areaIndex (1,5,9),true,(382801/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 95, 19],⟨areaIndex (2,3,8),true,(386687/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 96, 21],⟨areaIndex (2,4,8),true,(166203/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(166203/500000)⟩, ⟨areaIndex (2,3,8),true,(386687/1000000)⟩, ⟨areaIndex (1,5,9),true,(382801/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(34463/100000)⟩, ⟨areaIndex (1,4,5),true,(350169/500000)⟩, ⟨areaIndex (2,4,8),false,(155893/250000)⟩,
   ⟨areaIndex (1,4,8),false,(617131/1000000)⟩, ⟨areaIndex (0,5,7),true,(15863/100000)⟩, ⟨areaIndex (1,5,7),true,(196801/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(174733/1000000)⟩, ⟨areaIndex (3,7,9),true,(62093/500000)⟩, ⟨areaIndex (0,1,7),true,(126309/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[43, 17, 82],⟨areaIndex (2,5,9),true,(171301/500000)⟩⟩, .regular ⟨.polynomial 43,[98, 18, 81],⟨areaIndex (2,8,9),true,(61467/200000)⟩⟩,
   .regular ⟨.polynomial 44,[91, 11, 83],⟨areaIndex (3,5,9),true,(360733/1000000)⟩⟩, .regular ⟨.polynomial 45,[89, 25, 86],⟨areaIndex (4,5,7),true,(151731/500000)⟩⟩,
   .regular ⟨.polynomial 46,[132, 106, 28, 59, 81],⟨areaIndex (1,2,5),true,(59879/500000)⟩⟩, .regular ⟨.polynomial 4,[133, 58, 130, 120, 81],⟨areaIndex (1,2,4),true,(17633/125000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 109, 121, 110, 68],⟨areaIndex (1,2,3),true,(58127/500000)⟩⟩, .regular ⟨.polynomial 6,[112, 6, 110, 109, 30],⟨areaIndex (2,4,9),true,(119963/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 4, 118, 110, 79],⟨areaIndex (2,4,7),true,(124523/1000000)⟩⟩, .regular ⟨.polynomial 47,[13, 90, 11, 95, 36],⟨areaIndex (1,5,8),true,(9181/62500)⟩⟩,
   .regular ⟨.polynomial 48,[112, 91, 9, 96, 37],⟨areaIndex (2,5,8),true,(143071/1000000)⟩⟩, .regular ⟨.polynomial 15,[8, 5, 10, 125, 114, 15, 34],⟨areaIndex (1,4,9),true,(184881/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(184881/1000000)⟩, ⟨areaIndex (2,5,8),true,(143071/1000000)⟩, ⟨areaIndex (1,5,8),true,(9181/62500)⟩,
   ⟨areaIndex (2,4,7),true,(124523/1000000)⟩, ⟨areaIndex (2,4,9),true,(119963/1000000)⟩, ⟨areaIndex (1,2,3),true,(58127/500000)⟩,
   ⟨areaIndex (1,2,4),true,(17633/125000)⟩, ⟨areaIndex (1,2,5),true,(59879/500000)⟩, ⟨areaIndex (4,5,7),true,(151731/500000)⟩,
   ⟨areaIndex (3,5,9),true,(360733/1000000)⟩, ⟨areaIndex (2,8,9),true,(61467/200000)⟩, ⟨areaIndex (2,5,9),true,(171301/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 16,[95, 6, 109, 16, 1, 122, 18],⟨areaIndex (2,5,7),true,(148357/1000000)⟩⟩, .regular ⟨.polynomial 49,[98, 33, 12, 123, 5, 21, 77],⟨areaIndex (1,7,9),true,(102379/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[138, 1, 30, 38, 137, 116, 37],⟨areaIndex (0,4,7),true,(124833/1000000)⟩⟩, .regular ⟨.polynomial 18,[129, 2, 31, 10, 125, 119, 79],⟨areaIndex (1,3,7),true,(112889/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 16, 15, 108, 119, 102, 39],⟨areaIndex (4,8,9),true,(176869/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 98, 114, 14, 18, 99, 79],⟨areaIndex (3,7,8),true,(26407/200000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 101, 22, 115, 13, 40, 82],⟨areaIndex (1,7,8),true,(26353/250000)⟩⟩, .regular ⟨.polynomial 52,[124, 101, 113, 36, 121, 29, 42],⟨areaIndex (4,7,9),true,(12271/100000)⟩⟩,
   .regular ⟨.polynomial 25,[130, 1, 42],⟨areaIndex (1,4,8),true,(157937/500000)⟩⟩, .regular ⟨.polynomial 26,[40, 118, 3],⟨areaIndex (2,3,8),true,(401837/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[13, 119, 44],⟨areaIndex (2,4,8),true,(66997/200000)⟩⟩, .regular ⟨.polynomial 28,[10, 40, 105],⟨areaIndex (2,5,9),true,(90673/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(90673/250000)⟩, ⟨areaIndex (2,4,8),true,(66997/200000)⟩, ⟨areaIndex (2,3,8),true,(401837/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(157937/500000)⟩, ⟨areaIndex (4,7,9),true,(12271/100000)⟩, ⟨areaIndex (1,7,8),true,(26353/250000)⟩,
   ⟨areaIndex (3,7,8),true,(26407/200000)⟩, ⟨areaIndex (4,8,9),true,(176869/1000000)⟩, ⟨areaIndex (1,3,7),true,(112889/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(124833/1000000)⟩, ⟨areaIndex (1,7,9),true,(102379/1000000)⟩, ⟨areaIndex (2,5,7),true,(148357/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[110, 7, 105],⟨areaIndex (4,5,9),true,(362869/1000000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(637131/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[2],⟨areaIndex (4,5,9),false,(159327/250000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [25, 32] ⟨areaIndex (2,4,9),true,(59999/500000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[107, 12, 151, 39, 149, 7, 120],⟨areaIndex (4,7,8),true,(59649/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[103, 9, 147, 14, 157, 23, 144],⟨areaIndex (1,2,7),true,(98243/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[101, 26, 38, 140, 23, 135, 134],⟨areaIndex (2,3,7),true,(179397/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[37, 2, 12, 141, 146, 3, 29],⟨areaIndex (2,7,9),true,(129911/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[55, 121, 21, 10, 97, 6],⟨areaIndex (2,8,9),false,(63159/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[56, 122, 22, 11, 96, 124, 6],⟨areaIndex (4,8,9),false,(243129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[98, 30, 21, 25, 137, 125, 31],⟨areaIndex (3,7,9),true,(131067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[99, 121, 24, 12, 138, 126, 32],⟨areaIndex (3,8,9),true,(12213/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(12213/62500)⟩, ⟨areaIndex (3,7,9),true,(131067/1000000)⟩, ⟨areaIndex (4,8,9),false,(243129/500000)⟩,
   ⟨areaIndex (2,8,9),false,(63159/125000)⟩, ⟨areaIndex (2,7,9),true,(129911/1000000)⟩, ⟨areaIndex (2,3,7),true,(179397/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98243/1000000)⟩, ⟨areaIndex (4,7,8),true,(59649/500000)⟩, ⟨areaIndex (2,4,9),true,(59999/500000)⟩,
   ⟨areaIndex (4,5,9),false,(159327/250000)⟩, ⟨areaIndex (2,5,9),false,(637131/1000000)⟩, ⟨areaIndex (4,5,9),true,(362869/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[41, 7, 133, 27, 31, 40, 26],⟨areaIndex (1,5,7),true,(42353/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 117, 5, 134, 61, 157, 40],⟨areaIndex (0,5,7),true,(173549/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[5, 118, 6, 135, 153, 106],⟨areaIndex (1,7,9),false,(241939/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[6, 119, 7, 136, 102, 5],⟨areaIndex (4,7,9),false,(180103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 121, 23, 126, 111, 28],⟨areaIndex (1,4,8),false,(593199/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[14, 122, 24, 127, 111, 110],⟨areaIndex (1,8,9),false,(393961/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 123, 25, 128, 106, 14],⟨areaIndex (2,4,8),false,(602667/1000000)⟩⟩, .regular ⟨.polynomial 37,[24, 126],⟨areaIndex (1,4,5),true,(352631/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 162, 126],⟨areaIndex (0,5,9),true,(359549/1000000)⟩⟩, .regular ⟨.polynomial 39,[8, 31, 127],⟨areaIndex (1,5,9),true,(50893/125000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 143, 28],⟨areaIndex (2,3,8),true,(25277/62500)⟩⟩, .regular ⟨.polynomial 41,[38, 144, 18],⟨areaIndex (2,4,8),true,(336821/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(336821/1000000)⟩, ⟨areaIndex (2,3,8),true,(25277/62500)⟩, ⟨areaIndex (1,5,9),true,(50893/125000)⟩,
   ⟨areaIndex (0,5,9),true,(359549/1000000)⟩, ⟨areaIndex (1,4,5),true,(352631/500000)⟩, ⟨areaIndex (2,4,8),false,(602667/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(393961/500000)⟩, ⟨areaIndex (1,4,8),false,(593199/1000000)⟩, ⟨areaIndex (4,7,9),false,(180103/500000)⟩,
   ⟨areaIndex (1,7,9),false,(241939/500000)⟩, ⟨areaIndex (0,5,7),true,(173549/1000000)⟩, ⟨areaIndex (1,5,7),true,(42353/200000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[35, 16, 130],⟨areaIndex (2,5,9),true,(92817/250000)⟩⟩, .regular ⟨.polynomial 43,[146, 17, 129],⟨areaIndex (2,8,9),true,(315911/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[139, 14, 131],⟨areaIndex (3,5,9),true,(11919/31250)⟩⟩, .regular ⟨.polynomial 45,[137, 22, 134],⟨areaIndex (4,5,7),true,(152649/500000)⟩⟩,
   .regular ⟨.polynomial 46,[180, 154, 76, 46, 129],⟨areaIndex (1,2,5),true,(120583/1000000)⟩⟩, .regular ⟨.polynomial 4,[181, 25, 178, 168, 129],⟨areaIndex (1,2,4),true,(35779/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 157, 169, 158, 28],⟨areaIndex (1,2,3),true,(59451/500000)⟩⟩, .regular ⟨.polynomial 6,[160, 6, 158, 157, 78],⟨areaIndex (2,4,9),true,(123889/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[181, 148, 177, 161, 13],⟨areaIndex (0,3,4),true,(32273/250000)⟩⟩, .regular ⟨.polynomial 7,[3, 5, 167, 159, 128],⟨areaIndex (2,4,7),true,(62767/500000)⟩⟩,
   .regular ⟨.polynomial 56,[180, 139, 13, 144, 31],⟨areaIndex (0,5,8),true,(93181/1000000)⟩⟩, .regular ⟨.polynomial 47,[15, 140, 13, 145, 32],⟨areaIndex (1,5,8),true,(162329/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(162329/1000000)⟩, ⟨areaIndex (0,5,8),true,(93181/1000000)⟩, ⟨areaIndex (2,4,7),true,(62767/500000)⟩,
   ⟨areaIndex (0,3,4),true,(32273/250000)⟩, ⟨areaIndex (2,4,9),true,(123889/1000000)⟩, ⟨areaIndex (1,2,3),true,(59451/500000)⟩,
   ⟨areaIndex (1,2,4),true,(35779/250000)⟩, ⟨areaIndex (1,2,5),true,(120583/1000000)⟩, ⟨areaIndex (4,5,7),true,(152649/500000)⟩,
   ⟨areaIndex (3,5,9),true,(11919/31250)⟩, ⟨areaIndex (2,8,9),true,(315911/1000000)⟩, ⟨areaIndex (2,5,9),true,(92817/250000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 48,[162, 141, 11, 146, 33],⟨areaIndex (2,5,8),true,(253/1600)⟩⟩, .regular ⟨.polynomial 15,[10, 7, 12, 175, 164, 17, 84],⟨areaIndex (1,4,9),true,(194231/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[145, 8, 159, 18, 1, 172, 21],⟨areaIndex (2,5,7),true,(39449/250000)⟩⟩, .regular ⟨.polynomial 49,[38, 33, 14, 173, 7, 26, 127],⟨areaIndex (1,7,9),true,(13761/125000)⟩⟩,
   .regular ⟨.polynomial 17,[7, 1, 80, 88, 187, 166, 87],⟨areaIndex (0,4,7),true,(126191/1000000)⟩⟩, .regular ⟨.polynomial 50,[14, 17, 16, 157, 168, 151, 88],⟨areaIndex (4,8,9),true,(94621/500000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 147, 163, 15, 19, 148, 40],⟨areaIndex (3,7,8),true,(35223/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 148, 164, 42, 19, 149, 41],⟨areaIndex (4,7,8),true,(24091/200000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 151, 24, 165, 15, 0, 132],⟨areaIndex (1,7,8),true,(4267/40000)⟩⟩, .regular ⟨.polynomial 52,[174, 151, 163, 37, 171, 34, 92],⟨areaIndex (4,7,9),true,(64497/500000)⟩⟩,
   .regular ⟨.polynomial 57,[191, 11, 156],⟨areaIndex (0,4,5),true,(279181/1000000)⟩⟩, .regular ⟨.polynomial 58,[181, 32, 31],⟨areaIndex (1,4,9),false,(187771/250000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(187771/250000)⟩, ⟨areaIndex (0,4,5),true,(279181/1000000)⟩, ⟨areaIndex (4,7,9),true,(64497/500000)⟩,
   ⟨areaIndex (1,7,8),true,(4267/40000)⟩, ⟨areaIndex (4,7,8),true,(24091/200000)⟩, ⟨areaIndex (3,7,8),true,(35223/250000)⟩,
   ⟨areaIndex (4,8,9),true,(94621/500000)⟩, ⟨areaIndex (0,4,7),true,(126191/1000000)⟩, ⟨areaIndex (1,7,9),true,(13761/125000)⟩,
   ⟨areaIndex (2,5,7),true,(39449/250000)⟩, ⟨areaIndex (1,4,9),true,(194231/1000000)⟩, ⟨areaIndex (2,5,8),true,(253/1600)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 26,[41, 169, 5],⟨areaIndex (2,3,8),true,(413289/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 170, 5],⟨areaIndex (2,4,8),true,(338989/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 42, 156],⟨areaIndex (2,5,9),true,(380707/1000000)⟩⟩, .regular ⟨.polynomial 31,[161, 7, 158],⟨areaIndex (4,5,7),true,(61291/200000)⟩⟩,
   .regular ⟨.polynomial 53,[162, 10, 157],⟨areaIndex (4,5,9),true,(187621/500000)⟩⟩, .regular ⟨.polynomial 32,[0],⟨areaIndex (2,5,9),false,(312379/500000)⟩⟩,
   .regular ⟨.polynomial 32,[3],⟨areaIndex (4,5,9),false,(619293/1000000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 36] ⟨areaIndex (2,4,9),true,(64901/500000)⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(279181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[155, 11, 199, 16, 209, 27, 196],⟨areaIndex (1,2,7),true,(98467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[153, 6, 45, 192, 27, 187, 186],⟨areaIndex (2,3,7),true,(181259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[154, 7, 46, 193, 29, 185],⟨areaIndex (2,4,7),true,(125723/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(125723/1000000)⟩, ⟨areaIndex (2,3,7),true,(181259/1000000)⟩, ⟨areaIndex (1,2,7),true,(98467/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(279181/1000000)⟩, ⟨areaIndex (2,4,9),true,(64901/500000)⟩, ⟨areaIndex (4,5,9),false,(619293/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(312379/500000)⟩, ⟨areaIndex (4,5,9),true,(187621/500000)⟩, ⟨areaIndex (4,5,7),true,(61291/200000)⟩,
   ⟨areaIndex (2,5,9),true,(380707/1000000)⟩, ⟨areaIndex (2,4,8),true,(338989/1000000)⟩, ⟨areaIndex (2,3,8),true,(413289/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[43, 16, 15, 194, 199, 4, 34],⟨areaIndex (2,7,9),true,(26913/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 165, 21, 16, 199, 177, 176],⟨areaIndex (3,4,7),true,(6239/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[109, 175, 25, 13, 151, 8],⟨areaIndex (2,8,9),false,(19573/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[151, 11, 24, 3, 190, 178, 36],⟨areaIndex (3,7,9),true,(67201/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[152, 174, 27, 14, 191, 179, 37],⟨areaIndex (3,8,9),true,(102317/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 21, 186, 5, 36, 45, 29],⟨areaIndex (1,5,7),true,(43903/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 170, 5, 187, 9, 31, 45],⟨areaIndex (0,5,7),true,(179157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 172, 25, 177, 20, 46],⟨areaIndex (0,5,8),true,(47959/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 173, 26, 178, 163, 30],⟨areaIndex (1,4,8),false,(23343/40000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[14, 174, 27, 179, 21, 162],⟨areaIndex (1,8,9),false,(776189/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 175, 28, 180, 158, 14],⟨areaIndex (2,4,8),false,(593251/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 176, 29, 181, 158, 17],⟨areaIndex (2,8,9),false,(480317/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(480317/1000000)⟩, ⟨areaIndex (2,4,8),false,(593251/1000000)⟩, ⟨areaIndex (1,8,9),false,(776189/1000000)⟩,
   ⟨areaIndex (1,4,8),false,(23343/40000)⟩, ⟨areaIndex (0,5,8),true,(47959/500000)⟩, ⟨areaIndex (0,5,7),true,(179157/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(43903/200000)⟩, ⟨areaIndex (3,8,9),true,(102317/500000)⟩, ⟨areaIndex (3,7,9),true,(67201/500000)⟩,
   ⟨areaIndex (2,8,9),false,(19573/40000)⟩, ⟨areaIndex (3,4,7),true,(6239/62500)⟩, ⟨areaIndex (2,7,9),true,(26913/200000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 37,[27, 179],⟨areaIndex (1,4,5),true,(28261/40000)⟩⟩, .regular ⟨.polynomial 59,[218, 5, 183],⟨areaIndex (0,4,5),true,(140959/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 216, 180],⟨areaIndex (0,5,9),true,(365157/1000000)⟩⟩, .regular ⟨.polynomial 39,[9, 35, 181],⟨areaIndex (1,5,9),true,(422603/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 197, 33],⟨areaIndex (2,3,8),true,(415151/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 198, 33],⟨areaIndex (2,4,8),true,(169589/500000)⟩⟩,
   .regular ⟨.polynomial 42,[39, 17, 184],⟨areaIndex (2,5,9),true,(385361/1000000)⟩⟩, .regular ⟨.polynomial 43,[200, 18, 183],⟨areaIndex (2,8,9),true,(64113/200000)⟩⟩,
   .regular ⟨.polynomial 44,[193, 15, 185],⟨areaIndex (3,5,9),true,(195317/500000)⟩⟩, .regular ⟨.polynomial 46,[233, 207, 24, 51, 182],⟨areaIndex (1,2,5),true,(60633/500000)⟩⟩,
   .regular ⟨.polynomial 4,[234, 26, 231, 221, 182],⟨areaIndex (1,2,4),true,(72401/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 210, 222, 211, 29],⟨areaIndex (1,2,3),true,(60679/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(60679/500000)⟩, ⟨areaIndex (1,2,4),true,(72401/500000)⟩, ⟨areaIndex (1,2,5),true,(60633/500000)⟩,
   ⟨areaIndex (3,5,9),true,(195317/500000)⟩, ⟨areaIndex (2,8,9),true,(64113/200000)⟩, ⟨areaIndex (2,5,9),true,(385361/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(169589/500000)⟩, ⟨areaIndex (2,3,8),true,(415151/1000000)⟩, ⟨areaIndex (1,5,9),true,(422603/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(365157/1000000)⟩, ⟨areaIndex (0,4,5),true,(140959/500000)⟩, ⟨areaIndex (1,4,5),true,(28261/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 55,[233, 200, 229, 213, 13],⟨areaIndex (0,3,4),true,(131141/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 33, 219, 211, 180],⟨areaIndex (2,4,7),true,(126313/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[212, 201, 30, 204, 31],⟨areaIndex (2,3,4),true,(1976/15625)⟩⟩, .regular ⟨.polynomial 56,[13, 192, 12, 197, 32],⟨areaIndex (0,5,8),true,(24293/250000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 193, 12, 198, 33],⟨areaIndex (1,5,8),true,(84781/500000)⟩⟩, .regular ⟨.polynomial 48,[215, 194, 10, 199, 34],⟨areaIndex (2,5,8),true,(164841/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[9, 7, 11, 228, 217, 17, 137],⟨areaIndex (1,4,9),true,(99443/500000)⟩⟩, .regular ⟨.polynomial 16,[198, 8, 212, 18, 1, 225, 22],⟨areaIndex (2,5,7),true,(161939/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 34, 13, 226, 36, 26, 180],⟨areaIndex (1,7,9),true,(115647/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 1, 31, 36, 240, 219, 140],⟨areaIndex (0,4,7),true,(6359/50000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 16, 15, 210, 221, 204, 141],⟨areaIndex (4,8,9),true,(195129/1000000)⟩⟩, .regular ⟨.polynomial 51,[36, 200, 216, 14, 18, 201, 41],⟨areaIndex (3,7,8),true,(146929/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(146929/1000000)⟩, ⟨areaIndex (4,8,9),true,(195129/1000000)⟩, ⟨areaIndex (0,4,7),true,(6359/50000)⟩,
   ⟨areaIndex (1,7,9),true,(115647/1000000)⟩, ⟨areaIndex (2,5,7),true,(161939/1000000)⟩, ⟨areaIndex (1,4,9),true,(99443/500000)⟩,
   ⟨areaIndex (2,5,8),true,(164841/1000000)⟩, ⟨areaIndex (1,5,8),true,(84781/500000)⟩, ⟨areaIndex (0,5,8),true,(24293/250000)⟩,
   ⟨areaIndex (2,3,4),true,(1976/15625)⟩, ⟨areaIndex (2,4,7),true,(126313/1000000)⟩, ⟨areaIndex (0,3,4),true,(131141/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 20,[10, 201, 217, 43, 18, 202, 42],⟨areaIndex (4,7,8),true,(125149/1000000)⟩⟩, .regular ⟨.polynomial 21,[14, 204, 24, 218, 15, 0, 185],⟨areaIndex (1,7,8),true,(26933/250000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 204, 216, 37, 224, 34, 145],⟨areaIndex (4,7,9),true,(827/6250)⟩⟩, .regular ⟨.polynomial 57,[244, 11, 209],⟨areaIndex (0,4,5),true,(70793/250000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 221, 3],⟨areaIndex (2,4,8),true,(172231/500000)⟩⟩, .regular ⟨.polynomial 28,[9, 40, 207],⟨areaIndex (2,5,9),true,(6086/15625)⟩⟩,
   .regular ⟨.polynomial 31,[212, 5, 209],⟨areaIndex (4,5,7),true,(311149/1000000)⟩⟩, .regular ⟨.polynomial 53,[213, 8, 208],⟨areaIndex (4,5,9),true,(381129/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[48],⟨areaIndex (2,4,5),false,(435099/500000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(618871/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(9539/15625)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 36] ⟨areaIndex (2,4,9),true,(26933/200000)⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(26933/200000)⟩, ⟨areaIndex (4,5,9),false,(9539/15625)⟩, ⟨areaIndex (2,5,9),false,(618871/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(435099/500000)⟩, ⟨areaIndex (4,5,9),true,(381129/1000000)⟩, ⟨areaIndex (4,5,7),true,(311149/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(6086/15625)⟩, ⟨areaIndex (2,4,8),true,(172231/500000)⟩, ⟨areaIndex (0,4,5),true,(70793/250000)⟩,
   ⟨areaIndex (4,7,9),true,(827/6250)⟩, ⟨areaIndex (1,7,8),true,(26933/250000)⟩, ⟨areaIndex (4,7,8),true,(125149/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 34,[24],⟨areaIndex (1,2,5),true,(60679/500000)⟩⟩, .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(70793/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[208, 11, 252, 16, 262, 27, 249],⟨areaIndex (1,2,7),true,(98651/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[206, 8, 45, 245, 27, 24, 239],⟨areaIndex (2,3,7),true,(183447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[207, 9, 46, 246, 29, 238],⟨areaIndex (2,4,7),true,(127089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[44, 16, 15, 247, 252, 5, 33],⟨areaIndex (2,7,9),true,(34239/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[44, 218, 21, 16, 252, 230, 229],⟨areaIndex (3,4,7),true,(99927/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 12, 23, 2, 242, 230, 34],⟨areaIndex (3,7,9),true,(34117/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 226, 26, 15, 243, 231, 35],⟨areaIndex (3,8,9),true,(3294/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 20, 238, 4, 8, 44, 28],⟨areaIndex (1,5,7),true,(223417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 222, 4, 239, 8, 30, 43],⟨areaIndex (0,5,7),true,(185073/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 224, 24, 229, 19, 44],⟨areaIndex (0,5,8),true,(98763/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(98763/1000000)⟩, ⟨areaIndex (0,5,7),true,(185073/1000000)⟩, ⟨areaIndex (1,5,7),true,(223417/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(3294/15625)⟩, ⟨areaIndex (3,7,9),true,(34117/250000)⟩, ⟨areaIndex (3,4,7),true,(99927/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(34239/250000)⟩, ⟨areaIndex (2,4,7),true,(127089/1000000)⟩, ⟨areaIndex (2,3,7),true,(183447/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98651/1000000)⟩, ⟨areaIndex (0,2,5),true,(70793/250000)⟩, ⟨areaIndex (1,2,5),true,(60679/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 225, 25, 230, 215, 29],⟨areaIndex (1,4,8),false,(18083/31250)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 226, 26, 231, 16, 13],⟨areaIndex (2,4,8),false,(584561/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 227, 27, 232, 209, 16],⟨areaIndex (2,8,9),false,(237071/500000)⟩⟩, .regular ⟨.polynomial 37,[25, 230],⟨areaIndex (1,4,5),true,(353791/500000)⟩⟩,
   .regular ⟨.polynomial 59,[269, 4, 234],⟨areaIndex (0,4,5),true,(284763/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 267, 231],⟨areaIndex (0,5,9),true,(371073/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 33, 232],⟨areaIndex (1,5,9),true,(6751/15625)⟩⟩, .regular ⟨.polynomial 40,[15, 248, 31],⟨areaIndex (2,3,8),true,(26461/62500)⟩⟩,
   .regular ⟨.polynomial 41,[15, 249, 31],⟨areaIndex (2,4,8),true,(172619/500000)⟩⟩, .regular ⟨.polynomial 42,[37, 15, 235],⟨areaIndex (2,5,9),true,(78379/200000)⟩⟩,
   .regular ⟨.polynomial 43,[251, 16, 234],⟨areaIndex (2,8,9),true,(80739/250000)⟩⟩, .regular ⟨.polynomial 44,[244, 14, 236],⟨areaIndex (3,5,9),true,(24801/62500)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(24801/62500)⟩, ⟨areaIndex (2,8,9),true,(80739/250000)⟩, ⟨areaIndex (2,5,9),true,(78379/200000)⟩,
   ⟨areaIndex (2,4,8),true,(172619/500000)⟩, ⟨areaIndex (2,3,8),true,(26461/62500)⟩, ⟨areaIndex (1,5,9),true,(6751/15625)⟩,
   ⟨areaIndex (0,5,9),true,(371073/1000000)⟩, ⟨areaIndex (0,4,5),true,(284763/1000000)⟩, ⟨areaIndex (1,4,5),true,(353791/500000)⟩,
   ⟨areaIndex (2,8,9),false,(237071/500000)⟩, ⟨areaIndex (2,4,8),false,(584561/1000000)⟩, ⟨areaIndex (1,4,8),false,(18083/31250)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 46,[284, 258, 22, 49, 233],⟨areaIndex (1,2,5),true,(122463/1000000)⟩⟩, .regular ⟨.polynomial 4,[285, 25, 282, 272, 233],⟨areaIndex (1,2,4),true,(72819/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 261, 273, 262, 28],⟨areaIndex (1,2,3),true,(30673/250000)⟩⟩, .regular ⟨.polynomial 55,[284, 251, 280, 48, 13],⟨areaIndex (0,3,4),true,(133447/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 33, 270, 262, 231],⟨areaIndex (2,4,7),true,(63693/500000)⟩⟩, .regular ⟨.polynomial 60,[263, 252, 29, 255, 30],⟨areaIndex (2,3,4),true,(129027/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 243, 12, 248, 31],⟨areaIndex (0,5,8),true,(49953/500000)⟩⟩, .regular ⟨.polynomial 47,[15, 244, 12, 249, 32],⟨areaIndex (1,5,8),true,(21701/125000)⟩⟩,
   .regular ⟨.polynomial 48,[266, 245, 10, 250, 33],⟨areaIndex (2,5,8),true,(42053/250000)⟩⟩, .regular ⟨.polynomial 15,[9, 7, 11, 279, 268, 17, 188],⟨areaIndex (1,4,9),true,(201433/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[249, 8, 263, 18, 1, 276, 21],⟨areaIndex (2,5,7),true,(164161/1000000)⟩⟩, .regular ⟨.polynomial 49,[39, 32, 13, 277, 35, 25, 38],⟨areaIndex (1,7,9),true,(7479/62500)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(7479/62500)⟩, ⟨areaIndex (2,5,7),true,(164161/1000000)⟩, ⟨areaIndex (1,4,9),true,(201433/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(42053/250000)⟩, ⟨areaIndex (1,5,8),true,(21701/125000)⟩, ⟨areaIndex (0,5,8),true,(49953/500000)⟩,
   ⟨areaIndex (2,3,4),true,(129027/1000000)⟩, ⟨areaIndex (2,4,7),true,(63693/500000)⟩, ⟨areaIndex (0,3,4),true,(133447/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30673/250000)⟩, ⟨areaIndex (1,2,4),true,(72819/500000)⟩, ⟨areaIndex (1,2,5),true,(122463/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 17,[8, 1, 29, 34, 291, 270, 191],⟨areaIndex (0,4,7),true,(12839/100000)⟩⟩, .regular ⟨.polynomial 50,[13, 16, 15, 261, 272, 255, 192],⟨areaIndex (4,8,9),true,(100381/500000)⟩⟩,
   .regular ⟨.polynomial 51,[34, 251, 267, 14, 18, 252, 40],⟨areaIndex (3,7,8),true,(7541/50000)⟩⟩, .regular ⟨.polynomial 20,[10, 252, 268, 43, 18, 253, 41],⟨areaIndex (4,7,8),true,(16037/125000)⟩⟩,
   .regular ⟨.polynomial 21,[14, 255, 24, 269, 15, 0, 43],⟨areaIndex (1,7,8),true,(2731/25000)⟩⟩, .regular ⟨.polynomial 52,[11, 255, 267, 35, 275, 33, 196],⟨areaIndex (4,7,9),true,(2689/20000)⟩⟩,
   .regular ⟨.polynomial 57,[295, 11, 260],⟨areaIndex (0,4,5),true,(142953/500000)⟩⟩, .regular ⟨.polynomial 27,[14, 272, 3],⟨areaIndex (2,4,8),true,(174341/500000)⟩⟩,
   .regular ⟨.polynomial 28,[9, 38, 258],⟨areaIndex (2,5,9),true,(394117/1000000)⟩⟩, .regular ⟨.polynomial 31,[263, 5, 260],⟨areaIndex (4,5,7),true,(39287/125000)⟩⟩,
   .regular ⟨.polynomial 53,[264, 8, 259],⟨areaIndex (4,5,9),true,(193381/500000)⟩⟩, .regular ⟨.polynomial 61,[47],⟨areaIndex (2,4,5),false,(173067/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(173067/200000)⟩, ⟨areaIndex (4,5,9),true,(193381/500000)⟩, ⟨areaIndex (4,5,7),true,(39287/125000)⟩,
   ⟨areaIndex (2,5,9),true,(394117/1000000)⟩, ⟨areaIndex (2,4,8),true,(174341/500000)⟩, ⟨areaIndex (0,4,5),true,(142953/500000)⟩,
   ⟨areaIndex (4,7,9),true,(2689/20000)⟩, ⟨areaIndex (1,7,8),true,(2731/25000)⟩, ⟨areaIndex (4,7,8),true,(16037/125000)⟩,
   ⟨areaIndex (3,7,8),true,(7541/50000)⟩, ⟨areaIndex (4,8,9),true,(100381/500000)⟩, ⟨areaIndex (0,4,7),true,(12839/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(306619/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(605883/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 36] ⟨areaIndex (2,4,9),true,(138413/1000000)⟩, .regular ⟨.polynomial 34,[24],⟨areaIndex (1,2,5),true,(30673/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (0,2,5),true,(142953/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[259, 11, 303, 16, 313, 27, 300],⟨areaIndex (1,2,7),true,(49371/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[257, 8, 44, 296, 27, 24, 290],⟨areaIndex (2,3,7),true,(11561/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[258, 9, 45, 297, 29, 289],⟨areaIndex (2,4,7),true,(127909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[43, 16, 15, 298, 303, 5, 33],⟨areaIndex (2,7,9),true,(138531/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 11, 22, 1, 292, 280, 33],⟨areaIndex (3,7,9),true,(34477/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 276, 25, 14, 293, 281, 34],⟨areaIndex (3,8,9),true,(10771/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[45, 19, 288, 3, 7, 43, 27],⟨areaIndex (1,5,7),true,(45377/200000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(45377/200000)⟩, ⟨areaIndex (3,8,9),true,(10771/50000)⟩, ⟨areaIndex (3,7,9),true,(34477/250000)⟩,
   ⟨areaIndex (2,7,9),true,(138531/1000000)⟩, ⟨areaIndex (2,4,7),true,(127909/1000000)⟩, ⟨areaIndex (2,3,7),true,(11561/62500)⟩,
   ⟨areaIndex (1,2,7),true,(49371/500000)⟩, ⟨areaIndex (0,2,5),true,(142953/500000)⟩, ⟨areaIndex (1,2,5),true,(30673/250000)⟩,
   ⟨areaIndex (2,4,9),true,(138413/1000000)⟩, ⟨areaIndex (4,5,9),false,(605883/1000000)⟩, ⟨areaIndex (2,5,9),false,(306619/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[45, 272, 3, 289, 7, 29, 42],⟨areaIndex (0,5,7),true,(23697/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[46, 273, 4, 290, 31, 285, 284],⟨areaIndex (3,4,7),true,(50033/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 275, 24, 280, 19, 44],⟨areaIndex (0,5,8),true,(50421/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 276, 25, 281, 266, 29],⟨areaIndex (1,4,8),false,(288001/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 277, 26, 282, 16, 13],⟨areaIndex (2,4,8),false,(578441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 278, 27, 283, 260, 16],⟨areaIndex (2,8,9),false,(29321/62500)⟩⟩,
   .regular ⟨.polynomial 37,[25, 281],⟨areaIndex (1,4,5),true,(70909/100000)⟩⟩, .regular ⟨.polynomial 59,[320, 4, 285],⟨areaIndex (0,4,5),true,(143421/500000)⟩⟩,
   .regular ⟨.polynomial 38,[7, 318, 282],⟨areaIndex (0,5,9),true,(46947/125000)⟩⟩, .regular ⟨.polynomial 39,[9, 33, 283],⟨areaIndex (1,5,9),true,(439549/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 299, 31],⟨areaIndex (2,3,8),true,(107199/250000)⟩⟩, .regular ⟨.polynomial 41,[15, 300, 31],⟨areaIndex (2,4,8),true,(69841/200000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(69841/200000)⟩, ⟨areaIndex (2,3,8),true,(107199/250000)⟩, ⟨areaIndex (1,5,9),true,(439549/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(46947/125000)⟩, ⟨areaIndex (0,4,5),true,(143421/500000)⟩, ⟨areaIndex (1,4,5),true,(70909/100000)⟩,
   ⟨areaIndex (2,8,9),false,(29321/62500)⟩, ⟨areaIndex (2,4,8),false,(578441/1000000)⟩, ⟨areaIndex (1,4,8),false,(288001/500000)⟩,
   ⟨areaIndex (0,5,8),true,(50421/500000)⟩, ⟨areaIndex (3,4,7),true,(50033/500000)⟩, ⟨areaIndex (0,5,7),true,(23697/125000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 42,[37, 15, 286],⟨areaIndex (2,5,9),true,(98923/250000)⟩⟩, .regular ⟨.polynomial 43,[302, 16, 285],⟨areaIndex (2,8,9),true,(324531/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[295, 15, 287],⟨areaIndex (3,5,9),true,(20071/50000)⟩⟩, .regular ⟨.polynomial 46,[335, 309, 22, 49, 284],⟨areaIndex (1,2,5),true,(30797/250000)⟩⟩,
   .regular ⟨.polynomial 4,[336, 25, 333, 323, 284],⟨areaIndex (1,2,4),true,(146283/1000000)⟩⟩, .regular ⟨.polynomial 5,[1, 312, 324, 313, 28],⟨areaIndex (1,2,3),true,(123929/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[335, 302, 331, 48, 13],⟨areaIndex (0,3,4),true,(135271/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 33, 321, 313, 282],⟨areaIndex (2,4,7),true,(128141/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[314, 303, 29, 306, 30],⟨areaIndex (2,3,4),true,(26117/200000)⟩⟩, .regular ⟨.polynomial 56,[13, 294, 12, 299, 31],⟨areaIndex (0,5,8),true,(101677/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 295, 12, 300, 32],⟨areaIndex (1,5,8),true,(17631/100000)⟩⟩, .regular ⟨.polynomial 48,[317, 296, 10, 301, 33],⟨areaIndex (2,5,8),true,(42519/250000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(42519/250000)⟩, ⟨areaIndex (1,5,8),true,(17631/100000)⟩, ⟨areaIndex (0,5,8),true,(101677/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(26117/200000)⟩, ⟨areaIndex (2,4,7),true,(128141/1000000)⟩, ⟨areaIndex (0,3,4),true,(135271/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(123929/1000000)⟩, ⟨areaIndex (1,2,4),true,(146283/1000000)⟩, ⟨areaIndex (1,2,5),true,(30797/250000)⟩,
   ⟨areaIndex (3,5,9),true,(20071/50000)⟩, ⟨areaIndex (2,8,9),true,(324531/1000000)⟩, ⟨areaIndex (2,5,9),true,(98923/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 15,[9, 7, 11, 330, 319, 17, 239],⟨areaIndex (1,4,9),true,(50811/250000)⟩⟩, .regular ⟨.polynomial 16,[300, 8, 314, 18, 1, 327, 21],⟨areaIndex (2,5,7),true,(82783/500000)⟩⟩,
   .regular ⟨.polynomial 49,[39, 32, 13, 328, 35, 26, 38],⟨areaIndex (1,7,9),true,(122949/1000000)⟩⟩, .regular ⟨.polynomial 17,[8, 1, 25, 34, 342, 321, 242],⟨areaIndex (0,4,7),true,(5171/40000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 16, 15, 312, 323, 306, 243],⟨areaIndex (4,8,9),true,(204659/1000000)⟩⟩, .regular ⟨.polynomial 51,[34, 302, 318, 14, 18, 303, 40],⟨areaIndex (3,7,8),true,(153957/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[10, 303, 319, 43, 18, 304, 41],⟨areaIndex (4,7,8),true,(26209/200000)⟩⟩, .regular ⟨.polynomial 21,[14, 306, 24, 320, 15, 0, 43],⟨areaIndex (1,7,8),true,(13823/125000)⟩⟩,
   .regular ⟨.polynomial 52,[11, 306, 318, 35, 326, 34, 247],⟨areaIndex (4,7,9),true,(135903/1000000)⟩⟩, .regular ⟨.polynomial 57,[346, 11, 311],⟨areaIndex (0,4,5),true,(287677/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[39, 323, 4],⟨areaIndex (2,3,8),true,(431933/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 324, 4],⟨areaIndex (2,4,8),true,(176093/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(176093/500000)⟩, ⟨areaIndex (2,3,8),true,(431933/1000000)⟩, ⟨areaIndex (0,4,5),true,(287677/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(135903/1000000)⟩, ⟨areaIndex (1,7,8),true,(13823/125000)⟩, ⟨areaIndex (4,7,8),true,(26209/200000)⟩,
   ⟨areaIndex (3,7,8),true,(153957/1000000)⟩, ⟨areaIndex (4,8,9),true,(204659/1000000)⟩, ⟨areaIndex (0,4,7),true,(5171/40000)⟩,
   ⟨areaIndex (1,7,9),true,(122949/1000000)⟩, ⟨areaIndex (2,5,7),true,(82783/500000)⟩, ⟨areaIndex (1,4,9),true,(50811/250000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 28,[10, 39, 310],⟨areaIndex (2,5,9),true,(397097/1000000)⟩⟩, .regular ⟨.polynomial 31,[315, 6, 312],⟨areaIndex (4,5,7),true,(63409/200000)⟩⟩,
   .regular ⟨.polynomial 53,[316, 9, 311],⟨areaIndex (4,5,9),true,(390659/1000000)⟩⟩, .regular ⟨.polynomial 61,[48],⟨areaIndex (2,4,5),false,(861587/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(609341/1000000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(602903/1000000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 37] ⟨areaIndex (2,4,9),true,(141029/1000000)⟩, .regular ⟨.polynomial 34,[25],⟨areaIndex (1,2,5),true,(123929/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[10],⟨areaIndex (0,2,5),true,(287677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[311, 12, 355, 17, 365, 28, 352],⟨areaIndex (1,2,7),true,(98813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[309, 8, 46, 348, 28, 25, 342],⟨areaIndex (2,3,7),true,(18619/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[310, 9, 47, 349, 30, 341],⟨areaIndex (2,4,7),true,(643/5000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(643/5000)⟩, ⟨areaIndex (2,3,7),true,(18619/100000)⟩, ⟨areaIndex (1,2,7),true,(98813/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(287677/1000000)⟩, ⟨areaIndex (1,2,5),true,(123929/1000000)⟩, ⟨areaIndex (2,4,9),true,(141029/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(602903/1000000)⟩, ⟨areaIndex (2,5,9),false,(609341/1000000)⟩, ⟨areaIndex (2,4,5),false,(861587/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(390659/1000000)⟩, ⟨areaIndex (4,5,7),true,(63409/200000)⟩, ⟨areaIndex (2,5,9),true,(397097/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[44, 17, 16, 350, 355, 5, 34],⟨areaIndex (2,7,9),true,(139603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 11, 23, 1, 344, 332, 34],⟨areaIndex (3,7,9),true,(69517/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 328, 26, 14, 345, 333, 35],⟨areaIndex (3,8,9),true,(219071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 20, 340, 3, 7, 44, 28],⟨areaIndex (1,5,7),true,(114827/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[46, 324, 3, 341, 7, 30, 43],⟨areaIndex (0,5,7),true,(38569/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[47, 325, 4, 342, 32, 337, 336],⟨areaIndex (3,4,7),true,(2009/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 327, 25, 332, 20, 45],⟨areaIndex (0,5,8),true,(102309/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 328, 26, 333, 318, 30],⟨areaIndex (1,4,8),false,(574241/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 329, 27, 334, 16, 13],⟨areaIndex (2,4,8),false,(574027/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 330, 28, 335, 351, 20],⟨areaIndex (2,5,8),true,(171133/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 331, 29, 336, 313, 17],⟨areaIndex (2,8,9),false,(465729/1000000)⟩⟩, .regular ⟨.polynomial 37,[27, 334],⟨areaIndex (1,4,5),true,(355217/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(355217/500000)⟩, ⟨areaIndex (2,8,9),false,(465729/1000000)⟩, ⟨areaIndex (2,5,8),true,(171133/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(574027/1000000)⟩, ⟨areaIndex (1,4,8),false,(574241/1000000)⟩, ⟨areaIndex (0,5,8),true,(102309/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(2009/20000)⟩, ⟨areaIndex (0,5,7),true,(38569/200000)⟩, ⟨areaIndex (1,5,7),true,(114827/500000)⟩,
   ⟨areaIndex (3,8,9),true,(219071/1000000)⟩, ⟨areaIndex (3,7,9),true,(69517/500000)⟩, ⟨areaIndex (2,7,9),true,(139603/1000000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 59,[373, 5, 338],⟨areaIndex (0,4,5),true,(288309/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 371, 335],⟨areaIndex (0,5,9),true,(75769/200000)⟩⟩,
   .regular ⟨.polynomial 39,[10, 35, 336],⟨areaIndex (1,5,9),true,(445603/1000000)⟩⟩, .regular ⟨.polynomial 62,[28, 5, 344],⟨areaIndex (2,3,5),true,(348033/500000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 353, 34],⟨areaIndex (2,3,8),true,(433147/1000000)⟩⟩, .regular ⟨.polynomial 41,[17, 354, 34],⟨areaIndex (2,4,8),true,(70529/200000)⟩⟩,
   .regular ⟨.polynomial 42,[40, 17, 340],⟨areaIndex (2,5,9),true,(398169/1000000)⟩⟩, .regular ⟨.polynomial 43,[356, 18, 339],⟨areaIndex (2,8,9),true,(325603/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[349, 17, 341],⟨areaIndex (3,5,9),true,(405071/1000000)⟩⟩, .regular ⟨.polynomial 4,[389, 26, 386, 376, 337],⟨areaIndex (1,2,4),true,(146733/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 365, 377, 6, 29],⟨areaIndex (1,2,3),true,(2503/20000)⟩⟩, .regular ⟨.polynomial 55,[388, 355, 384, 50, 14],⟨areaIndex (0,3,4),true,(136563/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(136563/1000000)⟩, ⟨areaIndex (1,2,3),true,(2503/20000)⟩, ⟨areaIndex (1,2,4),true,(146733/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(405071/1000000)⟩, ⟨areaIndex (2,8,9),true,(325603/1000000)⟩, ⟨areaIndex (2,5,9),true,(398169/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(70529/200000)⟩, ⟨areaIndex (2,3,8),true,(433147/1000000)⟩, ⟨areaIndex (2,3,5),true,(348033/500000)⟩,
   ⟨areaIndex (1,5,9),true,(445603/1000000)⟩, ⟨areaIndex (0,5,9),true,(75769/200000)⟩, ⟨areaIndex (0,4,5),true,(288309/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 7,[2, 34, 374, 366, 335],⟨areaIndex (2,4,7),true,(128763/1000000)⟩⟩, .regular ⟨.polynomial 60,[367, 356, 30, 359, 31],⟨areaIndex (2,3,4),true,(65817/500000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 347, 12, 352, 32],⟨areaIndex (0,5,8),true,(10291/100000)⟩⟩, .regular ⟨.polynomial 47,[15, 348, 12, 353, 33],⟨areaIndex (1,5,8),true,(89161/500000)⟩⟩,
   .regular ⟨.polynomial 48,[370, 349, 9, 354, 34],⟨areaIndex (2,5,8),true,(85649/500000)⟩⟩, .regular ⟨.polynomial 15,[8, 7, 10, 383, 372, 17, 292],⟨areaIndex (1,4,9),true,(204583/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[353, 8, 367, 18, 1, 380, 22],⟨areaIndex (2,5,7),true,(83281/500000)⟩⟩, .regular ⟨.polynomial 49,[40, 33, 12, 381, 36, 27, 39],⟨areaIndex (1,7,9),true,(125373/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[8, 1, 26, 35, 395, 374, 295],⟨areaIndex (0,4,7),true,(64989/500000)⟩⟩, .regular ⟨.polynomial 50,[12, 15, 14, 365, 376, 359, 296],⟨areaIndex (4,8,9),true,(41571/200000)⟩⟩,
   .regular ⟨.polynomial 51,[35, 355, 371, 13, 17, 356, 41],⟨areaIndex (3,7,8),true,(156349/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 356, 372, 44, 17, 357, 42],⟨areaIndex (4,7,8),true,(66549/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(66549/500000)⟩, ⟨areaIndex (3,7,8),true,(156349/1000000)⟩, ⟨areaIndex (4,8,9),true,(41571/200000)⟩,
   ⟨areaIndex (0,4,7),true,(64989/500000)⟩, ⟨areaIndex (1,7,9),true,(125373/1000000)⟩, ⟨areaIndex (2,5,7),true,(83281/500000)⟩,
   ⟨areaIndex (1,4,9),true,(204583/1000000)⟩, ⟨areaIndex (2,5,8),true,(85649/500000)⟩, ⟨areaIndex (1,5,8),true,(89161/500000)⟩,
   ⟨areaIndex (0,5,8),true,(10291/100000)⟩, ⟨areaIndex (2,3,4),true,(65817/500000)⟩, ⟨areaIndex (2,4,7),true,(128763/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 21,[14, 359, 24, 373, 40, 0, 44],⟨areaIndex (1,7,8),true,(111667/1000000)⟩⟩, .regular ⟨.polynomial 52,[11, 359, 371, 36, 379, 35, 300],⟨areaIndex (4,7,9),true,(34251/250000)⟩⟩,
   .regular ⟨.polynomial 57,[399, 11, 364],⟨areaIndex (0,4,5),true,(28891/100000)⟩⟩, .regular ⟨.polynomial 63,[22, 10, 368],⟨areaIndex (2,3,5),true,(139489/200000)⟩⟩,
   .regular ⟨.polynomial 26,[41, 377, 5],⟨areaIndex (2,3,8),true,(435539/1000000)⟩⟩, .regular ⟨.polynomial 27,[16, 378, 5],⟨areaIndex (2,4,8),true,(354861/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 41, 364],⟨areaIndex (2,5,9),true,(79833/200000)⟩⟩, .regular ⟨.polynomial 31,[369, 7, 366],⟨areaIndex (4,5,7),true,(159549/500000)⟩⟩,
   .regular ⟨.polynomial 53,[370, 10, 365],⟨areaIndex (4,5,9),true,(78771/200000)⟩⟩, .regular ⟨.polynomial 61,[50],⟨areaIndex (2,4,5),false,(858971/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(121229/200000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(120167/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(120167/200000)⟩, ⟨areaIndex (2,5,9),false,(121229/200000)⟩, ⟨areaIndex (2,4,5),false,(858971/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(78771/200000)⟩, ⟨areaIndex (4,5,7),true,(159549/500000)⟩, ⟨areaIndex (2,5,9),true,(79833/200000)⟩,
   ⟨areaIndex (2,4,8),true,(354861/1000000)⟩, ⟨areaIndex (2,3,8),true,(435539/1000000)⟩, ⟨areaIndex (2,3,5),true,(139489/200000)⟩,
   ⟨areaIndex (0,4,5),true,(28891/100000)⟩, ⟨areaIndex (4,7,9),true,(34251/250000)⟩, ⟨areaIndex (1,7,8),true,(111667/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 39] ⟨areaIndex (2,4,9),true,(1429/10000)⟩, .regular ⟨.polynomial 34,[26],⟨areaIndex (1,2,5),true,(2503/20000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (0,2,5),true,(28891/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[365, 13, 409, 18, 419, 29, 406],⟨areaIndex (1,2,7),true,(49431/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[363, 8, 48, 402, 29, 26, 12],⟨areaIndex (2,3,7),true,(187623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[364, 9, 49, 403, 31, 395],⟨areaIndex (2,4,7),true,(129107/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[46, 18, 17, 404, 409, 5, 34],⟨areaIndex (2,7,9),true,(70187/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 11, 24, 1, 398, 386, 34],⟨areaIndex (3,7,9),true,(27981/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 382, 27, 14, 399, 387, 35],⟨areaIndex (3,8,9),true,(221923/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[48, 21, 394, 3, 7, 45, 29],⟨areaIndex (1,5,7),true,(57983/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[47, 378, 3, 395, 7, 31, 44],⟨areaIndex (0,5,7),true,(12197/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[48, 379, 4, 396, 33, 391, 390],⟨areaIndex (3,4,7),true,(50357/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(50357/500000)⟩, ⟨areaIndex (0,5,7),true,(12197/62500)⟩, ⟨areaIndex (1,5,7),true,(57983/250000)⟩,
   ⟨areaIndex (3,8,9),true,(221923/1000000)⟩, ⟨areaIndex (3,7,9),true,(27981/200000)⟩, ⟨areaIndex (2,7,9),true,(70187/500000)⟩,
   ⟨areaIndex (2,4,7),true,(129107/1000000)⟩, ⟨areaIndex (2,3,7),true,(187623/1000000)⟩, ⟨areaIndex (1,2,7),true,(49431/500000)⟩,
   ⟨areaIndex (0,2,5),true,(28891/100000)⟩, ⟨areaIndex (1,2,5),true,(2503/20000)⟩, ⟨areaIndex (2,4,9),true,(1429/10000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 381, 26, 386, 21, 46],⟨areaIndex (0,5,8),true,(51679/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 382, 27, 387, 372, 31],⟨areaIndex (1,4,8),false,(143249/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 383, 28, 388, 16, 13],⟨areaIndex (2,4,8),false,(285471/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 384, 29, 389, 405, 20],⟨areaIndex (2,5,8),true,(86021/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 385, 30, 390, 367, 17],⟨areaIndex (2,8,9),false,(115757/250000)⟩⟩, .regular ⟨.polynomial 37,[28, 388],⟨areaIndex (1,4,5),true,(711517/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[427, 5, 392],⟨areaIndex (0,4,5),true,(144679/500000)⟩⟩, .regular ⟨.polynomial 38,[8, 425, 389],⟨areaIndex (0,5,9),true,(11911/31250)⟩⟩,
   .regular ⟨.polynomial 39,[10, 36, 390],⟨areaIndex (1,5,9),true,(90061/200000)⟩⟩, .regular ⟨.polynomial 62,[28, 5, 398],⟨areaIndex (2,3,5),true,(700581/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 407, 35],⟨areaIndex (2,3,8),true,(109243/250000)⟩⟩, .regular ⟨.polynomial 41,[17, 408, 35],⟨areaIndex (2,4,8),true,(71041/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(71041/200000)⟩, ⟨areaIndex (2,3,8),true,(109243/250000)⟩, ⟨areaIndex (2,3,5),true,(700581/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(90061/200000)⟩, ⟨areaIndex (0,5,9),true,(11911/31250)⟩, ⟨areaIndex (0,4,5),true,(144679/500000)⟩,
   ⟨areaIndex (1,4,5),true,(711517/1000000)⟩, ⟨areaIndex (2,8,9),false,(115757/250000)⟩, ⟨areaIndex (2,5,8),true,(86021/500000)⟩,
   ⟨areaIndex (2,4,8),false,(285471/500000)⟩, ⟨areaIndex (1,4,8),false,(143249/250000)⟩, ⟨areaIndex (0,5,8),true,(51679/500000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[41, 17, 394],⟨areaIndex (2,5,9),true,(6249/15625)⟩⟩, .regular ⟨.polynomial 43,[410, 18, 393],⟨areaIndex (2,8,9),true,(163187/500000)⟩⟩,
   .regular ⟨.polynomial 44,[403, 17, 395],⟨areaIndex (3,5,9),true,(407923/1000000)⟩⟩, .regular ⟨.polynomial 4,[443, 26, 440, 430, 391],⟨areaIndex (1,2,4),true,(73527/500000)⟩⟩,
   .regular ⟨.polynomial 5,[26, 419, 431, 6, 29],⟨areaIndex (1,2,3),true,(12669/100000)⟩⟩, .regular ⟨.polynomial 55,[442, 409, 438, 51, 14],⟨areaIndex (0,3,4),true,(2148/15625)⟩⟩,
   .regular ⟨.polynomial 7,[2, 34, 428, 420, 389],⟨areaIndex (2,4,7),true,(16153/125000)⟩⟩, .regular ⟨.polynomial 60,[421, 410, 30, 413, 31],⟨areaIndex (2,3,4),true,(16547/125000)⟩⟩,
   .regular ⟨.polynomial 56,[13, 401, 12, 406, 32],⟨areaIndex (0,5,8),true,(12973/125000)⟩⟩, .regular ⟨.polynomial 47,[15, 402, 12, 407, 33],⟨areaIndex (1,5,8),true,(22479/125000)⟩⟩,
   .regular ⟨.polynomial 48,[424, 403, 9, 408, 34],⟨areaIndex (2,5,8),true,(172161/1000000)⟩⟩, .regular ⟨.polynomial 64,[438, 8, 14, 426, 36],⟨areaIndex (1,3,9),true,(32919/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(32919/250000)⟩, ⟨areaIndex (2,5,8),true,(172161/1000000)⟩, ⟨areaIndex (1,5,8),true,(22479/125000)⟩,
   ⟨areaIndex (0,5,8),true,(12973/125000)⟩, ⟨areaIndex (2,3,4),true,(16547/125000)⟩, ⟨areaIndex (2,4,7),true,(16153/125000)⟩,
   ⟨areaIndex (0,3,4),true,(2148/15625)⟩, ⟨areaIndex (1,2,3),true,(12669/100000)⟩, ⟨areaIndex (1,2,4),true,(73527/500000)⟩,
   ⟨areaIndex (3,5,9),true,(407923/1000000)⟩, ⟨areaIndex (2,8,9),true,(163187/500000)⟩, ⟨areaIndex (2,5,9),true,(6249/15625)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 15,[9, 8, 11, 438, 427, 18, 347],⟨areaIndex (1,4,9),true,(102797/500000)⟩⟩, .regular ⟨.polynomial 16,[408, 9, 422, 19, 2, 435, 23],⟨areaIndex (2,5,7),true,(41823/250000)⟩⟩,
   .regular ⟨.polynomial 49,[41, 34, 13, 436, 37, 28, 40],⟨areaIndex (1,7,9),true,(25443/200000)⟩⟩, .regular ⟨.polynomial 17,[9, 1, 27, 36, 450, 429, 350],⟨areaIndex (0,4,7),true,(32619/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 16, 15, 420, 431, 414, 351],⟨areaIndex (4,8,9),true,(26287/125000)⟩⟩, .regular ⟨.polynomial 51,[36, 410, 426, 14, 18, 411, 42],⟨areaIndex (3,7,8),true,(158417/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 411, 427, 45, 18, 412, 43],⟨areaIndex (4,7,8),true,(134753/1000000)⟩⟩, .regular ⟨.polynomial 21,[15, 414, 25, 428, 41, 0, 45],⟨areaIndex (1,7,8),true,(112589/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[12, 414, 426, 37, 434, 36, 355],⟨areaIndex (4,7,9),true,(34461/250000)⟩⟩, .regular ⟨.polynomial 57,[454, 12, 419],⟨areaIndex (0,4,5),true,(36223/125000)⟩⟩,
   .regular ⟨.polynomial 63,[23, 11, 423],⟨areaIndex (2,3,5),true,(702133/1000000)⟩⟩, .regular ⟨.polynomial 26,[42, 432, 5],⟨areaIndex (2,3,8),true,(1372/3125)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(1372/3125)⟩, ⟨areaIndex (2,3,5),true,(702133/1000000)⟩, ⟨areaIndex (0,4,5),true,(36223/125000)⟩,
   ⟨areaIndex (4,7,9),true,(34461/250000)⟩, ⟨areaIndex (1,7,8),true,(112589/1000000)⟩, ⟨areaIndex (4,7,8),true,(134753/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(158417/1000000)⟩, ⟨areaIndex (4,8,9),true,(26287/125000)⟩, ⟨areaIndex (0,4,7),true,(32619/250000)⟩,
   ⟨areaIndex (1,7,9),true,(25443/200000)⟩, ⟨areaIndex (2,5,7),true,(41823/250000)⟩, ⟨areaIndex (1,4,9),true,(102797/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 27,[17, 433, 5],⟨areaIndex (2,4,8),true,(356977/1000000)⟩⟩, .regular ⟨.polynomial 28,[11, 42, 419],⟨areaIndex (2,5,9),true,(200333/500000)⟩⟩,
   .regular ⟨.polynomial 31,[424, 7, 421],⟨areaIndex (4,5,7),true,(320753/1000000)⟩⟩, .regular ⟨.polynomial 53,[425, 10, 420],⟨areaIndex (4,5,9),true,(49537/125000)⟩⟩,
   .regular ⟨.polynomial 61,[51],⟨areaIndex (2,4,5),false,(8571/10000)⟩⟩, .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(75463/125000)⟩⟩,
   .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(299667/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 40] ⟨areaIndex (2,4,9),true,(72111/500000)⟩,
   .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(12669/100000)⟩⟩, .regular ⟨.polynomial 35,[11],⟨areaIndex (0,2,5),true,(36223/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[420, 13, 464, 18, 474, 30, 461],⟨areaIndex (1,2,7),true,(98897/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[418, 8, 49, 457, 30, 27, 12],⟨areaIndex (2,3,7),true,(189303/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(189303/1000000)⟩, ⟨areaIndex (1,2,7),true,(98897/1000000)⟩, ⟨areaIndex (0,2,5),true,(36223/125000)⟩,
   ⟨areaIndex (1,2,5),true,(12669/100000)⟩, ⟨areaIndex (2,4,9),true,(72111/500000)⟩, ⟨areaIndex (4,5,9),false,(299667/500000)⟩,
   ⟨areaIndex (2,5,9),false,(75463/125000)⟩, ⟨areaIndex (2,4,5),false,(8571/10000)⟩, ⟨areaIndex (4,5,9),true,(49537/125000)⟩,
   ⟨areaIndex (4,5,7),true,(320753/1000000)⟩, ⟨areaIndex (2,5,9),true,(200333/500000)⟩, ⟨areaIndex (2,4,8),true,(356977/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[419, 9, 50, 458, 32, 450],⟨areaIndex (2,4,7),true,(64751/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[420, 10, 51, 459, 25, 440, 34],⟨areaIndex (3,7,9),true,(140607/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[48, 19, 18, 460, 465, 6, 36],⟨areaIndex (2,7,9),true,(70471/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 437, 28, 14, 454, 442, 36],⟨areaIndex (3,8,9),true,(224163/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[49, 21, 449, 3, 7, 46, 30],⟨areaIndex (1,5,7),true,(46801/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[48, 433, 2, 450, 7, 32, 45],⟨areaIndex (0,5,7),true,(49213/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[49, 434, 3, 451, 34, 446, 445],⟨areaIndex (3,4,7),true,(25227/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 436, 26, 441, 21, 47],⟨areaIndex (0,5,8),true,(10411/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 437, 27, 442, 427, 31],⟨areaIndex (1,4,8),false,(572081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 438, 28, 443, 16, 13],⟨areaIndex (2,4,8),false,(22749/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[15, 439, 29, 444, 460, 20],⟨areaIndex (2,5,8),true,(86353/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 440, 30, 445, 422, 17],⟨areaIndex (2,8,9),false,(230493/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(230493/500000)⟩, ⟨areaIndex (2,5,8),true,(86353/500000)⟩, ⟨areaIndex (2,4,8),false,(22749/40000)⟩,
   ⟨areaIndex (1,4,8),false,(572081/1000000)⟩, ⟨areaIndex (0,5,8),true,(10411/100000)⟩, ⟨areaIndex (3,4,7),true,(25227/250000)⟩,
   ⟨areaIndex (0,5,7),true,(49213/250000)⟩, ⟨areaIndex (1,5,7),true,(46801/200000)⟩, ⟨areaIndex (3,8,9),true,(224163/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(70471/500000)⟩, ⟨areaIndex (3,7,9),true,(140607/1000000)⟩, ⟨areaIndex (2,4,7),true,(64751/500000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 37,[28, 443],⟨areaIndex (1,4,5),true,(712439/1000000)⟩⟩, .regular ⟨.polynomial 59,[482, 5, 447],⟨areaIndex (0,4,5),true,(29011/100000)⟩⟩,
   .regular ⟨.polynomial 38,[8, 480, 444],⟨areaIndex (0,5,9),true,(95713/250000)⟩⟩, .regular ⟨.polynomial 39,[10, 36, 445],⟨areaIndex (1,5,9),true,(22711/50000)⟩⟩,
   .regular ⟨.polynomial 62,[28, 5, 453],⟨areaIndex (2,3,5),true,(352373/500000)⟩⟩, .regular ⟨.polynomial 40,[17, 462, 35],⟨areaIndex (2,3,8),true,(5509/12500)⟩⟩,
   .regular ⟨.polynomial 41,[17, 463, 35],⟨areaIndex (2,4,8),true,(71451/200000)⟩⟩, .regular ⟨.polynomial 42,[41, 16, 449],⟨areaIndex (2,5,9),true,(200617/500000)⟩⟩,
   .regular ⟨.polynomial 43,[465, 17, 448],⟨areaIndex (2,8,9),true,(163471/500000)⟩⟩, .regular ⟨.polynomial 44,[458, 17, 450],⟨areaIndex (3,5,9),true,(410163/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[498, 26, 495, 485, 446],⟨areaIndex (1,2,4),true,(73641/500000)⟩⟩, .regular ⟨.polynomial 5,[26, 474, 486, 6, 29],⟨areaIndex (1,2,3),true,(128081/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(128081/1000000)⟩, ⟨areaIndex (1,2,4),true,(73641/500000)⟩, ⟨areaIndex (3,5,9),true,(410163/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(163471/500000)⟩, ⟨areaIndex (2,5,9),true,(200617/500000)⟩, ⟨areaIndex (2,4,8),true,(71451/200000)⟩,
   ⟨areaIndex (2,3,8),true,(5509/12500)⟩, ⟨areaIndex (2,3,5),true,(352373/500000)⟩, ⟨areaIndex (1,5,9),true,(22711/50000)⟩,
   ⟨areaIndex (0,5,9),true,(95713/250000)⟩, ⟨areaIndex (0,4,5),true,(29011/100000)⟩, ⟨areaIndex (1,4,5),true,(712439/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 55,[497, 464, 493, 52, 14],⟨areaIndex (0,3,4),true,(138129/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 34, 483, 475, 444],⟨areaIndex (2,4,7),true,(25917/200000)⟩⟩,
   .regular ⟨.polynomial 60,[476, 465, 30, 468, 31],⟨areaIndex (2,3,4),true,(132913/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 456, 12, 461, 32],⟨areaIndex (0,5,8),true,(4177/40000)⟩⟩,
   .regular ⟨.polynomial 47,[15, 457, 12, 462, 33],⟨areaIndex (1,5,8),true,(181033/1000000)⟩⟩, .regular ⟨.polynomial 48,[479, 458, 9, 463, 34],⟨areaIndex (2,5,8),true,(86397/500000)⟩⟩,
   .regular ⟨.polynomial 64,[493, 8, 14, 481, 36],⟨areaIndex (1,3,9),true,(133157/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 8, 11, 493, 482, 18, 402],⟨areaIndex (1,4,9),true,(206371/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[463, 9, 477, 19, 2, 490, 23],⟨areaIndex (2,5,7),true,(3357/20000)⟩⟩, .regular ⟨.polynomial 49,[41, 34, 13, 491, 37, 28, 40],⟨areaIndex (1,7,9),true,(64319/500000)⟩⟩,
   .regular ⟨.polynomial 17,[9, 1, 27, 36, 505, 484, 405],⟨areaIndex (0,4,7),true,(130841/1000000)⟩⟩, .regular ⟨.polynomial 50,[13, 16, 15, 475, 486, 469, 406],⟨areaIndex (4,8,9),true,(106117/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(106117/500000)⟩, ⟨areaIndex (0,4,7),true,(130841/1000000)⟩, ⟨areaIndex (1,7,9),true,(64319/500000)⟩,
   ⟨areaIndex (2,5,7),true,(3357/20000)⟩, ⟨areaIndex (1,4,9),true,(206371/1000000)⟩, ⟨areaIndex (1,3,9),true,(133157/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(86397/500000)⟩, ⟨areaIndex (1,5,8),true,(181033/1000000)⟩, ⟨areaIndex (0,5,8),true,(4177/40000)⟩,
   ⟨areaIndex (2,3,4),true,(132913/1000000)⟩, ⟨areaIndex (2,4,7),true,(25917/200000)⟩, ⟨areaIndex (0,3,4),true,(138129/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 51,[36, 465, 481, 14, 18, 466, 42],⟨areaIndex (3,7,8),true,(160239/1000000)⟩⟩, .regular ⟨.polynomial 20,[11, 466, 482, 45, 18, 467, 43],⟨areaIndex (4,7,8),true,(68023/500000)⟩⟩,
   .regular ⟨.polynomial 21,[15, 469, 25, 483, 41, 0, 45],⟨areaIndex (1,7,8),true,(113393/1000000)⟩⟩, .regular ⟨.polynomial 52,[12, 469, 481, 36, 489, 37, 410],⟨areaIndex (4,7,9),true,(34627/250000)⟩⟩,
   .regular ⟨.polynomial 57,[509, 12, 474],⟨areaIndex (0,4,5),true,(11617/40000)⟩⟩, .regular ⟨.polynomial 63,[23, 11, 478],⟨areaIndex (2,3,5),true,(353257/500000)⟩⟩,
   .regular ⟨.polynomial 26,[42, 487, 5],⟨areaIndex (2,3,8),true,(221271/500000)⟩⟩, .regular ⟨.polynomial 27,[17, 488, 5],⟨areaIndex (2,4,8),true,(358631/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 41, 474],⟨areaIndex (2,5,9),true,(6278/15625)⟩⟩, .regular ⟨.polynomial 31,[479, 7, 476],⟨areaIndex (4,5,7),true,(161023/500000)⟩⟩,
   .regular ⟨.polynomial 53,[480, 10, 475],⟨areaIndex (4,5,9),true,(199117/500000)⟩⟩, .regular ⟨.polynomial 61,[51],⟨areaIndex (2,4,5),false,(427889/500000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(427889/500000)⟩, ⟨areaIndex (4,5,9),true,(199117/500000)⟩, ⟨areaIndex (4,5,7),true,(161023/500000)⟩,
   ⟨areaIndex (2,5,9),true,(6278/15625)⟩, ⟨areaIndex (2,4,8),true,(358631/1000000)⟩, ⟨areaIndex (2,3,8),true,(221271/500000)⟩,
   ⟨areaIndex (2,3,5),true,(353257/500000)⟩, ⟨areaIndex (0,4,5),true,(11617/40000)⟩, ⟨areaIndex (4,7,9),true,(34627/250000)⟩,
   ⟨areaIndex (1,7,8),true,(113393/1000000)⟩, ⟨areaIndex (4,7,8),true,(68023/500000)⟩, ⟨areaIndex (3,7,8),true,(160239/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(300883/500000)⟩⟩, .regular ⟨.polynomial 32,[4],⟨areaIndex (4,5,9),false,(9347/15625)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 40] ⟨areaIndex (2,4,9),true,(72591/500000)⟩, .regular ⟨.polynomial 34,[27],⟨areaIndex (1,2,5),true,(128081/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[11],⟨areaIndex (0,2,5),true,(11617/40000)⟩⟩, .regular ⟨.polynomial 36,[11],⟨areaIndex (3,4,5),false,(146743/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[476, 14, 520, 19, 530, 31, 517],⟨areaIndex (1,2,7),true,(49461/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,1,5, false⟩,[474, 9, 50, 513, 474],⟨areaIndex (1,5,7),false,(460729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[475, 10, 51, 514, 32, 29, 14],⟨areaIndex (2,3,7),true,(47699/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[476, 11, 52, 515, 34, 507],⟨areaIndex (2,4,7),true,(129803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,9, true⟩,[477, 12, 53, 516, 27, 497, 36],⟨areaIndex (3,7,9),true,(70723/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[50, 21, 20, 517, 522, 8, 38],⟨areaIndex (2,7,9),true,(141373/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(141373/1000000)⟩, ⟨areaIndex (3,7,9),true,(70723/500000)⟩, ⟨areaIndex (2,4,7),true,(129803/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(47699/250000)⟩, ⟨areaIndex (1,5,7),false,(460729/1000000)⟩, ⟨areaIndex (1,2,7),true,(49461/500000)⟩,
   ⟨areaIndex (3,4,5),false,(146743/500000)⟩, ⟨areaIndex (0,2,5),true,(11617/40000)⟩, ⟨areaIndex (1,2,5),true,(128081/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(72591/500000)⟩, ⟨areaIndex (4,5,9),false,(9347/15625)⟩, ⟨areaIndex (2,5,9),false,(300883/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[431, 497, 30, 17, 36, 481],⟨areaIndex (1,3,8),false,(343433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[13, 495, 31, 17, 476, 7],⟨areaIndex (3,4,8),false,(46719/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[14, 496, 32, 18, 513, 501, 40],⟨areaIndex (3,8,9),true,(225913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[53, 25, 508, 5, 11, 50, 34],⟨areaIndex (1,5,7),true,(117861/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,3,4, true⟩,[54, 26, 509, 6, 479, 2],⟨areaIndex (3,4,7),false,(228287/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,3, true⟩,[53, 493, 5, 510, 41, 4, 34],⟨areaIndex (1,3,7),false,(14281/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[54, 494, 6, 511, 56, 15],⟨areaIndex (2,4,7),false,(61993/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[55, 495, 7, 512, 40, 507, 506],⟨areaIndex (3,4,7),true,(25263/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[18, 497, 32, 502, 487, 36],⟨areaIndex (1,4,8),false,(571389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[19, 498, 33, 503, 21, 18],⟨areaIndex (2,4,8),false,(283561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[20, 499, 34, 504, 520, 25],⟨areaIndex (2,5,8),true,(86603/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[21, 500, 35, 505, 482, 22],⟨areaIndex (2,8,9),false,(229691/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(229691/500000)⟩, ⟨areaIndex (2,5,8),true,(86603/500000)⟩, ⟨areaIndex (2,4,8),false,(283561/500000)⟩,
   ⟨areaIndex (1,4,8),false,(571389/1000000)⟩, ⟨areaIndex (3,4,7),true,(25263/250000)⟩, ⟨areaIndex (2,4,7),false,(61993/200000)⟩,
   ⟨areaIndex (1,3,7),false,(14281/40000)⟩, ⟨areaIndex (3,4,7),false,(228287/1000000)⟩, ⟨areaIndex (1,5,7),true,(117861/500000)⟩,
   ⟨areaIndex (3,8,9),true,(225913/1000000)⟩, ⟨areaIndex (3,4,8),false,(46719/200000)⟩, ⟨areaIndex (1,3,8),false,(343433/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.polynomial 65,[33, 503],⟨areaIndex (1,3,5),true,(713243/1000000)⟩⟩, .regular ⟨.polynomial 37,[34, 504],⟨areaIndex (1,4,5),true,(713243/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[493, 532, 10],⟨areaIndex (4,5,7),false,(547053/1000000)⟩⟩, .regular ⟨.polynomial 39,[11, 41, 505],⟨areaIndex (1,5,9),true,(5717/12500)⟩⟩,
   .regular ⟨.polynomial 62,[33, 5, 513],⟨areaIndex (2,3,5),true,(177187/250000)⟩⟩, .regular ⟨.polynomial 40,[20, 522, 40],⟨areaIndex (2,3,8),true,(88807/200000)⟩⟩,
   .regular ⟨.polynomial 41,[20, 523, 40],⟨areaIndex (2,4,8),true,(358849/1000000)⟩⟩, .regular ⟨.polynomial 42,[46, 19, 509],⟨areaIndex (2,5,9),true,(402223/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[525, 20, 508],⟨areaIndex (2,8,9),true,(327373/1000000)⟩⟩, .regular ⟨.polynomial 44,[518, 18, 510],⟨areaIndex (3,5,9),true,(411913/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[558, 31, 555, 545, 506],⟨areaIndex (1,2,4),true,(147447/1000000)⟩⟩, .regular ⟨.polynomial 5,[31, 534, 546, 6, 34],⟨areaIndex (1,2,3),true,(129327/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(129327/1000000)⟩, ⟨areaIndex (1,2,4),true,(147447/1000000)⟩, ⟨areaIndex (3,5,9),true,(411913/1000000)⟩,
   ⟨areaIndex (2,8,9),true,(327373/1000000)⟩, ⟨areaIndex (2,5,9),true,(402223/1000000)⟩, ⟨areaIndex (2,4,8),true,(358849/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(88807/200000)⟩, ⟨areaIndex (2,3,5),true,(177187/250000)⟩, ⟨areaIndex (1,5,9),true,(5717/12500)⟩,
   ⟨areaIndex (4,5,7),false,(547053/1000000)⟩, ⟨areaIndex (1,4,5),true,(713243/1000000)⟩, ⟨areaIndex (1,3,5),true,(713243/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 55,[557, 524, 553, 57, 14],⟨areaIndex (0,3,4),true,(8663/62500)⟩⟩, .regular ⟨.polynomial 7,[2, 39, 543, 535, 504],⟨areaIndex (2,4,7),true,(129863/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[536, 525, 35, 528, 36],⟨areaIndex (2,3,4),true,(2083/15625)⟩⟩, .regular ⟨.polynomial 47,[13, 516, 11, 521, 37],⟨areaIndex (1,5,8),true,(90993/500000)⟩⟩,
   .regular ⟨.polynomial 48,[538, 517, 8, 522, 38],⟨areaIndex (2,5,8),true,(173273/1000000)⟩⟩, .regular ⟨.polynomial 67,[33, 22, 547, 56, 43],⟨areaIndex (1,2,7),false,(15799/40000)⟩⟩,
   .regular ⟨.polynomial 64,[553, 8, 14, 541, 41],⟨areaIndex (1,3,9),true,(134341/1000000)⟩⟩, .regular ⟨.polynomial 15,[9, 8, 11, 553, 542, 17, 462],⟨areaIndex (1,4,9),true,(206977/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[523, 9, 537, 18, 3, 550, 23],⟨areaIndex (2,5,7),true,(168289/1000000)⟩⟩, .regular ⟨.polynomial 68,[6, 29, 535, 38, 16, 551, 45],⟨areaIndex (1,3,7),true,(31123/250000)⟩⟩,
   .regular ⟨.polynomial 49,[47, 39, 14, 552, 43, 30, 46],⟨areaIndex (1,7,9),true,(129733/1000000)⟩⟩, .regular ⟨.polynomial 17,[10, 2, 27, 42, 566, 545, 466],⟨areaIndex (0,4,7),true,(65557/500000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(65557/500000)⟩, ⟨areaIndex (1,7,9),true,(129733/1000000)⟩, ⟨areaIndex (1,3,7),true,(31123/250000)⟩,
   ⟨areaIndex (2,5,7),true,(168289/1000000)⟩, ⟨areaIndex (1,4,9),true,(206977/1000000)⟩, ⟨areaIndex (1,3,9),true,(134341/1000000)⟩,
   ⟨areaIndex (1,2,7),false,(15799/40000)⟩, ⟨areaIndex (2,5,8),true,(173273/1000000)⟩, ⟨areaIndex (1,5,8),true,(90993/500000)⟩,
   ⟨areaIndex (2,3,4),true,(2083/15625)⟩, ⟨areaIndex (2,4,7),true,(129863/1000000)⟩, ⟨areaIndex (0,3,4),true,(8663/62500)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 19,[40, 26, 22, 541, 554, 7, 50],⟨areaIndex (1,2,8),false,(69417/125000)⟩⟩, .regular ⟨.polynomial 50,[15, 18, 17, 537, 548, 531, 468],⟨areaIndex (4,8,9),true,(53437/250000)⟩⟩,
   .regular ⟨.polynomial 51,[41, 527, 543, 16, 20, 528, 49],⟨areaIndex (3,7,8),true,(161769/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 528, 544, 52, 20, 529, 50],⟨areaIndex (4,7,8),true,(137073/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[17, 531, 26, 545, 48, 0, 52],⟨areaIndex (1,7,8),true,(1782/15625)⟩⟩, .regular ⟨.polynomial 52,[14, 531, 543, 41, 551, 42, 472],⟨areaIndex (4,7,9),true,(34813/250000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 560, 35],⟨areaIndex (1,2,4),false,(30597/50000)⟩⟩, .regular ⟨.polynomial 70,[37, 561, 38],⟨areaIndex (1,3,4),false,(61539/125000)⟩⟩,
   .regular ⟨.polynomial 71,[10, 3, 5],⟨areaIndex (1,3,8),true,(400309/1000000)⟩⟩, .regular ⟨.polynomial 25,[563, 4, 5],⟨areaIndex (1,4,8),true,(344121/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[42, 11, 536],⟨areaIndex (1,5,9),true,(91691/200000)⟩⟩, .regular ⟨.polynomial 63,[29, 18, 544],⟨areaIndex (2,3,5),true,(177577/250000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(177577/250000)⟩, ⟨areaIndex (1,5,9),true,(91691/200000)⟩, ⟨areaIndex (1,4,8),true,(344121/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(400309/1000000)⟩, ⟨areaIndex (1,3,4),false,(61539/125000)⟩, ⟨areaIndex (1,2,4),false,(30597/50000)⟩,
   ⟨areaIndex (4,7,9),true,(34813/250000)⟩, ⟨areaIndex (1,7,8),true,(1782/15625)⟩, ⟨areaIndex (4,7,8),true,(137073/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(161769/1000000)⟩, ⟨areaIndex (4,8,9),true,(53437/250000)⟩, ⟨areaIndex (1,2,8),false,(69417/125000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 63,[479, 19, 545],⟨areaIndex (2,3,8),false,(640727/1000000)⟩⟩, .regular ⟨.polynomial 26,[52, 554, 10],⟨areaIndex (2,3,8),true,(89113/200000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 555, 10],⟨areaIndex (2,4,8),true,(5624/15625)⟩⟩, .regular ⟨.polynomial 28,[18, 51, 541],⟨areaIndex (2,5,9),true,(201331/500000)⟩⟩,
   .regular ⟨.polynomial 29,[549, 13, 543],⟨areaIndex (3,5,7),true,(347769/1000000)⟩⟩, .regular ⟨.polynomial 31,[547, 13, 544],⟨areaIndex (4,5,7),true,(323073/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[548, 16, 543],⟨areaIndex (4,5,9),true,(99937/250000)⟩⟩, .regular ⟨.polynomial 61,[64],⟨areaIndex (2,4,5),false,(427409/500000)⟩⟩,
   .regular ⟨.polynomial 32,[1],⟨areaIndex (2,5,9),false,(150063/250000)⟩⟩, .regular ⟨.polynomial 32,[5],⟨areaIndex (4,5,9),false,(298669/500000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [37, 48] ⟨areaIndex (2,4,9),true,(72943/500000)⟩, .regular ⟨.polynomial 34,[35],⟨areaIndex (1,2,5),true,(129327/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(129327/1000000)⟩, ⟨areaIndex (2,4,9),true,(72943/500000)⟩, ⟨areaIndex (4,5,9),false,(298669/500000)⟩,
   ⟨areaIndex (2,5,9),false,(150063/250000)⟩, ⟨areaIndex (2,4,5),false,(427409/500000)⟩, ⟨areaIndex (4,5,9),true,(99937/250000)⟩,
   ⟨areaIndex (4,5,7),true,(323073/1000000)⟩, ⟨areaIndex (3,5,7),true,(347769/1000000)⟩, ⟨areaIndex (2,5,9),true,(201331/500000)⟩,
   ⟨areaIndex (2,4,8),true,(5624/15625)⟩, ⟨areaIndex (2,3,8),true,(89113/200000)⟩, ⟨areaIndex (2,3,8),false,(640727/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[542, 18, 586, 24, 596, 37, 583],⟨areaIndex (1,2,7),true,(4947/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[540, 7, 57, 579, 37, 34, 13],⟨areaIndex (2,3,7),true,(96047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[541, 8, 58, 580, 39, 572],⟨areaIndex (2,4,7),true,(32509/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[54, 23, 22, 581, 586, 4, 42],⟨areaIndex (2,7,9),true,(70851/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[495, 11, 31, 2, 495],⟨areaIndex (3,5,7),false,(546617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,3, true⟩,[496, 562, 36, 15, 41, 546],⟨areaIndex (1,3,8),false,(137243/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[497, 563, 37, 16, 497],⟨areaIndex (2,5,8),false,(73687/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[57, 27, 572, 4, 7, 53, 39],⟨areaIndex (1,5,7),true,(47431/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,2,5, false⟩,[11, 558, 4, 35, 11],⟨areaIndex (2,5,7),false,(7311/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,1,3, true⟩,[57, 557, 5, 574, 45, 3, 38],⟨areaIndex (1,3,7),false,(177497/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,3, true⟩,[58, 558, 6, 575, 21, 581],⟨areaIndex (2,3,7),false,(14499/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[59, 559, 7, 576, 44, 571, 570],⟨areaIndex (3,4,7),true,(2529/25000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(2529/25000)⟩, ⟨areaIndex (2,3,7),false,(14499/40000)⟩, ⟨areaIndex (1,3,7),false,(177497/500000)⟩,
   ⟨areaIndex (2,5,7),false,(7311/20000)⟩, ⟨areaIndex (1,5,7),true,(47431/200000)⟩, ⟨areaIndex (2,5,8),false,(73687/200000)⟩,
   ⟨areaIndex (1,3,8),false,(137243/200000)⟩, ⟨areaIndex (3,5,7),false,(546617/1000000)⟩, ⟨areaIndex (2,7,9),true,(70851/500000)⟩,
   ⟨areaIndex (2,4,7),true,(32509/250000)⟩, ⟨areaIndex (2,3,7),true,(96047/500000)⟩, ⟨areaIndex (1,2,7),true,(4947/50000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,4,7, false⟩,[7, 563, 33, 569, 0, 57],⟨areaIndex (4,7,8),false,(171847/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[58, 564, 33, 567, 50, 13, 12],⟨areaIndex (1,2,8),true,(287/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[16, 563, 36, 568, 553, 42],⟨areaIndex (1,4,8),false,(570851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,5, true⟩,[17, 564, 37, 569, 61, 28],⟨areaIndex (1,5,8),true,(91211/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[18, 565, 38, 570, 20, 17],⟨areaIndex (2,4,8),false,(565931/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[19, 566, 39, 571, 587, 25],⟨areaIndex (2,5,8),true,(86797/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[20, 567, 40, 572, 549, 21],⟨areaIndex (2,8,9),false,(114533/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,4,5, true⟩,[21, 568, 41, 573, 21],⟨areaIndex (4,5,8),false,(29059/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,4,9, false⟩,[22, 569, 42, 574, 22],⟨areaIndex (4,8,9),false,(205669/500000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(205669/500000)⟩, ⟨areaIndex (4,5,8),false,(29059/100000)⟩, ⟨areaIndex (2,8,9),false,(114533/250000)⟩,
   ⟨areaIndex (2,5,8),true,(86797/500000)⟩, ⟨areaIndex (2,4,8),false,(565931/1000000)⟩, ⟨areaIndex (1,5,8),true,(91211/500000)⟩,
   ⟨areaIndex (1,4,8),false,(570851/1000000)⟩, ⟨areaIndex (1,2,8),true,(287/2500)⟩, ⟨areaIndex (4,7,8),false,(171847/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(147447/1000000)⟩, ⟨areaIndex (1,2,4),false,(30597/50000)⟩, ⟨areaIndex (1,2,8),true,(287/2500)⟩,
   ⟨areaIndex (1,2,8),false,(69417/125000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(75407687/500000000)⟩,
   ⟨areaIndex (1,3,4),false,(61539/125000)⟩, ⟨areaIndex (1,3,5),true,(713243/1000000)⟩, ⟨areaIndex (1,3,5),false,(495081509/500000000)⟩,
   ⟨areaIndex (1,3,7),true,(31123/250000)⟩, ⟨areaIndex (1,3,7),false,(177497/500000)⟩, ⟨areaIndex (1,3,8),true,(400309/1000000)⟩,
   ⟨areaIndex (1,3,8),false,(137243/200000)⟩, ⟨areaIndex (1,4,5),true,(713243/1000000)⟩, ⟨areaIndex (1,4,5),false,(35031/40000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(344121/1000000)⟩, ⟨areaIndex (1,4,8),false,(570851/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(47431/200000)⟩, ⟨areaIndex (1,5,8),true,(91211/500000)⟩, ⟨areaIndex (2,3,4),true,(2083/15625)⟩,
   ⟨areaIndex (2,3,4),false,(71917/250000)⟩, ⟨areaIndex (2,3,5),true,(177577/250000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (2,3,7),false,(14499/40000)⟩, ⟨areaIndex (2,3,8),false,(640727/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(178083/250000)⟩, ⟨areaIndex (2,4,7),true,(32509/250000)⟩, ⟨areaIndex (2,4,8),true,(5624/15625)⟩,
   ⟨areaIndex (2,4,8),false,(565931/1000000)⟩, ⟨areaIndex (2,5,7),true,(168289/1000000)⟩, ⟨areaIndex (2,5,7),false,(7311/20000)⟩,
   ⟨areaIndex (2,5,8),true,(86797/500000)⟩, ⟨areaIndex (2,5,8),false,(73687/200000)⟩, ⟨areaIndex (2,5,9),true,(201331/500000)⟩,
   ⟨areaIndex (2,5,9),false,(150063/250000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(327373/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(114533/250000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,7),true,(347769/1000000)⟩, ⟨areaIndex (3,5,7),false,(546617/1000000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(411913/1000000)⟩, ⟨areaIndex (4,5,7),true,(323073/1000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,8),false,(29059/100000)⟩, ⟨areaIndex (4,5,9),true,(99937/250000)⟩, ⟨areaIndex (4,5,9),false,(298669/500000)⟩,
   ⟨areaIndex (4,7,8),true,(137073/1000000)⟩, ⟨areaIndex (4,7,8),false,(171847/500000)⟩, ⟨areaIndex (4,8,9),true,(53437/250000)⟩,
   ⟨areaIndex (4,8,9),false,(205669/500000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (5,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state45.contains) = true := by decide +kernel
  intro e he
  exact hb46 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage2
