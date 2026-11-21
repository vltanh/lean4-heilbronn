module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmpmm-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpmmStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((174451/500000),(7689/10000)), ((28567/200000),(201211/500000)), ((611377/1000000),(880923/1000000)), ((83451/100000),(907/1000)), ((232491/500000),(37137/50000)), ((83451/100000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((65721/250000),(522711/1000000)), ((397191/1000000),(626733/1000000)), ((3649/5000),(432203/500000)), ((239477/500000),(327513/500000)), ((194023/250000),(1)), ((62999/500000),(24811/125000))]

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
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (1,8,9) false, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) false, Bracket.fact (0,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (3,5,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (1,5,7) false, Bracket.fact (0,2,8) true, Bracket.fact (1,5,8) false,
   Bracket.fact (1,3,8) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) false,
   Bracket.fact (5,7,9) false, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (5,8,9),false,(121940252801/250000000000)⟩, ⟨areaIndex (4,5,9),false,(540414221/781250000)⟩, ⟨areaIndex (3,5,9),false,(200456361/250000000)⟩,
   ⟨areaIndex (3,4,9),false,(109668393009/250000000000)⟩, ⟨areaIndex (2,5,8),false,(326748415401/500000000000)⟩, ⟨areaIndex (2,3,5),false,(943141939/1000000000)⟩,
   ⟨areaIndex (1,4,5),false,(37137/50000)⟩, ⟨areaIndex (1,3,9),false,(66944757933/100000000000)⟩, ⟨areaIndex (1,3,5),false,(197343269/200000000)⟩,
   ⟨areaIndex (1,2,3),false,(83680727/125000000)⟩, ⟨areaIndex (0,8,9),false,(31175222189/62500000000)⟩, ⟨areaIndex (0,4,9),false,(5104110731/6250000000)⟩,
   ⟨areaIndex (0,3,9),false,(390501/500000)⟩, ⟨areaIndex (0,2,8),false,(297510914451/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8905554663/10000000000)⟩,
   ⟨areaIndex (0,1,4),false,(3320462551/5000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (5,8,9),true,(279/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(23293040799/62500000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(279/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),true,(207777/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(5824468271/50000000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(232491/500000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩,
   ⟨areaIndex (2,3,5),true,(83451/100000)⟩, ⟨areaIndex (1,5,9),true,(45316964857/125000000000)⟩, ⟨areaIndex (1,4,9),true,(19132560051/62500000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(83451/100000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(3487500741/20000000000)⟩,
   ⟨areaIndex (1,2,4),true,(41791/200000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(55573271723/125000000000)⟩, ⟨areaIndex (0,4,8),true,(55401535067/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(64263803/500000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(22634822187/125000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (5,8,9) false false
      [((-1),[10, 13]), ((1),[5, 10]), ((1),[11, 12]), ((-1),[5, 12])] (121940252801/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (540414221/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (200456361/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (109668393009/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (326748415401/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (943141939/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (37137/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (66944757933/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197343269/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (83680727/125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,8,9) false false
      [((-1),[10, 13]), ((1),[0, 10]), ((1),[11, 12]), ((-1),[0, 12])] (31175222189/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (5104110731/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (390501/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,8) true false
      [((1),[2, 11]), ((-1),[0, 2]), ((1),[0, 10])] (297510914451/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (8905554663/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3320462551/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (4122372391/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (23293040799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,7) true true
      [((1),[9]), ((1),[5, 8]), ((-1),[5]), ((-1),[3, 8])] (207777/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (5824468271/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (232491/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83451/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (45316964857/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (19132560051/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83451/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (3487500741/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (41791/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (55573271723/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (55401535067/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64263803/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (22634822187/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(3,5,9)]), ((-1),[(3,7,8)]), ((-1),[(5,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 5 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (3,5,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,5,9) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨0,1,3,5,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨0,3,4,5,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,0,1,2,3⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨5,0,1,3,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨5,1,3,7,9⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,0,1,2,3⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .plucker ⟨9,0,2,4,8⟩

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 0 3 1 2 4 7

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 0 3 1 4 7 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 0 8 2 4 5 7

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 0 9 1 3 4 7

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 0 9 1 3 4 8

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .six 1 3 0 5 7 8

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .six 1 4 0 7 8 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 1 7 3 4 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 2 5 0 3 7 8

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .six 3 5 2 4 8 9

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .six 4 9 2 3 7 8

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .six 5 9 0 1 3 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .six 5 9 0 2 3 7

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .six 5 9 0 3 7 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .six 5 9 0 4 7 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .six 5 9 1 2 3 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .six 5 9 1 3 4 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .six 8 9 1 2 3 5

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (0,2,7,8)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (0,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .affine (1,2,3,8)

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .affine (1,3,8,9)

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .affine (1,4,5,7)

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .affine (2,3,4,8)

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (5,7,8,9)

def clause46 : Clause := [(relation46.index facts false).getD []]

def terms47 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause47 : Clause := [(terms47.index facts).getD []]

theorem clause47_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause47).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms47 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms47,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms48 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause48 : Clause := [(terms48.index facts).getD []]

theorem clause48_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause48).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms48 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms48,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms50 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause50 : Clause := [(terms50.index facts).getD []]

theorem clause50_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause50).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms50 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms50,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation51 : Relation := .fan (0,2,3) 7

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .fan (1,2,3) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,3,4) 8

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .fan (2,3,7) 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .fan (3,4,9) 8

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .fan (4,5,9) 7

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .fan (5,8,9) 7

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .plucker ⟨3,2,5,7,8⟩

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .plucker ⟨3,2,5,8,9⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .plucker ⟨5,0,2,3,9⟩

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .plucker ⟨5,0,3,7,8⟩

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨7,0,2,3,5⟩

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .plucker ⟨7,0,2,3,8⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .six 0 3 2 5 7 9

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .six 0 7 4 5 8 9

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .six 2 5 1 3 4 7

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .affine (0,1,4,7)

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .affine (0,3,7,9)

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .affine (0,3,8,9)

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .affine (3,4,8,9)

def clause77 : Clause := [(relation77.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   clause47_holds S hs,
   clause48_holds S hs,
   clause49_holds S hs,
   clause50_holds S hs,
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 24],⟨areaIndex (5,7,8),false,(25247/125000)⟩⟩, .regular ⟨.polynomial 1,[3, 27, 19],⟨areaIndex (3,7,9),false,(501049/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[4, 24, 19],⟨areaIndex (3,5,8),false,(214913/500000)⟩⟩, .regular ⟨.polynomial 3,[63, 57, 62, 59, 19],⟨areaIndex (0,5,9),true,(24677/250000)⟩⟩,
   .regular ⟨.polynomial 4,[61, 0, 58, 57, 15],⟨areaIndex (0,3,5),true,(47283/500000)⟩⟩, .regular ⟨.polynomial 5,[60, 52, 59, 53, 15],⟨areaIndex (0,3,7),true,(146733/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 39, 48, 42, 15],⟨areaIndex (2,5,9),true,(28031/200000)⟩⟩, .regular ⟨.polynomial 7,[1, 29, 61, 31, 5],⟨areaIndex (0,3,8),true,(9753/62500)⟩⟩,
   .regular ⟨.polynomial 8,[49, 42, 48, 44, 5],⟨areaIndex (1,2,3),true,(2257/6250)⟩⟩, .regular ⟨.polynomial 8,[50, 43, 49, 45, 18],⟨areaIndex (3,5,8),true,(231861/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[1, 35, 51, 43, 15],⟨areaIndex (1,3,9),true,(174007/500000)⟩⟩, .regular ⟨.polynomial 10,[52, 38, 0, 41, 13],⟨areaIndex (1,3,4),true,(330737/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(330737/1000000)⟩, ⟨areaIndex (1,3,9),true,(174007/500000)⟩, ⟨areaIndex (3,5,8),true,(231861/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(2257/6250)⟩, ⟨areaIndex (0,3,8),true,(9753/62500)⟩, ⟨areaIndex (2,5,9),true,(28031/200000)⟩,
   ⟨areaIndex (0,3,7),true,(146733/1000000)⟩, ⟨areaIndex (0,3,5),true,(47283/500000)⟩, ⟨areaIndex (0,5,9),true,(24677/250000)⟩,
   ⟨areaIndex (3,5,8),false,(214913/500000)⟩, ⟨areaIndex (3,7,9),false,(501049/1000000)⟩, ⟨areaIndex (5,7,8),false,(25247/125000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[72, 48, 7, 56, 20],⟨areaIndex (0,2,5),true,(47683/500000)⟩⟩, .regular ⟨.polynomial 12,[73, 43, 66, 54, 19],⟨areaIndex (0,3,5),true,(23227/200000)⟩⟩,
   .regular ⟨.polynomial 13,[74, 39, 0, 51, 22],⟨areaIndex (0,5,9),true,(1351/12500)⟩⟩, .regular ⟨.polynomial 14,[56, 33, 52, 41, 17],⟨areaIndex (1,5,7),true,(95367/500000)⟩⟩,
   .regular ⟨.polynomial 15,[52, 34, 9, 42, 18],⟨areaIndex (2,5,7),true,(133109/1000000)⟩⟩, .regular ⟨.polynomial 16,[76, 50, 71, 59, 24],⟨areaIndex (0,2,9),true,(60783/500000)⟩⟩,
   .regular ⟨.polynomial 17,[0, 37, 69, 49, 28],⟨areaIndex (2,4,9),true,(26389/250000)⟩⟩, .regular ⟨.polynomial 18,[73, 37, 4, 42, 21],⟨areaIndex (0,7,9),true,(1181/10000)⟩⟩,
   .regular ⟨.polynomial 19,[62, 45, 57, 53, 27],⟨areaIndex (2,5,9),true,(73387/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 39, 58, 44, 23],⟨areaIndex (1,7,9),true,(166511/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[67, 16, 61, 80, 65, 79, 38],⟨areaIndex (2,4,7),true,(8123/62500)⟩⟩, .regular ⟨.polynomial 22,[62, 77, 1, 80, 61, 17, 39],⟨areaIndex (4,7,9),true,(496/3125)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(496/3125)⟩, ⟨areaIndex (2,4,7),true,(8123/62500)⟩, ⟨areaIndex (1,7,9),true,(166511/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(73387/500000)⟩, ⟨areaIndex (0,7,9),true,(1181/10000)⟩, ⟨areaIndex (2,4,9),true,(26389/250000)⟩,
   ⟨areaIndex (0,2,9),true,(60783/500000)⟩, ⟨areaIndex (2,5,7),true,(133109/1000000)⟩, ⟨areaIndex (1,5,7),true,(95367/500000)⟩,
   ⟨areaIndex (0,5,9),true,(1351/12500)⟩, ⟨areaIndex (0,3,5),true,(23227/200000)⟩, ⟨areaIndex (0,2,5),true,(47683/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[56, 72, 7, 76, 1, 73, 37],⟨areaIndex (4,5,7),true,(142563/1000000)⟩⟩, .regular ⟨.polynomial 24,[13, 5, 54, 84, 64, 79, 36],⟨areaIndex (1,3,7),true,(15269/100000)⟩⟩,
   .regular ⟨.polynomial 25,[14, 72, 54, 85, 66, 77, 38],⟨areaIndex (1,4,8),true,(192653/1000000)⟩⟩, .regular ⟨.polynomial 26,[77, 67, 75, 68, 76, 1, 43],⟨areaIndex (5,7,8),true,(24369/200000)⟩⟩,
   .regular ⟨.polynomial 26,[78, 68, 76, 69, 77, 2, 27],⟨areaIndex (0,1,3),true,(248689/500000)⟩⟩, .regular ⟨.polynomial 27,[77, 67, 75, 68, 9, 2, 44],⟨areaIndex (7,8,9),true,(116201/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[60, 8, 55, 69, 57, 14, 31],⟨areaIndex (1,3,7),true,(192621/1000000)⟩⟩, .regular ⟨.polynomial 29,[55, 18, 79, 67, 23, 14, 35],⟨areaIndex (0,3,7),true,(41029/250000)⟩⟩,
   .regular ⟨.polynomial 30,[51, 68, 63, 62, 13, 22, 34],⟨areaIndex (2,4,8),true,(1381/10000)⟩⟩, .regular ⟨.polynomial 31,[68, 52, 57, 14, 67, 9, 36],⟨areaIndex (2,7,8),true,(14397/125000)⟩⟩,
   .regular ⟨.polynomial 32,[5, 52, 3, 19, 2, 71, 36],⟨areaIndex (0,1,7),true,(31571/200000)⟩⟩, .regular ⟨.polynomial 33,[93, 53, 70, 20, 3, 14, 37],⟨areaIndex (0,2,7),true,(74071/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(74071/500000)⟩, ⟨areaIndex (0,1,7),true,(31571/200000)⟩, ⟨areaIndex (2,7,8),true,(14397/125000)⟩,
   ⟨areaIndex (2,4,8),true,(1381/10000)⟩, ⟨areaIndex (0,3,7),true,(41029/250000)⟩, ⟨areaIndex (1,3,7),true,(192621/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(116201/1000000)⟩, ⟨areaIndex (0,1,3),true,(248689/500000)⟩, ⟨areaIndex (5,7,8),true,(24369/200000)⟩,
   ⟨areaIndex (1,4,8),true,(192653/1000000)⟩, ⟨areaIndex (1,3,7),true,(15269/100000)⟩, ⟨areaIndex (4,5,7),true,(142563/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 34,[60, 21, 84, 61, 28, 54, 36],⟨areaIndex (0,3,7),true,(182683/1000000)⟩⟩, .regular ⟨.polynomial 35,[57, 22, 85, 58, 89, 55, 37],⟨areaIndex (0,4,7),true,(133919/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[29, 55, 72, 75, 78, 17, 40],⟨areaIndex (1,2,8),true,(92363/500000)⟩⟩, .regular ⟨.polynomial 37,[27, 57, 68, 76, 78, 64, 40],⟨areaIndex (1,3,7),true,(198823/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[31, 57, 81, 71, 84, 62, 45],⟨areaIndex (1,8,9),true,(206309/1000000)⟩⟩, .regular ⟨.polynomial 39,[5, 89, 7],⟨areaIndex (0,2,8),true,(178159/500000)⟩⟩,
   .regular ⟨.polynomial 40,[90, 22, 12],⟨areaIndex (0,8,9),true,(327301/1000000)⟩⟩, .regular ⟨.polynomial 41,[4, 83, 77],⟨areaIndex (1,2,3),true,(185363/500000)⟩⟩,
   .regular ⟨.polynomial 42,[84, 3, 66],⟨areaIndex (1,3,9),true,(392309/1000000)⟩⟩, .regular ⟨.polynomial 43,[84, 29, 20],⟨areaIndex (1,4,5),true,(426297/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[80, 13, 74],⟨areaIndex (2,3,4),true,(3241/10000)⟩⟩, .regular ⟨.polynomial 45,[30, 13, 19],⟨areaIndex (2,5,8),true,(37013/100000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(37013/100000)⟩, ⟨areaIndex (2,3,4),true,(3241/10000)⟩, ⟨areaIndex (1,4,5),true,(426297/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(392309/1000000)⟩, ⟨areaIndex (1,2,3),true,(185363/500000)⟩, ⟨areaIndex (0,8,9),true,(327301/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(178159/500000)⟩, ⟨areaIndex (1,8,9),true,(206309/1000000)⟩, ⟨areaIndex (1,3,7),true,(198823/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(92363/500000)⟩, ⟨areaIndex (0,4,7),true,(133919/1000000)⟩, ⟨areaIndex (0,3,7),true,(182683/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 46,[20, 66, 18],⟨areaIndex (5,8,9),true,(165523/500000)⟩⟩, .regular ⟨.polynomial 47,[5],⟨areaIndex (1,2,5),true,(185363/500000)⟩⟩,
   .regular ⟨.polynomial 48,[80],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 49,[4],⟨areaIndex (2,4,5),false,(6759/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[67, 91, 14, 17, 110, 8, 5],⟨areaIndex (2,3,7),true,(385303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[68, 92, 15, 18, 11, 14, 20],⟨areaIndex (2,7,8),true,(178061/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[69, 93, 16, 19, 108, 9, 81],⟨areaIndex (3,7,9),true,(179983/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[70, 94, 17, 20, 12, 14, 74],⟨areaIndex (7,8,9),true,(148661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,4,5, false⟩,[70, 3, 19, 20, 109, 88, 86],⟨areaIndex (4,5,7),true,(84653/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[70, 3, 105, 21, 114, 10, 85],⟨areaIndex (3,4,7),true,(139751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[71, 4, 106, 22, 44, 94, 48],⟨areaIndex (3,5,7),true,(128613/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,0,9, true⟩,[71, 4, 39, 22, 71],⟨areaIndex (0,7,9),false,(238353/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,7,9),false,(238353/1000000)⟩, ⟨areaIndex (3,5,7),true,(128613/500000)⟩, ⟨areaIndex (3,4,7),true,(139751/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(84653/500000)⟩, ⟨areaIndex (7,8,9),true,(148661/1000000)⟩, ⟨areaIndex (3,7,9),true,(179983/500000)⟩,
   ⟨areaIndex (2,7,8),true,(178061/1000000)⟩, ⟨areaIndex (2,3,7),true,(385303/1000000)⟩, ⟨areaIndex (2,4,5),false,(6759/10000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(185363/500000)⟩, ⟨areaIndex (5,8,9),true,(165523/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[72, 82, 17, 52, 121, 16, 102],⟨areaIndex (1,2,8),true,(52347/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[70, 95, 101, 0, 15, 93, 91],⟨areaIndex (4,5,8),true,(190977/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,5), 7,2,9, false⟩,[70, 3, 46, 22, 104, 95, 41],⟨areaIndex (2,7,9),true,(20767/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[69, 6, 47, 102, 19, 16, 99],⟨areaIndex (2,3,7),true,(398637/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[70, 7, 48, 103, 3, 31, 16],⟨areaIndex (2,7,8),true,(91701/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[71, 8, 49, 104, 105, 93, 55],⟨areaIndex (3,7,8),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[15, 7, 49, 2, 15],⟨areaIndex (2,3,7),false,(103333/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[16, 57, 19, 101, 16],⟨areaIndex (2,5,8),false,(582139/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,3,9, true⟩,[17, 58, 20, 102, 101, 93],⟨areaIndex (3,8,9),true,(94933/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[2, 3, 4, 103, 22, 11],⟨areaIndex (3,4,8),true,(59/625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[2, 42, 5, 53, 23, 100, 0],⟨areaIndex (3,4,7),true,(14169/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,0,2, false⟩,[73, 89, 16, 12, 129, 58, 53],⟨areaIndex (0,2,7),true,(173203/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(173203/1000000)⟩, ⟨areaIndex (3,4,7),true,(14169/100000)⟩, ⟨areaIndex (3,4,8),true,(59/625)⟩,
   ⟨areaIndex (3,8,9),true,(94933/1000000)⟩, ⟨areaIndex (2,5,8),false,(582139/1000000)⟩, ⟨areaIndex (2,3,7),false,(103333/200000)⟩,
   ⟨areaIndex (3,7,8),true,(110387/1000000)⟩, ⟨areaIndex (2,7,8),true,(91701/500000)⟩, ⟨areaIndex (2,3,7),true,(398637/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(20767/200000)⟩, ⟨areaIndex (4,5,8),true,(190977/1000000)⟩, ⟨areaIndex (1,2,8),true,(52347/250000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,9), 7,0,9, false⟩,[74, 90, 17, 13, 126, 57],⟨areaIndex (0,7,9),true,(64507/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,1,2, false⟩,[75, 91, 18, 14, 29, 23, 115],⟨areaIndex (1,2,7),true,(62473/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,2,3, true⟩,[76, 92, 19, 15, 23, 107],⟨areaIndex (2,3,7),false,(481001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,2,4, true⟩,[77, 93, 20, 16, 28, 23, 56],⟨areaIndex (2,4,7),false,(38653/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 7,3,5, true⟩,[78, 94, 21, 17, 78],⟨areaIndex (3,5,7),false,(17443/50000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 7,3,9, false⟩,[79, 95, 22, 18, 79],⟨areaIndex (3,7,9),false,(1129/2500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[80, 29, 9, 68, 34, 28, 120],⟨areaIndex (1,2,8),true,(48109/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,5,9, true⟩,[81, 30, 10, 69, 81],⟨areaIndex (5,8,9),false,(59379/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[2, 24, 11, 14, 43, 134],⟨areaIndex (0,3,8),true,(5201/25000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,9, true⟩,[3, 25, 12, 15, 93, 21],⟨areaIndex (0,8,9),false,(19041/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,3,4, false⟩,[4, 26, 13, 16, 11, 109],⟨areaIndex (3,4,8),true,(48991/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,5,7, true⟩,[5, 27, 14, 17, 6, 101],⟨areaIndex (5,7,8),false,(167519/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (5,7,8),false,(167519/1000000)⟩, ⟨areaIndex (3,4,8),true,(48991/500000)⟩, ⟨areaIndex (0,8,9),false,(19041/40000)⟩,
   ⟨areaIndex (0,3,8),true,(5201/25000)⟩, ⟨areaIndex (5,8,9),false,(59379/125000)⟩, ⟨areaIndex (1,2,8),true,(48109/200000)⟩,
   ⟨areaIndex (3,7,9),false,(1129/2500)⟩, ⟨areaIndex (3,5,7),false,(17443/50000)⟩, ⟨areaIndex (2,4,7),false,(38653/125000)⟩,
   ⟨areaIndex (2,3,7),false,(481001/1000000)⟩, ⟨areaIndex (1,2,7),true,(62473/250000)⟩, ⟨areaIndex (0,7,9),true,(64507/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 50,[132, 18],⟨areaIndex (0,3,9),true,(710237/1000000)⟩⟩, .regular ⟨.polynomial 0,[19, 57],⟨areaIndex (3,5,9),true,(369541/500000)⟩⟩,
   .regular ⟨.polynomial 51,[14, 49, 22],⟨areaIndex (0,2,3),true,(754523/1000000)⟩⟩, .regular ⟨.polynomial 52,[8, 127, 121],⟨areaIndex (1,2,3),true,(85309/200000)⟩⟩,
   .regular ⟨.polynomial 53,[122, 55, 5],⟨areaIndex (2,3,4),true,(164541/500000)⟩⟩, .regular ⟨.polynomial 54,[14, 123, 23],⟨areaIndex (2,7,8),false,(138807/500000)⟩⟩,
   .regular ⟨.polynomial 55,[7, 21, 109],⟨areaIndex (3,4,9),true,(57183/200000)⟩⟩, .regular ⟨.polynomial 56,[34, 67, 109],⟨areaIndex (4,5,9),true,(210513/500000)⟩⟩,
   .regular ⟨.polynomial 57,[64, 110, 36],⟨areaIndex (5,8,9),true,(181753/500000)⟩⟩, .regular ⟨.polynomial 5,[12, 20, 8, 141, 11],⟨areaIndex (0,3,7),true,(195141/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[44, 127, 136, 130, 103],⟨areaIndex (2,5,9),true,(20929/125000)⟩⟩, .regular ⟨.polynomial 58,[8, 29, 1, 129, 20],⟨areaIndex (0,3,8),true,(26361/125000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(26361/125000)⟩, ⟨areaIndex (2,5,9),true,(20929/125000)⟩, ⟨areaIndex (0,3,7),true,(195141/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(181753/500000)⟩, ⟨areaIndex (4,5,9),true,(210513/500000)⟩, ⟨areaIndex (3,4,9),true,(57183/200000)⟩,
   ⟨areaIndex (2,7,8),false,(138807/500000)⟩, ⟨areaIndex (2,3,4),true,(164541/500000)⟩, ⟨areaIndex (1,2,3),true,(85309/200000)⟩,
   ⟨areaIndex (0,2,3),true,(754523/1000000)⟩, ⟨areaIndex (3,5,9),true,(369541/500000)⟩, ⟨areaIndex (0,3,9),true,(710237/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 59,[0, 129, 11, 130, 110],⟨areaIndex (3,8,9),true,(1503/15625)⟩⟩, .regular ⟨.polynomial 7,[3, 0, 12, 31, 19],⟨areaIndex (0,3,8),true,(53793/250000)⟩⟩,
   .regular ⟨.polynomial 9,[10, 12, 139, 131, 47],⟨areaIndex (1,3,9),true,(433143/1000000)⟩⟩, .regular ⟨.polynomial 10,[140, 8, 0, 129, 101],⟨areaIndex (1,3,4),true,(347807/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 34, 134, 29, 25],⟨areaIndex (3,4,8),true,(102917/1000000)⟩⟩, .regular ⟨.polynomial 61,[137, 35, 135, 42, 26],⟨areaIndex (3,5,8),true,(241249/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[136, 16, 135, 0, 51],⟨areaIndex (3,8,9),true,(100519/1000000)⟩⟩, .regular ⟨.polynomial 11,[163, 139, 89, 53, 111],⟨areaIndex (0,2,5),true,(7643/62500)⟩⟩,
   .regular ⟨.polynomial 63,[0, 134, 157, 140, 52],⟨areaIndex (0,3,5),true,(131649/1000000)⟩⟩, .regular ⟨.polynomial 64,[1, 19, 0, 10, 54],⟨areaIndex (0,5,9),true,(2479/20000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 78, 156, 4, 29],⟨areaIndex (0,5,8),true,(110293/1000000)⟩⟩, .regular ⟨.polynomial 66,[57, 21, 148, 12, 56],⟨areaIndex (1,5,9),true,(456141/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(456141/1000000)⟩, ⟨areaIndex (0,5,8),true,(110293/1000000)⟩, ⟨areaIndex (0,5,9),true,(2479/20000)⟩,
   ⟨areaIndex (0,3,5),true,(131649/1000000)⟩, ⟨areaIndex (0,2,5),true,(7643/62500)⟩, ⟨areaIndex (3,8,9),true,(100519/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(241249/1000000)⟩, ⟨areaIndex (3,4,8),true,(102917/1000000)⟩, ⟨areaIndex (1,3,4),true,(347807/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(433143/1000000)⟩, ⟨areaIndex (0,3,8),true,(53793/250000)⟩, ⟨areaIndex (3,8,9),true,(1503/15625)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 15,[144, 126, 13, 49, 110],⟨areaIndex (2,5,7),true,(150503/1000000)⟩⟩, .regular ⟨.polynomial 67,[15, 0, 159, 45, 32],⟨areaIndex (0,2,7),true,(23807/125000)⟩⟩,
   .regular ⟨.polynomial 68,[0, 44, 158, 46, 20],⟨areaIndex (0,3,7),true,(26159/125000)⟩⟩, .regular ⟨.polynomial 69,[0, 129, 161, 56, 34],⟨areaIndex (0,7,9),true,(37937/250000)⟩⟩,
   .regular ⟨.polynomial 70,[38, 41, 151, 48, 36],⟨areaIndex (1,3,7),true,(117197/500000)⟩⟩, .regular ⟨.polynomial 71,[131, 26, 50, 8, 18, 2, 125],⟨areaIndex (2,5,7),true,(152213/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[52, 2, 133, 164, 22, 162, 34],⟨areaIndex (0,4,7),true,(161641/1000000)⟩⟩, .regular ⟨.polynomial 26,[165, 155, 163, 156, 8, 2, 31],⟨areaIndex (0,1,3),true,(16731/25000)⟩⟩,
   .regular ⟨.polynomial 29,[50, 12, 164, 152, 18, 2, 48],⟨areaIndex (0,3,7),true,(212767/1000000)⟩⟩, .regular ⟨.polynomial 73,[17, 3, 46, 67, 156, 153, 65],⟨areaIndex (1,3,7),true,(135433/500000)⟩⟩,
   .regular ⟨.polynomial 32,[2, 136, 0, 12, 1, 10, 120],⟨areaIndex (0,1,7),true,(60133/250000)⟩⟩, .regular ⟨.polynomial 34,[53, 13, 167, 33, 21, 137, 39],⟨areaIndex (0,3,7),true,(215623/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(215623/1000000)⟩, ⟨areaIndex (0,1,7),true,(60133/250000)⟩, ⟨areaIndex (1,3,7),true,(135433/500000)⟩,
   ⟨areaIndex (0,3,7),true,(212767/1000000)⟩, ⟨areaIndex (0,1,3),true,(16731/25000)⟩, ⟨areaIndex (0,4,7),true,(161641/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(152213/1000000)⟩, ⟨areaIndex (1,3,7),true,(117197/500000)⟩, ⟨areaIndex (0,7,9),true,(37937/250000)⟩,
   ⟨areaIndex (0,3,7),true,(26159/125000)⟩, ⟨areaIndex (0,2,7),true,(23807/125000)⟩, ⟨areaIndex (2,5,7),true,(150503/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 38,[32, 27, 161, 151, 70, 17, 69],⟨areaIndex (1,8,9),true,(297603/1000000)⟩⟩, .regular ⟨.polynomial 74,[2, 6, 160],⟨areaIndex (0,1,4),true,(495173/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[2, 10, 67],⟨areaIndex (0,3,9),true,(727337/1000000)⟩⟩, .regular ⟨.polynomial 76,[25, 135, 20],⟨areaIndex (0,8,9),false,(465311/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[164, 3, 21],⟨areaIndex (1,3,9),true,(245561/500000)⟩⟩, .regular ⟨.polynomial 77,[24, 22, 144],⟨areaIndex (3,4,9),true,(74109/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,0,4, true⟩,[142, 8, 6, 7, 4, 183],⟨areaIndex (0,4,7),true,(83499/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[142, 166, 0, 8, 4, 2, 1],⟨areaIndex (3,7,9),true,(50717/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,0,8, false⟩,[140, 0, 16, 8, 30, 4],⟨areaIndex (0,7,8),false,(45681/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(45681/500000)⟩, ⟨areaIndex (3,7,9),true,(50717/125000)⟩, ⟨areaIndex (0,4,7),true,(83499/500000)⟩,
   ⟨areaIndex (3,4,9),true,(74109/250000)⟩, ⟨areaIndex (1,3,9),true,(245561/500000)⟩, ⟨areaIndex (0,8,9),false,(465311/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(727337/1000000)⟩, ⟨areaIndex (0,1,4),true,(495173/1000000)⟩, ⟨areaIndex (1,8,9),true,(297603/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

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
  exact false_of_endpoints (l := 177) (u := 0)
    (index := areaIndex (0,7,8)) (low := (93/1000))
    (high := (45681/500000)) hb11
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpmmStage0
