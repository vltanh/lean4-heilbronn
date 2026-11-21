module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmpmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpmpStage0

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
   Bracket.fact (5,7,9) true, Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false,
   Bracket.fact (0,8,9) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(540414221/781250000)⟩, ⟨areaIndex (3,8,9),false,(527566851/2500000000)⟩, ⟨areaIndex (3,5,9),false,(200456361/250000000)⟩,
   ⟨areaIndex (3,5,8),false,(2265873/5000000)⟩, ⟨areaIndex (3,4,9),false,(109668393009/250000000000)⟩, ⟨areaIndex (2,5,9),false,(63746749747/125000000000)⟩,
   ⟨areaIndex (2,3,5),false,(943141939/1000000000)⟩, ⟨areaIndex (2,3,4),false,(104280653/200000000)⟩, ⟨areaIndex (1,5,9),false,(22137900837/25000000000)⟩,
   ⟨areaIndex (1,4,5),false,(37137/50000)⟩, ⟨areaIndex (1,3,9),false,(66944757933/100000000000)⟩, ⟨areaIndex (1,3,5),false,(197343269/200000000)⟩,
   ⟨areaIndex (1,2,9),false,(2289087671/15625000000)⟩, ⟨areaIndex (1,2,3),false,(83680727/125000000)⟩, ⟨areaIndex (0,8,9),false,(31175222189/62500000000)⟩,
   ⟨areaIndex (0,4,9),false,(5104110731/6250000000)⟩, ⟨areaIndex (0,3,9),false,(390501/500000)⟩, ⟨areaIndex (0,2,8),false,(297510914451/500000000000)⟩,
   ⟨areaIndex (0,2,3),false,(8905554663/10000000000)⟩, ⟨areaIndex (0,1,4),false,(3320462551/5000000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(23293040799/62500000000)⟩,
   ⟨areaIndex (4,5,8),true,(40101675117/250000000000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(318011/500000)⟩, ⟨areaIndex (3,5,7),true,(207777/1000000)⟩, ⟨areaIndex (3,4,9),true,(279/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(5824468271/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(232491/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(83451/100000)⟩, ⟨areaIndex (1,4,9),true,(19132560051/62500000000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(41166989297/100000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83451/100000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(3487500741/20000000000)⟩,
   ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,9),true,(55573271723/125000000000)⟩,
   ⟨areaIndex (0,4,8),true,(55401535067/250000000000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(22634822187/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(10456595467/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (540414221/781250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (527566851/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,5,8) true false
      [((-1),[11]), ((-1),[5, 10]), ((1),[5]), ((1),[3, 10])] (2265873/5000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (63746749747/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (104280653/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (22137900837/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (2289087671/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (23293040799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (4,5,8) true true
      [((1),[4, 11]), ((1),[5, 10]), ((-1),[4, 5]), ((-1),[10])] (40101675117/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (318011/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (19132560051/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (41166989297/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (83451/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (3487500741/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (22634822187/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10456595467/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨3,0,1,2,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,1,2,5,9⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨5,2,4,7,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 0 1 2 3 5 7

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 9 1 3 4 7

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 9 1 3 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 3 2 5 7 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 4 0 7 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 3 4 5 8 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 4 2 5 7 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 2 4 8 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 4 7 1 2 3 5

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 5 9 1 2 3 8

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .six 5 9 2 3 7 8

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .six 7 8 0 3 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 1 2 3 5

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 8 9 2 3 4 5

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (0,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (0,7,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (1,2,3,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (1,3,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,3,4,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (2,5,7,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def terms35 : SignedPoly := [((1),[(0,5,9),(2,5,9)]), ((1023/1000),[(0,5,9)]), ((1023/1000),[(0,2,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms36 : SignedPoly := [((1),[(0,5,9),(0,8,9)]), ((1023/1000),[(0,5,9)]), ((-1023/1000),[(0,5,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 0) (b := 5) (c := 4) (d := 8) (e := 9) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 2 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (1,2,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (1,4,5) 7

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,3,5) 8

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .fan (2,5,9) 7

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨3,2,4,7,8⟩

def clause53 : Clause := [(relation53.index facts true).getD []]

def relation54 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .plucker ⟨7,1,2,3,4⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨8,1,2,3,5⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .six 1 3 0 5 7 8

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 1 7 2 3 4 5

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 2 5 0 1 3 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 5 0 3 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 2 5 0 4 7 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 2 5 1 3 4 7

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 2 5 1 3 7 9

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 4 8 1 2 3 5

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .six 4 8 2 3 5 9

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .six 8 9 2 3 4 7

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,1,3,7)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (0,3,7,9)

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .affine (1,5,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,4,5,7)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (3,4,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def relation74 : Relation := .fan (0,8,9) 7

def clause74 : Clause := [(relation74.index facts false).getD []]

def relation75 : Relation := .fan (2,3,7) 8

def clause75 : Clause := [(relation75.index facts true).getD []]

def relation76 : Relation := .fan (2,4,5) 7

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨3,0,2,8,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .plucker ⟨5,1,2,3,4⟩

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .plucker ⟨7,0,2,3,9⟩

def clause80 : Clause := [(relation80.index facts false).getD []]

def relation81 : Relation := .six 1 3 0 7 8 9

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 2 5 1 3 7 8

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .affine (0,1,7,8)

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .affine (0,2,3,7)

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .affine (1,2,5,9)

def clause85 : Clause := [(relation85.index facts false).getD []]

def relation86 : Relation := .affine (2,3,5,7)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .affine (2,3,5,9)

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .affine (3,5,7,9)

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .fan (0,2,3) 7

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (0,2,8) 7

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .fan (2,5,8) 7

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,0,1,2,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨3,0,2,7,8⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨3,0,2,7,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def relation95 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause95 : Clause := [(relation95.index facts false).getD []]

def relation96 : Relation := .plucker ⟨8,0,2,3,7⟩

def clause96 : Clause := [(relation96.index facts false).getD []]

def relation97 : Relation := .six 0 7 4 5 8 9

def clause97 : Clause := [(relation97.index facts true).getD []]

def relation98 : Relation := .six 0 8 1 2 5 7

def clause98 : Clause := [(relation98.index facts true).getD []]

def relation99 : Relation := .six 0 8 2 3 5 7

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .six 3 9 0 1 2 5

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .six 4 5 0 1 3 7

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .six 8 9 0 1 2 3

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .six 8 9 1 3 4 5

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .affine (0,1,2,7)

def clause104 : Clause := [(relation104.index facts true).getD []]

def relation105 : Relation := .affine (1,4,5,7)

def clause105 : Clause := [(relation105.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation95 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[60, 50, 59, 57, 17],⟨areaIndex (0,3,7),true,(24601/200000)⟩⟩, .regular ⟨.polynomial 1,[61, 50, 59, 0, 17],⟨areaIndex (0,2,7),true,(97287/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[56, 51, 55, 52, 16],⟨areaIndex (0,4,7),true,(7763/62500)⟩⟩, .regular ⟨.polynomial 3,[66, 41, 63, 47, 16],⟨areaIndex (0,3,8),true,(38629/250000)⟩⟩,
   .regular ⟨.polynomial 4,[49, 42, 48, 44, 7],⟨areaIndex (1,2,3),true,(171257/500000)⟩⟩, .regular ⟨.polynomial 4,[50, 43, 49, 45, 18],⟨areaIndex (3,5,8),true,(231861/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 33, 51, 43, 12],⟨areaIndex (1,3,9),true,(313267/1000000)⟩⟩, .regular ⟨.polynomial 6,[52, 36, 0, 39, 9],⟨areaIndex (1,3,4),true,(326707/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[48, 37, 45, 40, 10],⟨areaIndex (2,3,4),true,(301159/1000000)⟩⟩, .regular ⟨.polynomial 8,[64, 36, 60, 41, 9],⟨areaIndex (0,3,5),true,(6151/50000)⟩⟩,
   .regular ⟨.polynomial 9,[57, 38, 55, 45, 16],⟨areaIndex (1,5,7),true,(120703/1000000)⟩⟩, .regular ⟨.polynomial 10,[58, 38, 56, 45, 17],⟨areaIndex (1,5,9),true,(45557/125000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(45557/125000)⟩, ⟨areaIndex (1,5,7),true,(120703/1000000)⟩, ⟨areaIndex (0,3,5),true,(6151/50000)⟩,
   ⟨areaIndex (2,3,4),true,(301159/1000000)⟩, ⟨areaIndex (1,3,4),true,(326707/1000000)⟩, ⟨areaIndex (1,3,9),true,(313267/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(231861/1000000)⟩, ⟨areaIndex (1,2,3),true,(171257/500000)⟩, ⟨areaIndex (0,3,8),true,(38629/250000)⟩,
   ⟨areaIndex (0,4,7),true,(7763/62500)⟩, ⟨areaIndex (0,2,7),true,(97287/1000000)⟩, ⟨areaIndex (0,3,7),true,(24601/200000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[52, 33, 47, 39, 17],⟨areaIndex (3,5,7),true,(268169/1000000)⟩⟩, .regular ⟨.polynomial 12,[49, 34, 48, 36, 18],⟨areaIndex (4,5,7),true,(152759/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[51, 37, 48, 43, 16],⟨areaIndex (2,4,9),true,(70153/500000)⟩⟩, .regular ⟨.polynomial 14,[2, 79, 50, 78, 54, 77, 21],⟨areaIndex (0,1,7),true,(47599/500000)⟩⟩,
   .regular ⟨.polynomial 15,[8, 65, 47, 77, 58, 72, 31],⟨areaIndex (1,3,7),true,(71033/500000)⟩⟩, .regular ⟨.polynomial 16,[9, 65, 47, 78, 61, 70, 33],⟨areaIndex (1,4,8),true,(191213/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 11, 39, 13, 52, 1, 29],⟨areaIndex (2,7,9),true,(50989/500000)⟩⟩, .regular ⟨.polynomial 18,[69, 60, 67, 61, 68, 1, 38],⟨areaIndex (7,8,9),true,(54359/500000)⟩⟩,
   .regular ⟨.polynomial 19,[44, 57, 42, 60, 43, 58, 27],⟨areaIndex (5,8,9),true,(60983/250000)⟩⟩, .regular ⟨.polynomial 20,[56, 50, 42, 12, 2, 53, 26],⟨areaIndex (3,4,7),true,(31099/250000)⟩⟩,
   .regular ⟨.polynomial 21,[44, 62, 55, 54, 7, 16, 24],⟨areaIndex (2,4,8),true,(148149/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 9, 63, 65, 70, 1, 34],⟨areaIndex (2,4,7),true,(2401/15625)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2401/15625)⟩, ⟨areaIndex (2,4,8),true,(148149/1000000)⟩, ⟨areaIndex (3,4,7),true,(31099/250000)⟩,
   ⟨areaIndex (5,8,9),true,(60983/250000)⟩, ⟨areaIndex (7,8,9),true,(54359/500000)⟩, ⟨areaIndex (2,7,9),true,(50989/500000)⟩,
   ⟨areaIndex (1,4,8),true,(191213/1000000)⟩, ⟨areaIndex (1,3,7),true,(71033/500000)⟩, ⟨areaIndex (0,1,7),true,(47599/500000)⟩,
   ⟨areaIndex (2,4,9),true,(70153/500000)⟩, ⟨areaIndex (4,5,7),true,(152759/1000000)⟩, ⟨areaIndex (3,5,7),true,(268169/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[19, 3, 62, 12, 68, 58, 26],⟨areaIndex (1,2,8),true,(178831/1000000)⟩⟩, .regular ⟨.polynomial 24,[64, 4, 51, 59, 63, 46, 27],⟨areaIndex (2,7,8),true,(16003/125000)⟩⟩,
   .regular ⟨.polynomial 25,[16, 6, 53, 76, 77, 52, 42],⟨areaIndex (5,7,8),true,(126083/1000000)⟩⟩, .regular ⟨.polynomial 26,[22, 6, 72, 60, 74, 52, 33],⟨areaIndex (1,8,9),true,(188069/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[60, 61, 64, 53, 68, 50, 35],⟨areaIndex (5,8,9),true,(248371/1000000)⟩⟩, .regular ⟨.polynomial 28,[27, 79, 3],⟨areaIndex (0,2,8),true,(318311/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[80, 79, 10],⟨areaIndex (0,8,9),true,(147359/500000)⟩⟩, .regular ⟨.polynomial 30,[6, 75, 69],⟨areaIndex (1,2,3),true,(364831/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[76, 4, 57],⟨areaIndex (1,3,9),true,(374069/1000000)⟩⟩, .regular ⟨.polynomial 32,[71, 10, 63],⟨areaIndex (2,3,4),true,(334149/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[69, 8, 7],⟨areaIndex (2,5,8),true,(347107/1000000)⟩⟩, .regular ⟨.polynomial 34,[70, 16, 56],⟨areaIndex (2,5,9),true,(143989/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(143989/500000)⟩, ⟨areaIndex (2,5,8),true,(347107/1000000)⟩, ⟨areaIndex (2,3,4),true,(334149/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(374069/1000000)⟩, ⟨areaIndex (1,2,3),true,(364831/1000000)⟩, ⟨areaIndex (0,8,9),true,(147359/500000)⟩,
   ⟨areaIndex (0,2,8),true,(318311/1000000)⟩, ⟨areaIndex (5,8,9),true,(248371/1000000)⟩, ⟨areaIndex (1,8,9),true,(188069/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(126083/1000000)⟩, ⟨areaIndex (2,7,8),true,(16003/125000)⟩, ⟨areaIndex (1,2,8),true,(178831/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.support 35 ⟨areaIndex (0,5,9), areaIndex (2,5,9), areaIndex (0,2,5), (1023/1000)⟩ [87, 41] ⟨areaIndex (0,2,5),true,(34979/250000)⟩, .support 36 ⟨areaIndex (0,5,9), areaIndex (0,8,9), areaIndex (0,5,8), (1023/1000)⟩ [88, 51] ⟨areaIndex (0,5,8),true,(71481/500000)⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(364831/1000000)⟩⟩, .regular ⟨.polynomial 38,[71],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 39,[6],⟨areaIndex (2,4,5),false,(665851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[60, 83, 38, 25, 11, 16, 18],⟨areaIndex (2,7,8),true,(177717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[61, 84, 39, 26, 98, 9, 71],⟨areaIndex (3,7,9),true,(177449/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[62, 85, 40, 27, 12, 15, 65],⟨areaIndex (7,8,9),true,(139029/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,4,5, false⟩,[61, 2, 94, 42, 99, 80, 68],⟨areaIndex (4,5,7),true,(2027/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[61, 70, 14, 41, 109, 13, 91],⟨areaIndex (1,2,8),true,(195577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[60, 2, 95, 96, 42, 102],⟨areaIndex (0,3,7),true,(79101/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[61, 3, 96, 97, 63, 48],⟨areaIndex (3,7,9),false,(264559/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),false,(264559/500000)⟩, ⟨areaIndex (0,3,7),true,(79101/500000)⟩, ⟨areaIndex (1,2,8),true,(195577/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(2027/12500)⟩, ⟨areaIndex (7,8,9),true,(139029/1000000)⟩, ⟨areaIndex (3,7,9),true,(177449/500000)⟩,
   ⟨areaIndex (2,7,8),true,(177717/1000000)⟩, ⟨areaIndex (2,4,5),false,(665851/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(364831/1000000)⟩, ⟨areaIndex (0,5,8),true,(71481/500000)⟩, ⟨areaIndex (0,2,5),true,(34979/250000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[61, 86, 92, 2, 91, 84, 80],⟨areaIndex (4,5,8),true,(37789/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[58, 4, 38, 91, 17, 15, 89],⟨areaIndex (2,3,7),true,(201749/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[59, 5, 39, 92, 4, 27, 15],⟨areaIndex (2,7,8),true,(36683/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[60, 6, 40, 93, 95, 81, 45],⟨areaIndex (3,7,8),true,(110387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[59, 82, 29, 90, 13, 97, 95],⟨areaIndex (1,5,8),true,(506637/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[13, 40, 88, 3, 14, 98],⟨areaIndex (1,5,7),true,(38687/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,3, true⟩,[14, 41, 89, 4, 14],⟨areaIndex (2,3,7),false,(545831/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,4, true⟩,[15, 42, 90, 5, 21, 14],⟨areaIndex (2,4,7),false,(183223/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[16, 43, 91, 6, 93, 20],⟨areaIndex (2,7,9),true,(8603/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[17, 44, 92, 7, 17],⟨areaIndex (3,5,7),false,(205251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[18, 52, 23, 96, 18],⟨areaIndex (2,5,8),false,(582139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,3,4, false⟩,[19, 53, 24, 97, 25, 91],⟨areaIndex (3,4,8),true,(23739/250000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,4,8),true,(23739/250000)⟩, ⟨areaIndex (2,5,8),false,(582139/1000000)⟩, ⟨areaIndex (3,5,7),false,(205251/500000)⟩,
   ⟨areaIndex (2,7,9),true,(8603/62500)⟩, ⟨areaIndex (2,4,7),false,(183223/500000)⟩, ⟨areaIndex (2,3,7),false,(545831/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(38687/200000)⟩, ⟨areaIndex (1,5,8),true,(506637/1000000)⟩, ⟨areaIndex (3,7,8),true,(110387/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(36683/200000)⟩, ⟨areaIndex (2,3,7),true,(201749/500000)⟩, ⟨areaIndex (4,5,8),true,(37789/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,7), 8,5,7, true⟩,[5, 8, 9, 98, 95, 2],⟨areaIndex (5,7,8),false,(119367/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[66, 82, 4, 96, 27, 93, 90],⟨areaIndex (3,4,7),true,(34179/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,4,8, true⟩,[67, 83, 5, 97, 39, 13, 84],⟨areaIndex (4,7,8),true,(128953/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[67, 85, 88, 3, 103, 99, 27],⟨areaIndex (2,5,8),true,(441369/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[68, 86, 89, 4, 14, 40, 7],⟨areaIndex (2,7,8),true,(49351/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,9), 8,1,2, false⟩,[67, 36, 90, 59, 33, 26, 111],⟨areaIndex (1,2,8),true,(208729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[18, 22, 91, 14, 19, 122],⟨areaIndex (0,3,8),true,(172591/1000000)⟩⟩, .regular ⟨.polynomial 40,[117, 15],⟨areaIndex (0,2,3),true,(710237/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[118, 16],⟨areaIndex (0,3,9),true,(710237/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 113, 107],⟨areaIndex (1,2,3),true,(394729/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[112, 16, 25],⟨areaIndex (1,4,5),true,(89719/200000)⟩⟩, .regular ⟨.polynomial 44,[109, 48, 11],⟨areaIndex (2,3,4),true,(67221/200000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(67221/200000)⟩, ⟨areaIndex (1,4,5),true,(89719/200000)⟩, ⟨areaIndex (1,2,3),true,(394729/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(710237/1000000)⟩, ⟨areaIndex (0,2,3),true,(710237/1000000)⟩, ⟨areaIndex (0,3,8),true,(172591/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(208729/1000000)⟩, ⟨areaIndex (2,7,8),true,(49351/250000)⟩, ⟨areaIndex (2,5,8),true,(441369/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(128953/1000000)⟩, ⟨areaIndex (3,4,7),true,(34179/200000)⟩, ⟨areaIndex (5,7,8),false,(119367/500000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 45,[32, 110, 8],⟨areaIndex (3,5,8),false,(372631/1000000)⟩⟩, .regular ⟨.polynomial 46,[108, 16, 94],⟨areaIndex (2,5,9),true,(5057/15625)⟩⟩,
   .regular ⟨.polynomial 47,[7, 123, 5, 124, 88],⟨areaIndex (0,3,7),true,(164599/1000000)⟩⟩, .regular ⟨.polynomial 48,[7, 110, 38, 25, 35],⟨areaIndex (0,2,7),true,(135069/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[6, 111, 37, 26, 36],⟨areaIndex (1,2,7),true,(25347/125000)⟩⟩, .regular ⟨.polynomial 50,[5, 3, 114, 113, 37],⟨areaIndex (2,4,9),true,(16761/100000)⟩⟩,
   .regular ⟨.polynomial 51,[3, 103, 9, 26, 30],⟨areaIndex (0,3,8),true,(177103/1000000)⟩⟩, .regular ⟨.polynomial 52,[9, 111, 124, 7, 39],⟨areaIndex (1,3,4),true,(87429/250000)⟩⟩,
   .regular ⟨.polynomial 4,[125, 118, 124, 120, 7],⟨areaIndex (1,2,3),true,(104137/250000)⟩⟩, .regular ⟨.polynomial 5,[0, 108, 126, 118, 41],⟨areaIndex (1,3,9),true,(188833/500000)⟩⟩,
   .regular ⟨.polynomial 53,[10, 30, 120, 20, 27],⟨areaIndex (3,4,8),true,(9709/100000)⟩⟩, .regular ⟨.polynomial 54,[145, 9, 134, 44, 91],⟨areaIndex (0,2,5),true,(74469/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(74469/500000)⟩, ⟨areaIndex (3,4,8),true,(9709/100000)⟩, ⟨areaIndex (1,3,9),true,(188833/500000)⟩,
   ⟨areaIndex (1,2,3),true,(104137/250000)⟩, ⟨areaIndex (1,3,4),true,(87429/250000)⟩, ⟨areaIndex (0,3,8),true,(177103/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(16761/100000)⟩, ⟨areaIndex (1,2,7),true,(25347/125000)⟩, ⟨areaIndex (0,2,7),true,(135069/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(164599/1000000)⟩, ⟨areaIndex (2,5,9),true,(5057/15625)⟩, ⟨areaIndex (3,5,8),false,(372631/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[0, 116, 139, 124, 43],⟨areaIndex (0,3,5),true,(137359/1000000)⟩⟩, .regular ⟨.polynomial 11,[125, 106, 120, 112, 27],⟨areaIndex (2,5,9),true,(333151/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[9, 24, 128, 36, 30],⟨areaIndex (1,3,7),true,(196969/1000000)⟩⟩, .regular ⟨.polynomial 57,[37, 108, 122, 44, 29],⟨areaIndex (2,7,9),true,(21477/125000)⟩⟩,
   .regular ⟨.polynomial 58,[132, 24, 35, 126, 15],⟨areaIndex (1,2,8),true,(1183/5000)⟩⟩, .regular ⟨.polynomial 59,[141, 133, 139, 134, 51, 2, 28],⟨areaIndex (0,1,3),true,(479267/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[18, 36, 122, 13, 130, 132, 49],⟨areaIndex (1,3,7),true,(242519/1000000)⟩⟩, .regular ⟨.polynomial 19,[42, 128, 113, 131, 114, 129, 98],⟨areaIndex (5,8,9),true,(124511/500000)⟩⟩,
   .regular ⟨.polynomial 61,[2, 127, 1, 8, 17, 53, 52],⟨areaIndex (0,1,7),true,(77587/500000)⟩⟩, .regular ⟨.polynomial 62,[41, 9, 143, 133, 14, 128, 34],⟨areaIndex (0,3,7),true,(47463/250000)⟩⟩,
   .regular ⟨.polynomial 63,[31, 10, 144, 130, 148, 129, 35],⟨areaIndex (0,4,7),true,(71339/500000)⟩⟩, .regular ⟨.polynomial 64,[15, 130, 33, 56, 137, 135, 54],⟨areaIndex (1,3,7),true,(129519/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(129519/500000)⟩, ⟨areaIndex (0,4,7),true,(71339/500000)⟩, ⟨areaIndex (0,3,7),true,(47463/250000)⟩,
   ⟨areaIndex (0,1,7),true,(77587/500000)⟩, ⟨areaIndex (5,8,9),true,(124511/500000)⟩, ⟨areaIndex (1,3,7),true,(242519/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(479267/1000000)⟩, ⟨areaIndex (1,2,8),true,(1183/5000)⟩, ⟨areaIndex (2,7,9),true,(21477/125000)⟩,
   ⟨areaIndex (1,3,7),true,(196969/1000000)⟩, ⟨areaIndex (2,5,9),true,(333151/1000000)⟩, ⟨areaIndex (0,3,5),true,(137359/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 65,[0, 10, 53, 57, 14, 131, 56],⟨areaIndex (1,7,9),true,(2213/8000)⟩⟩, .regular ⟨.polynomial 21,[119, 137, 130, 129, 19, 91, 99],⟨areaIndex (2,4,8),true,(39011/250000)⟩⟩,
   .regular ⟨.polynomial 22,[17, 53, 138, 140, 59, 36, 109],⟨areaIndex (2,4,7),true,(105149/500000)⟩⟩, .regular ⟨.polynomial 66,[18, 50, 144, 1, 60, 16, 59],⟨areaIndex (1,4,8),true,(1347/5000)⟩⟩,
   .regular ⟨.polynomial 67,[140, 122, 14, 17, 137, 51, 102],⟨areaIndex (2,4,8),true,(31809/200000)⟩⟩, .regular ⟨.polynomial 26,[20, 9, 146, 134, 62, 126, 61],⟨areaIndex (1,8,9),true,(237341/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[40, 135, 3, 127, 52, 124, 109],⟨areaIndex (7,8,9),true,(139961/1000000)⟩⟩, .regular ⟨.polynomial 69,[10, 9, 7],⟨areaIndex (0,1,3),true,(18877/31250)⟩⟩,
   .regular ⟨.polynomial 28,[28, 154, 39],⟨areaIndex (0,2,8),true,(425473/1000000)⟩⟩, .regular ⟨.polynomial 70,[11, 121, 154],⟨areaIndex (3,7,9),false,(9963/20000)⟩⟩,
   .regular ⟨.polynomial 29,[156, 155, 3],⟨areaIndex (0,8,9),true,(325961/1000000)⟩⟩, .regular ⟨.polynomial 30,[18, 151, 145],⟨areaIndex (1,2,3),true,(2113/5000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(2113/5000)⟩, ⟨areaIndex (0,8,9),true,(325961/1000000)⟩, ⟨areaIndex (3,7,9),false,(9963/20000)⟩,
   ⟨areaIndex (0,2,8),true,(425473/1000000)⟩, ⟨areaIndex (0,1,3),true,(18877/31250)⟩, ⟨areaIndex (7,8,9),true,(139961/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(237341/1000000)⟩, ⟨areaIndex (2,4,8),true,(31809/200000)⟩, ⟨areaIndex (1,4,8),true,(1347/5000)⟩,
   ⟨areaIndex (2,4,7),true,(105149/500000)⟩, ⟨areaIndex (2,4,8),true,(39011/250000)⟩, ⟨areaIndex (1,7,9),true,(2213/8000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 31,[152, 6, 133],⟨areaIndex (1,3,9),true,(423341/1000000)⟩⟩, .regular ⟨.polynomial 71,[55, 12, 130],⟨areaIndex (1,5,9),true,(28153/50000)⟩⟩,
   .regular ⟨.polynomial 32,[148, 9, 27],⟨areaIndex (2,3,4),true,(69827/200000)⟩⟩, .regular ⟨.polynomial 72,[12, 146, 66],⟨areaIndex (2,4,5),true,(232729/500000)⟩⟩,
   .regular ⟨.polynomial 34,[147, 24, 133],⟨areaIndex (2,5,9),true,(44727/125000)⟩⟩, .regular ⟨.polynomial 73,[30, 138, 135],⟨areaIndex (3,4,9),true,(28309/100000)⟩⟩,
   .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,5),true,(2113/5000)⟩⟩, .regular ⟨.polynomial 39,[4],⟨areaIndex (2,4,5),false,(130173/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[136, 20, 22, 23, 171, 45, 148],⟨areaIndex (4,5,7),true,(87441/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[136, 159, 22, 24, 12, 28, 16],⟨areaIndex (2,7,8),true,(106509/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[137, 160, 23, 25, 49, 9, 4],⟨areaIndex (3,7,9),true,(4663/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[138, 161, 24, 26, 12, 17, 141],⟨areaIndex (7,8,9),true,(31327/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(31327/200000)⟩, ⟨areaIndex (3,7,9),true,(4663/12500)⟩, ⟨areaIndex (2,7,8),true,(106509/500000)⟩,
   ⟨areaIndex (4,5,7),true,(87441/500000)⟩, ⟨areaIndex (2,4,5),false,(130173/200000)⟩, ⟨areaIndex (1,2,5),true,(2113/5000)⟩,
   ⟨areaIndex (3,4,9),true,(28309/100000)⟩, ⟨areaIndex (2,5,9),true,(44727/125000)⟩, ⟨areaIndex (2,4,5),true,(232729/500000)⟩,
   ⟨areaIndex (2,3,4),true,(69827/200000)⟩, ⟨areaIndex (1,5,9),true,(28153/50000)⟩, ⟨areaIndex (1,3,9),true,(423341/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[136, 1, 169, 26, 138, 157],⟨areaIndex (2,3,7),false,(27271/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[134, 159, 165, 32, 50, 9, 153],⟨areaIndex (4,5,8),true,(194141/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[131, 5, 68, 164, 14, 11, 162],⟨areaIndex (2,3,7),true,(427207/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[132, 6, 69, 165, 167, 40, 117],⟨areaIndex (3,7,8),true,(27863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[132, 145, 27, 70, 24, 2, 146],⟨areaIndex (4,7,8),true,(143121/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[85, 112, 160, 2, 10, 170],⟨areaIndex (1,5,7),true,(42103/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[86, 113, 161, 3, 163, 13],⟨areaIndex (2,7,9),true,(178071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[87, 114, 162, 4, 87],⟨areaIndex (3,5,7),false,(386793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[88, 122, 64, 166, 20, 13],⟨areaIndex (1,2,8),true,(248979/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[8, 5, 11, 167, 18, 67],⟨areaIndex (3,4,8),true,(50241/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[135, 151, 3, 165, 19, 162, 16],⟨areaIndex (3,4,7),true,(87187/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,1,5, true⟩,[135, 153, 156, 1, 176, 60, 21],⟨areaIndex (1,5,8),true,(556629/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(556629/1000000)⟩, ⟨areaIndex (3,4,7),true,(87187/500000)⟩, ⟨areaIndex (3,4,8),true,(50241/500000)⟩,
   ⟨areaIndex (1,2,8),true,(248979/1000000)⟩, ⟨areaIndex (3,5,7),false,(386793/1000000)⟩, ⟨areaIndex (2,7,9),true,(178071/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(42103/200000)⟩, ⟨areaIndex (4,7,8),true,(143121/1000000)⟩, ⟨areaIndex (3,7,8),true,(27863/250000)⟩,
   ⟨areaIndex (2,3,7),true,(427207/1000000)⟩, ⟨areaIndex (4,5,8),true,(194141/1000000)⟩, ⟨areaIndex (2,3,7),false,(27271/50000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[136, 154, 157, 2, 172, 20, 19],⟨areaIndex (2,5,8),true,(15053/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[137, 155, 158, 3, 10, 34, 6],⟨areaIndex (2,7,8),true,(5943/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[28, 14, 159, 10, 40, 65],⟨areaIndex (0,3,8),true,(97173/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[29, 15, 160, 11, 50, 187, 186],⟨areaIndex (0,5,8),true,(74281/500000)⟩⟩,
   .regular ⟨.polynomial 41,[186, 12],⟨areaIndex (0,3,9),true,(355651/500000)⟩⟩, .regular ⟨.polynomial 74,[187, 186, 17],⟨areaIndex (0,8,9),true,(68527/200000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 182, 176],⟨areaIndex (1,2,3),true,(434979/1000000)⟩⟩, .regular ⟨.polynomial 43,[181, 13, 22],⟨areaIndex (1,4,5),true,(478397/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[178, 39, 10],⟨areaIndex (2,3,4),true,(352527/1000000)⟩⟩, .regular ⟨.polynomial 45,[101, 179, 8],⟨areaIndex (3,5,8),false,(20769/62500)⟩⟩,
   .regular ⟨.polynomial 75,[180, 8, 18],⟨areaIndex (2,3,7),true,(110543/250000)⟩⟩, .regular ⟨.polynomial 76,[44, 178, 26],⟨areaIndex (2,4,5),true,(23909/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(23909/50000)⟩, ⟨areaIndex (2,3,7),true,(110543/250000)⟩, ⟨areaIndex (3,5,8),false,(20769/62500)⟩,
   ⟨areaIndex (2,3,4),true,(352527/1000000)⟩, ⟨areaIndex (1,4,5),true,(478397/1000000)⟩, ⟨areaIndex (1,2,3),true,(434979/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(68527/200000)⟩, ⟨areaIndex (0,3,9),true,(355651/500000)⟩, ⟨areaIndex (0,5,8),true,(74281/500000)⟩,
   ⟨areaIndex (0,3,8),true,(97173/500000)⟩, ⟨areaIndex (2,7,8),true,(5943/25000)⟩, ⟨areaIndex (2,5,8),true,(15053/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[179, 17, 165],⟨areaIndex (2,5,9),true,(364071/1000000)⟩⟩, .regular ⟨.polynomial 49,[6, 180, 30, 2, 105],⟨areaIndex (1,2,7),true,(125311/500000)⟩⟩,
   .regular ⟨.polynomial 77,[3, 1, 183, 181, 106],⟨areaIndex (2,7,9),true,(11689/62500)⟩⟩, .regular ⟨.polynomial 78,[12, 184, 10, 185, 165],⟨areaIndex (3,8,9),true,(5911/62500)⟩⟩,
   .regular ⟨.polynomial 51,[54, 0, 11, 24, 42],⟨areaIndex (0,3,8),true,(39037/200000)⟩⟩, .regular ⟨.polynomial 52,[10, 181, 194, 8, 109],⟨areaIndex (1,3,4),true,(46119/125000)⟩⟩,
   .regular ⟨.polynomial 4,[195, 188, 194, 190, 8],⟨areaIndex (1,2,3),true,(233549/500000)⟩⟩, .regular ⟨.polynomial 53,[10, 27, 189, 20, 30],⟨areaIndex (3,4,8),true,(12721/125000)⟩⟩,
   .regular ⟨.polynomial 54,[214, 7, 203, 37, 160],⟨areaIndex (0,2,5),true,(21423/125000)⟩⟩, .regular ⟨.polynomial 55,[0, 185, 208, 193, 37],⟨areaIndex (0,3,5),true,(8983/62500)⟩⟩,
   .regular ⟨.polynomial 79,[165, 38, 39, 186, 194],⟨areaIndex (1,4,5),false,(722481/1000000)⟩⟩, .regular ⟨.polynomial 80,[61, 8, 204, 12, 49],⟨areaIndex (0,2,7),true,(76913/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(76913/500000)⟩, ⟨areaIndex (1,4,5),false,(722481/1000000)⟩, ⟨areaIndex (0,3,5),true,(8983/62500)⟩,
   ⟨areaIndex (0,2,5),true,(21423/125000)⟩, ⟨areaIndex (3,4,8),true,(12721/125000)⟩, ⟨areaIndex (1,2,3),true,(233549/500000)⟩,
   ⟨areaIndex (1,3,4),true,(46119/125000)⟩, ⟨areaIndex (0,3,8),true,(39037/200000)⟩, ⟨areaIndex (3,8,9),true,(5911/62500)⟩,
   ⟨areaIndex (2,7,9),true,(11689/62500)⟩, ⟨areaIndex (1,2,7),true,(125311/500000)⟩, ⟨areaIndex (2,5,9),true,(364071/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 57,[13, 177, 191, 37, 28],⟨areaIndex (2,7,9),true,(24501/125000)⟩⟩, .regular ⟨.polynomial 58,[201, 24, 25, 195, 15],⟨areaIndex (1,2,8),true,(29059/100000)⟩⟩,
   .regular ⟨.polynomial 59,[210, 202, 208, 203, 22, 62, 178],⟨areaIndex (5,7,8),true,(75649/500000)⟩⟩, .regular ⟨.polynomial 81,[209, 50, 21, 63, 208, 203, 179],⟨areaIndex (7,8,9),true,(165893/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[19, 34, 192, 14, 200, 202, 44],⟨areaIndex (1,3,7),true,(269071/1000000)⟩⟩, .regular ⟨.polynomial 19,[39, 198, 183, 201, 184, 199, 168],⟨areaIndex (5,8,9),true,(249949/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[58, 197, 1, 9, 68, 47, 122],⟨areaIndex (0,1,7),true,(201239/1000000)⟩⟩, .regular ⟨.polynomial 62,[39, 10, 213, 203, 14, 198, 104],⟨areaIndex (0,3,7),true,(197311/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[39, 11, 214, 20, 218, 199, 105],⟨areaIndex (0,4,7),true,(15393/100000)⟩⟩, .regular ⟨.polynomial 64,[15, 200, 34, 50, 207, 205, 49],⟨areaIndex (1,3,7),true,(142589/500000)⟩⟩,
   .regular ⟨.polynomial 82,[0, 33, 42, 51, 210, 201, 126],⟨areaIndex (1,7,8),true,(212919/1000000)⟩⟩, .regular ⟨.polynomial 22,[16, 50, 207, 209, 52, 36, 178],⟨areaIndex (2,4,7),true,(236123/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(236123/1000000)⟩, ⟨areaIndex (1,7,8),true,(212919/1000000)⟩, ⟨areaIndex (1,3,7),true,(142589/500000)⟩,
   ⟨areaIndex (0,4,7),true,(15393/100000)⟩, ⟨areaIndex (0,3,7),true,(197311/1000000)⟩, ⟨areaIndex (0,1,7),true,(201239/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(249949/1000000)⟩, ⟨areaIndex (1,3,7),true,(269071/1000000)⟩, ⟨areaIndex (7,8,9),true,(165893/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(75649/500000)⟩, ⟨areaIndex (1,2,8),true,(29059/100000)⟩, ⟨areaIndex (2,7,9),true,(24501/125000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 67,[208, 190, 23, 16, 205, 46, 170],⟨areaIndex (2,4,8),true,(41379/250000)⟩⟩, .regular ⟨.polynomial 26,[18, 7, 214, 202, 54, 21, 129],⟨areaIndex (1,8,9),true,(129177/500000)⟩⟩,
   .regular ⟨.polynomial 69,[7, 6, 4],⟨areaIndex (0,1,3),true,(42733/62500)⟩⟩, .regular ⟨.polynomial 83,[8, 221, 4],⟨areaIndex (0,1,8),true,(253579/500000)⟩⟩,
   .regular ⟨.polynomial 84,[16, 8, 29],⟨areaIndex (0,2,3),true,(793309/1000000)⟩⟩, .regular ⟨.polynomial 28,[17, 223, 39],⟨areaIndex (0,2,8),true,(242273/500000)⟩⟩,
   .regular ⟨.polynomial 70,[10, 190, 223],⟨areaIndex (3,7,9),false,(490691/1000000)⟩⟩, .regular ⟨.polynomial 29,[225, 224, 15],⟨areaIndex (0,8,9),true,(351893/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 220, 214],⟨areaIndex (1,2,3),true,(47659/100000)⟩⟩, .regular ⟨.polynomial 85,[189, 185, 32],⟨areaIndex (1,2,5),false,(667947/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[222, 8, 30],⟨areaIndex (1,3,9),true,(44593/100000)⟩⟩, .regular ⟨.polynomial 32,[217, 10, 27],⟨areaIndex (2,3,4),true,(90071/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(90071/250000)⟩, ⟨areaIndex (1,3,9),true,(44593/100000)⟩, ⟨areaIndex (1,2,5),false,(667947/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(47659/100000)⟩, ⟨areaIndex (0,8,9),true,(351893/1000000)⟩, ⟨areaIndex (3,7,9),false,(490691/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(242273/500000)⟩, ⟨areaIndex (0,2,3),true,(793309/1000000)⟩, ⟨areaIndex (0,1,8),true,(253579/500000)⟩,
   ⟨areaIndex (0,1,3),true,(42733/62500)⟩, ⟨areaIndex (1,8,9),true,(129177/500000)⟩, ⟨areaIndex (2,4,8),true,(41379/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 86,[140, 37, 215],⟨areaIndex (3,5,7),false,(92957/250000)⟩⟩, .regular ⟨.polynomial 87,[141, 36, 208],⟨areaIndex (2,3,9),true,(93093/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[14, 217, 65],⟨areaIndex (2,4,5),true,(100801/200000)⟩⟩, .regular ⟨.polynomial 33,[218, 49, 24],⟨areaIndex (2,5,8),true,(241009/500000)⟩⟩,
   .regular ⟨.polynomial 34,[219, 27, 205],⟨areaIndex (2,5,9),true,(47751/125000)⟩⟩, .regular ⟨.polynomial 73,[33, 37, 207],⟨areaIndex (3,4,9),true,(4521/15625)⟩⟩,
   .regular ⟨.polynomial 88,[5, 11, 207],⟨areaIndex (3,5,9),false,(769519/1000000)⟩⟩, .regular ⟨.polynomial 37,[10],⟨areaIndex (1,2,5),true,(47659/100000)⟩⟩,
   .regular ⟨.polynomial 37,[10],⟨areaIndex (1,2,3),false,(667947/1000000)⟩⟩, .regular ⟨.polynomial 39,[9],⟨areaIndex (2,4,5),false,(159929/250000)⟩⟩,
   .regular ⟨.polynomial 39,[7],⟨areaIndex (2,3,4),false,(99199/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[211, 25, 27, 28, 246, 51, 223],⟨areaIndex (4,5,7),true,(11577/62500)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(11577/62500)⟩, ⟨areaIndex (2,3,4),false,(99199/200000)⟩, ⟨areaIndex (2,4,5),false,(159929/250000)⟩,
   ⟨areaIndex (1,2,3),false,(667947/1000000)⟩, ⟨areaIndex (1,2,5),true,(47659/100000)⟩, ⟨areaIndex (3,5,9),false,(769519/1000000)⟩,
   ⟨areaIndex (3,4,9),true,(4521/15625)⟩, ⟨areaIndex (2,5,9),true,(47751/125000)⟩, ⟨areaIndex (2,5,8),true,(241009/500000)⟩,
   ⟨areaIndex (2,4,5),true,(100801/200000)⟩, ⟨areaIndex (2,3,9),true,(93093/1000000)⟩, ⟨areaIndex (3,5,7),false,(92957/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[211, 234, 27, 29, 19, 15, 12],⟨areaIndex (2,3,7),true,(447883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[212, 235, 28, 30, 19, 35, 24],⟨areaIndex (2,7,8),true,(14949/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,3,9, true⟩,[213, 236, 29, 31, 57, 15, 8],⟨areaIndex (3,7,9),true,(38473/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,8,9, true⟩,[214, 237, 30, 32, 19, 25, 217],⟨areaIndex (7,8,9),true,(83791/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[214, 3, 32, 40, 214],⟨areaIndex (0,2,7),false,(122681/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[215, 235, 48, 23, 60, 15],⟨areaIndex (3,8,9),true,(23671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,3,5, false⟩,[215, 4, 248, 42, 44, 238, 192],⟨areaIndex (3,5,7),true,(274479/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 7,2,3, true⟩,[215, 4, 248, 35, 217, 17],⟨areaIndex (2,3,7),false,(536003/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[11, 238, 244, 42, 245, 240],⟨areaIndex (3,5,8),true,(116191/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,4,5, false⟩,[12, 239, 245, 43, 61, 18, 233],⟨areaIndex (4,5,8),true,(40777/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[47, 10, 76, 244, 25, 22, 242],⟨areaIndex (2,3,7),true,(225573/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[48, 11, 77, 245, 247, 51, 2],⟨areaIndex (3,7,8),true,(14187/125000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14187/125000)⟩, ⟨areaIndex (2,3,7),true,(225573/500000)⟩, ⟨areaIndex (4,5,8),true,(40777/200000)⟩,
   ⟨areaIndex (3,5,8),true,(116191/500000)⟩, ⟨areaIndex (2,3,7),false,(536003/1000000)⟩, ⟨areaIndex (3,5,7),true,(274479/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(23671/250000)⟩, ⟨areaIndex (0,2,7),false,(122681/500000)⟩, ⟨areaIndex (7,8,9),true,(83791/500000)⟩,
   ⟨areaIndex (3,7,9),true,(38473/100000)⟩, ⟨areaIndex (2,7,8),true,(14949/62500)⟩, ⟨areaIndex (2,3,7),true,(447883/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[13, 52, 35, 242, 16, 249, 64],⟨areaIndex (1,5,8),true,(37273/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[165, 6, 240, 2, 32, 52],⟨areaIndex (0,2,7),true,(166589/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[166, 7, 241, 3, 18, 251],⟨areaIndex (1,5,7),true,(114897/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[167, 8, 242, 4, 25, 22],⟨areaIndex (2,7,9),true,(199557/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[168, 9, 243, 5, 168],⟨areaIndex (3,5,7),false,(181427/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[169, 8, 25, 247, 32, 21],⟨areaIndex (1,2,8),true,(302147/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,5, false⟩,[170, 9, 26, 248, 170],⟨areaIndex (2,5,8),false,(290809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[11, 7, 17, 249, 229, 14],⟨areaIndex (0,2,8),false,(14751/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[12, 8, 18, 250, 32, 81],⟨areaIndex (3,4,8),true,(106543/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,5,9, true⟩,[13, 9, 19, 251, 28, 26, 234],⟨areaIndex (5,8,9),false,(376037/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[219, 235, 6, 249, 34, 246, 28],⟨areaIndex (3,4,7),true,(44387/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,5, true⟩,[219, 237, 17, 2, 255, 32, 30],⟨areaIndex (2,5,8),true,(504271/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(504271/1000000)⟩, ⟨areaIndex (3,4,7),true,(44387/250000)⟩, ⟨areaIndex (5,8,9),false,(376037/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(106543/1000000)⟩, ⟨areaIndex (0,2,8),false,(14751/25000)⟩, ⟨areaIndex (2,5,8),false,(290809/500000)⟩,
   ⟨areaIndex (1,2,8),true,(302147/1000000)⟩, ⟨areaIndex (3,5,7),false,(181427/500000)⟩, ⟨areaIndex (2,7,9),true,(199557/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(114897/500000)⟩, ⟨areaIndex (0,2,7),true,(166589/1000000)⟩, ⟨areaIndex (1,5,8),true,(37273/62500)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[220, 238, 18, 3, 13, 48, 8],⟨areaIndex (2,7,8),true,(260787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,5,7, false⟩,[221, 239, 19, 4, 18, 25, 238],⟨areaIndex (5,7,8),true,(151381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,7,9), 8,0,5, true⟩,[43, 22, 20, 14, 64, 270, 269],⟨areaIndex (0,5,8),true,(76673/500000)⟩⟩, .regular ⟨.polynomial 41,[269, 15],⟨areaIndex (0,3,9),true,(356673/500000)⟩⟩,
   .regular ⟨.polynomial 89,[14, 56, 17],⟨areaIndex (0,2,3),true,(407523/500000)⟩⟩, .regular ⟨.polynomial 89,[239, 15, 57],⟨areaIndex (2,3,7),false,(8229/15625)⟩⟩,
   .regular ⟨.polynomial 90,[16, 272, 5],⟨areaIndex (0,2,8),true,(65047/125000)⟩⟩, .regular ⟨.polynomial 90,[11, 273, 6],⟨areaIndex (0,2,7),false,(236253/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[274, 273, 28],⟨areaIndex (0,8,9),true,(176791/500000)⟩⟩, .regular ⟨.polynomial 42,[15, 269, 263],⟨areaIndex (1,2,3),true,(488147/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[268, 19, 34],⟨areaIndex (1,4,5),true,(254013/500000)⟩⟩, .regular ⟨.polynomial 44,[265, 58, 14],⟨areaIndex (2,3,4),true,(365059/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(365059/1000000)⟩, ⟨areaIndex (1,4,5),true,(254013/500000)⟩, ⟨areaIndex (1,2,3),true,(488147/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(176791/500000)⟩, ⟨areaIndex (0,2,7),false,(236253/1000000)⟩, ⟨areaIndex (0,2,8),true,(65047/125000)⟩,
   ⟨areaIndex (2,3,7),false,(8229/15625)⟩, ⟨areaIndex (0,2,3),true,(407523/500000)⟩, ⟨areaIndex (0,3,9),true,(356673/500000)⟩,
   ⟨areaIndex (0,5,8),true,(76673/500000)⟩, ⟨areaIndex (5,7,8),true,(151381/1000000)⟩, ⟨areaIndex (2,7,8),true,(260787/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[188, 266, 12],⟨areaIndex (3,5,8),false,(309729/1000000)⟩⟩, .regular ⟨.polynomial 75,[267, 12, 25],⟨areaIndex (2,3,7),true,(467283/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[8, 268, 26],⟨areaIndex (2,7,8),false,(2001/6250)⟩⟩, .regular ⟨.polynomial 76,[63, 266, 39],⟨areaIndex (2,4,5),true,(102871/200000)⟩⟩,
   .regular ⟨.polynomial 91,[267, 15, 14],⟨areaIndex (2,5,8),true,(31573/62500)⟩⟩, .regular ⟨.polynomial 46,[268, 25, 254],⟨areaIndex (2,5,9),true,(385557/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 194, 13, 269, 4],⟨areaIndex (0,2,5),false,(296357/1000000)⟩⟩, .regular ⟨.polynomial 49,[9, 270, 47, 5, 195],⟨areaIndex (1,2,7),true,(295589/1000000)⟩⟩,
   .regular ⟨.polynomial 77,[6, 2, 54, 271, 196],⟨areaIndex (2,7,9),true,(104091/500000)⟩⟩, .regular ⟨.polynomial 92,[66, 55, 17, 11, 255],⟨areaIndex (1,3,9),true,(115621/250000)⟩⟩,
   .regular ⟨.polynomial 93,[17, 34, 74, 276, 16],⟨areaIndex (0,3,8),true,(210487/1000000)⟩⟩, .regular ⟨.polynomial 94,[75, 57, 19, 9, 257],⟨areaIndex (3,7,9),true,(15797/40000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(15797/40000)⟩, ⟨areaIndex (0,3,8),true,(210487/1000000)⟩, ⟨areaIndex (1,3,9),true,(115621/250000)⟩,
   ⟨areaIndex (2,7,9),true,(104091/500000)⟩, ⟨areaIndex (1,2,7),true,(295589/1000000)⟩, ⟨areaIndex (0,2,5),false,(296357/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(385557/1000000)⟩, ⟨areaIndex (2,5,8),true,(31573/62500)⟩, ⟨areaIndex (2,4,5),true,(102871/200000)⟩,
   ⟨areaIndex (2,7,8),false,(2001/6250)⟩, ⟨areaIndex (2,3,7),true,(467283/1000000)⟩, ⟨areaIndex (3,5,8),false,(309729/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 78,[1, 58, 20, 278, 258],⟨areaIndex (3,8,9),true,(96497/1000000)⟩⟩, .regular ⟨.polynomial 52,[15, 273, 286, 13, 201],⟨areaIndex (1,3,4),true,(77187/200000)⟩⟩,
   .regular ⟨.polynomial 4,[287, 280, 286, 282, 13],⟨areaIndex (1,2,3),true,(62643/125000)⟩⟩, .regular ⟨.polynomial 53,[15, 39, 281, 28, 21],⟨areaIndex (3,4,8),true,(110023/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[306, 10, 295, 56, 252],⟨areaIndex (0,2,5),true,(47663/250000)⟩⟩, .regular ⟨.polynomial 79,[256, 55, 57, 277, 285],⟨areaIndex (1,4,5),false,(351641/500000)⟩⟩,
   .regular ⟨.polynomial 95,[14, 273, 12, 278, 206],⟨areaIndex (4,5,9),true,(200109/500000)⟩⟩, .regular ⟨.polynomial 80,[83, 10, 296, 17, 72],⟨areaIndex (0,2,7),true,(6891/40000)⟩⟩,
   .regular ⟨.polynomial 57,[18, 269, 283, 8, 39],⟨areaIndex (2,7,9),true,(44197/200000)⟩⟩, .regular ⟨.polynomial 96,[26, 45, 299, 287, 18],⟨areaIndex (0,3,8),true,(105743/500000)⟩⟩,
   .regular ⟨.polynomial 58,[294, 17, 45, 288, 21],⟨areaIndex (1,2,8),true,(330749/1000000)⟩⟩, .regular ⟨.polynomial 97,[49, 300, 273, 303, 4, 301, 37],⟨areaIndex (0,4,7),true,(43101/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,7),true,(43101/250000)⟩, ⟨areaIndex (1,2,8),true,(330749/1000000)⟩, ⟨areaIndex (0,3,8),true,(105743/500000)⟩,
   ⟨areaIndex (2,7,9),true,(44197/200000)⟩, ⟨areaIndex (0,2,7),true,(6891/40000)⟩, ⟨areaIndex (4,5,9),true,(200109/500000)⟩,
   ⟨areaIndex (1,4,5),false,(351641/500000)⟩, ⟨areaIndex (0,2,5),true,(47663/250000)⟩, ⟨areaIndex (3,4,8),true,(110023/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(62643/125000)⟩, ⟨areaIndex (1,3,4),true,(77187/200000)⟩, ⟨areaIndex (3,8,9),true,(96497/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 98,[64, 302, 287, 80, 16, 33, 40],⟨areaIndex (1,5,7),true,(371/1600)⟩⟩, .regular ⟨.polynomial 99,[293, 303, 288, 3, 23, 34, 41],⟨areaIndex (3,5,7),true,(71577/250000)⟩⟩,
   .regular ⟨.polynomial 60,[26, 1, 286, 18, 294, 296, 64],⟨areaIndex (1,3,7),true,(296611/1000000)⟩⟩, .regular ⟨.polynomial 61,[84, 290, 0, 10, 91, 67, 215],⟨areaIndex (0,1,7),true,(236133/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[52, 11, 306, 296, 6, 291, 45],⟨areaIndex (0,3,7),true,(25557/125000)⟩⟩, .regular ⟨.polynomial 64,[15, 292, 42, 69, 299, 297, 67],⟨areaIndex (1,3,7),true,(154849/500000)⟩⟩,
   .regular ⟨.polynomial 65,[0, 24, 18, 70, 20, 293, 218],⟨areaIndex (1,7,9),true,(386587/1000000)⟩⟩, .regular ⟨.polynomial 100,[71, 39, 321, 77, 24, 269, 72],⟨areaIndex (0,1,2),true,(195233/1000000)⟩⟩,
   .regular ⟨.polynomial 101,[2, 315, 3, 33, 4, 292, 280],⟨areaIndex (4,5,7),true,(187551/1000000)⟩⟩, .regular ⟨.polynomial 22,[18, 0, 301, 303, 73, 46, 272],⟨areaIndex (2,4,7),true,(129833/500000)⟩⟩,
   .regular ⟨.polynomial 67,[302, 284, 28, 18, 80, 60, 75],⟨areaIndex (2,4,8),true,(36129/200000)⟩⟩, .regular ⟨.polynomial 102,[3, 22, 20, 38, 92, 296, 281],⟨areaIndex (1,8,9),true,(291527/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(291527/1000000)⟩, ⟨areaIndex (2,4,8),true,(36129/200000)⟩, ⟨areaIndex (2,4,7),true,(129833/500000)⟩,
   ⟨areaIndex (4,5,7),true,(187551/1000000)⟩, ⟨areaIndex (0,1,2),true,(195233/1000000)⟩, ⟨areaIndex (1,7,9),true,(386587/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(154849/500000)⟩, ⟨areaIndex (0,3,7),true,(25557/125000)⟩, ⟨areaIndex (0,1,7),true,(236133/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(296611/1000000)⟩, ⟨areaIndex (3,5,7),true,(71577/250000)⟩, ⟨areaIndex (1,5,7),true,(371/1600)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 103,[296, 0, 37, 23, 309, 286, 50],⟨areaIndex (1,3,4),true,(204427/500000)⟩⟩, .regular ⟨.polynomial 104,[9, 41, 29],⟨areaIndex (0,1,2),true,(295469/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 9, 36],⟨areaIndex (0,2,3),true,(422007/500000)⟩⟩, .regular ⟨.polynomial 84,[285, 19, 10],⟨areaIndex (2,3,7),false,(20553/40000)⟩⟩,
   .regular ⟨.polynomial 28,[20, 318, 51],⟨areaIndex (0,2,8),true,(263031/500000)⟩⟩, .regular ⟨.polynomial 30,[18, 313, 307],⟨areaIndex (1,2,3),true,(516749/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[282, 278, 36],⟨areaIndex (1,2,5),false,(646461/1000000)⟩⟩, .regular ⟨.polynomial 105,[313, 18, 10],⟨areaIndex (1,4,5),true,(256213/500000)⟩⟩,
   .regular ⟨.polynomial 32,[310, 9, 28],⟨areaIndex (2,3,4),true,(95917/250000)⟩⟩, .regular ⟨.polynomial 86,[43, 308, 19],⟨areaIndex (2,3,5),true,(846591/1000000)⟩⟩,
   .regular ⟨.polynomial 87,[234, 40, 301],⟨areaIndex (2,3,9),true,(114579/1000000)⟩⟩, .regular ⟨.polynomial 34,[310, 26, 296],⟨areaIndex (2,5,9),true,(81397/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(81397/200000)⟩, ⟨areaIndex (2,3,9),true,(114579/1000000)⟩, ⟨areaIndex (2,3,5),true,(846591/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(95917/250000)⟩, ⟨areaIndex (1,4,5),true,(256213/500000)⟩, ⟨areaIndex (1,2,5),false,(646461/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(516749/1000000)⟩, ⟨areaIndex (0,2,8),true,(263031/500000)⟩, ⟨areaIndex (2,3,7),false,(20553/40000)⟩,
   ⟨areaIndex (0,2,3),true,(422007/500000)⟩, ⟨areaIndex (0,1,2),true,(295469/1000000)⟩, ⟨areaIndex (1,3,4),true,(204427/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 73,[32, 35, 298],⟨areaIndex (3,4,9),true,(936/3125)⟩⟩, .regular ⟨.polynomial 37,[6],⟨areaIndex (1,2,3),false,(646461/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,5, false⟩,[298, 20, 21, 22, 333, 6, 310],⟨areaIndex (4,5,7),true,(19701/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 7,2,3, false⟩,[298, 321, 27, 23, 12, 9, 6],⟨areaIndex (2,3,7),true,(120671/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[299, 322, 28, 24, 11, 29, 17],⟨areaIndex (2,7,8),true,(53597/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,0,2, true⟩,[299, 1, 24, 33, 299],⟨areaIndex (0,2,7),false,(25427/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,1,2, false⟩,[300, 320, 32, 13, 16, 12],⟨areaIndex (1,2,8),true,(67221/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[301, 321, 33, 14, 63, 8],⟨areaIndex (3,8,9),true,(101703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 8,3,4, false⟩,[6, 322, 328, 1, 19, 11],⟨areaIndex (3,4,8),true,(28503/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 8,3,5, false⟩,[7, 323, 329, 2, 330, 11],⟨areaIndex (3,5,8),true,(241843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[40, 7, 33, 328, 330, 1, 0],⟨areaIndex (3,7,8),true,(11961/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,4, false⟩,[295, 308, 28, 34, 22, 319, 10],⟨areaIndex (3,4,7),true,(180249/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(180249/1000000)⟩, ⟨areaIndex (3,7,8),true,(11961/100000)⟩, ⟨areaIndex (3,5,8),true,(241843/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(28503/250000)⟩, ⟨areaIndex (3,8,9),true,(101703/1000000)⟩, ⟨areaIndex (1,2,8),true,(67221/200000)⟩,
   ⟨areaIndex (0,2,7),false,(25427/125000)⟩, ⟨areaIndex (2,7,8),true,(53597/200000)⟩, ⟨areaIndex (2,3,7),true,(120671/250000)⟩,
   ⟨areaIndex (4,5,7),true,(19701/100000)⟩, ⟨areaIndex (1,2,3),false,(646461/1000000)⟩, ⟨areaIndex (3,4,9),true,(936/3125)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[248, 34, 323, 8, 21, 43],⟨areaIndex (0,2,7),true,(94001/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[249, 35, 324, 9, 14, 13],⟨areaIndex (2,7,9),true,(14271/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,7), 8,0,2, true⟩,[22, 3, 9, 328, 308, 8],⟨areaIndex (0,2,8),false,(3493/6250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,7), 8,3,4, false⟩,[23, 4, 10, 329, 18, 3],⟨areaIndex (3,4,8),true,(24387/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[296, 314, 8, 0, 12, 30, 2],⟨areaIndex (2,7,8),true,(144761/500000)⟩⟩, .regular ⟨.polynomial 90,[4, 343, 0],⟨areaIndex (0,2,8),true,(142631/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(142631/250000)⟩, ⟨areaIndex (2,7,8),true,(144761/500000)⟩, ⟨areaIndex (3,4,8),true,(24387/200000)⟩,
   ⟨areaIndex (0,2,8),false,(3493/6250)⟩, ⟨areaIndex (2,7,9),true,(14271/62500)⟩, ⟨areaIndex (0,2,7),true,(94001/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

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
  exact false_of_endpoints (l := 0) (u := 3)
    (index := areaIndex (0,2,8)) (low := (142631/250000))
    (high := (3493/6250)) hb25
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmpmpStage0
