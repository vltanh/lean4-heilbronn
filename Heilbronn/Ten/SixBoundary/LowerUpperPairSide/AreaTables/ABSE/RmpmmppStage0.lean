module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage AB_SE/rmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmppStage0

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
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (4,8,9) true,
   Bracket.fact (1,3,7) true, Bracket.fact (1,4,8) false, Bracket.fact (0,8,9) false,
   Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,8,9),false,(908461749/6250000000)⟩, ⟨areaIndex (4,5,9),false,(540414221/781250000)⟩, ⟨areaIndex (3,8,9),false,(527566851/2500000000)⟩,
   ⟨areaIndex (3,5,8),false,(2265873/5000000)⟩, ⟨areaIndex (2,5,9),false,(63746749747/125000000000)⟩, ⟨areaIndex (2,4,9),false,(10442016269/25000000000)⟩,
   ⟨areaIndex (2,4,5),false,(76560790467/100000000000)⟩, ⟨areaIndex (2,3,9),false,(151757670123/500000000000)⟩, ⟨areaIndex (2,3,5),false,(943141939/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(22137900837/25000000000)⟩, ⟨areaIndex (1,4,9),false,(408287561147/500000000000)⟩, ⟨areaIndex (1,4,5),false,(37137/50000)⟩,
   ⟨areaIndex (1,3,9),false,(66944757933/100000000000)⟩, ⟨areaIndex (1,3,5),false,(197343269/200000000)⟩, ⟨areaIndex (1,2,9),false,(2289087671/15625000000)⟩,
   ⟨areaIndex (0,4,9),false,(5104110731/6250000000)⟩, ⟨areaIndex (0,3,9),false,(390501/500000)⟩, ⟨areaIndex (0,3,4),false,(26581188809/62500000000)⟩,
   ⟨areaIndex (0,2,9),false,(105040805669/250000000000)⟩, ⟨areaIndex (0,2,8),false,(297510914451/500000000000)⟩, ⟨areaIndex (0,2,3),false,(8905554663/10000000000)⟩,
   ⟨areaIndex (0,1,4),false,(3320462551/5000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(23293040799/62500000000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(318011/500000)⟩, ⟨areaIndex (3,5,7),true,(207777/1000000)⟩, ⟨areaIndex (3,4,9),true,(4090575493/25000000000)⟩,
   ⟨areaIndex (3,4,7),true,(5824468271/50000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(83451/100000)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(58242730171/125000000000)⟩, ⟨areaIndex (1,5,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(41166989297/100000000000)⟩, ⟨areaIndex (1,3,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(83451/100000)⟩, ⟨areaIndex (1,3,4),true,(144454787/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,5),true,(3487500741/20000000000)⟩, ⟨areaIndex (0,8,9),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(347/500)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,4),true,(64263803/500000000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩, ⟨areaIndex (0,2,8),true,(152861559921/500000000000)⟩,
   ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(22634822187/125000000000)⟩,
   ⟨areaIndex (0,1,8),true,(279/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,3),true,(10456595467/25000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,8,9) true false
      [((1),[10, 13]), ((-1),[10]), ((-1),[4, 13]), ((-1),[11, 12]), ((1),[4, 11]), ((1),[12])] (908461749/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (3,8,9) true false
      [((1),[10, 13]), ((-1),[3, 10]), ((-1),[13]), ((-1),[11, 12]), ((1),[11]), ((1),[3, 12])] (527566851/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (63746749747/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (10442016269/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (76560790467/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (151757670123/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (22137900837/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (408287561147/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (26581188809/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (105040805669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (23293040799/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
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
   box_seed hbox hs (3,4,9) true true
      [((-1),[4, 13]), ((1),[3, 4]), ((1),[13]), ((1),[12]), ((-1),[]), ((-1),[3, 12])] (4090575493/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (5824468271/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (83451/100000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (58242730171/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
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
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (144454787/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (64263803/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (152861559921/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (22634822187/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (10456595467/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,4,9) 8

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .fan (2,4,9) 8

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,2,3,7,8⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨0,2,3,7,9⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨1,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,2,3,7⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,7,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,4,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,0,3,4,8⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 0 1 2 3 5 7

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 7 2 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 0 9 1 2 3 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 0 9 1 3 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 1 2 0 3 4 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 1 3 0 4 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 1 3 2 5 7 9

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 1 3 4 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 1 4 0 2 7 8

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 1 4 0 7 8 9

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 2 5 1 3 4 7

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 4 9 0 1 3 8

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .six 7 8 0 3 4 9

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .six 7 8 0 3 5 9

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .six 8 9 0 1 2 3

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (0,1,4,7)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (0,4,8,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (0,7,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (1,2,3,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (1,4,8,9)

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .affine (2,3,4,8)

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .affine (2,4,8,9)

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .affine (2,5,7,8)

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .affine (2,5,7,9)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (4,5,8,9)

def clause39 : Clause := [(relation39.index facts false).getD []]

def relation40 : Relation := .affine (4,7,8,9)

def clause40 : Clause := [(relation40.index facts false).getD []]

def terms41 : SignedPoly := [((-1),[(4,7,9),(2,4,9)]), ((-1023/1000),[(4,7,9)]), ((1023/1000),[(2,4,7)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 1) (d := 2) (e := 9) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms42 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause42 : Clause := [(terms42.index facts).getD []]

theorem clause42_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause42).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms42 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms42,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms45 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,3,9)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause45 : Clause := [(terms45.index facts).getD []]

theorem clause45_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause45).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms45 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 3 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms45,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms46 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(4,7,8)])]

def clause46 : Clause := [(terms46.index facts).getD []]

theorem clause46_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause46).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms46 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 4 0 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms46,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation47 : Relation := .fan (0,1,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (0,1,4) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (0,3,9) 8

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .fan (1,2,3) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .fan (1,4,9) 8

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .fan (2,3,4) 8

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .fan (2,5,9) 7

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨0,3,7,8,9⟩

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .plucker ⟨3,0,7,8,9⟩

def clause56 : Clause := [(relation56.index facts false).getD []]

def relation57 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .plucker ⟨8,0,3,7,9⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .plucker ⟨9,3,5,7,8⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 2 5 0 1 4 7

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 2 5 0 3 7 8

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 4 9 0 3 7 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .affine (0,1,3,7)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .affine (0,1,3,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def relation66 : Relation := .affine (0,3,7,9)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,3,8,9)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (3,7,8,9)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .fan (0,8,9) 7

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .fan (3,7,9) 8

def clause70 : Clause := [(relation70.index facts true).getD []]

def relation71 : Relation := .plucker ⟨7,0,3,8,9⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .plucker ⟨8,2,3,4,9⟩

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .plucker ⟨8,3,4,7,9⟩

def clause73 : Clause := [(relation73.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   clause41_holds S hs,
   clause42_holds S hs,
   clause43_holds S hs,
   clause44_holds S hs,
   clause45_holds S hs,
   clause46_holds S hs,
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[15, 49, 24],⟨areaIndex (0,4,8),false,(222329/500000)⟩⟩, .regular ⟨.polynomial 1,[6, 36, 25],⟨areaIndex (2,8,9),false,(231681/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[63, 53, 62, 58, 21],⟨areaIndex (0,3,7),true,(24601/200000)⟩⟩, .regular ⟨.polynomial 3,[64, 53, 61, 0, 19],⟨areaIndex (0,2,7),true,(97287/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 45, 49, 46, 15],⟨areaIndex (1,3,7),true,(28133/200000)⟩⟩, .regular ⟨.polynomial 5,[51, 45, 49, 48, 18],⟨areaIndex (1,4,8),true,(43807/250000)⟩⟩,
   .regular ⟨.polynomial 6,[51, 42, 50, 44, 9],⟨areaIndex (1,2,3),true,(171257/500000)⟩⟩, .regular ⟨.polynomial 7,[72, 31, 60, 1, 6],⟨areaIndex (1,4,9),true,(331839/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[47, 32, 43, 37, 13],⟨areaIndex (3,4,8),true,(98553/1000000)⟩⟩, .regular ⟨.polynomial 9,[63, 36, 61, 40, 10],⟨areaIndex (0,3,5),true,(6151/50000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 38, 55, 43, 18],⟨areaIndex (1,5,7),true,(120703/1000000)⟩⟩, .regular ⟨.polynomial 11,[49, 34, 44, 38, 15],⟨areaIndex (3,5,7),true,(268169/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(268169/1000000)⟩, ⟨areaIndex (1,5,7),true,(120703/1000000)⟩, ⟨areaIndex (0,3,5),true,(6151/50000)⟩,
   ⟨areaIndex (3,4,8),true,(98553/1000000)⟩, ⟨areaIndex (1,4,9),true,(331839/1000000)⟩, ⟨areaIndex (1,2,3),true,(171257/500000)⟩,
   ⟨areaIndex (1,4,8),true,(43807/250000)⟩, ⟨areaIndex (1,3,7),true,(28133/200000)⟩, ⟨areaIndex (0,2,7),true,(97287/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(24601/200000)⟩, ⟨areaIndex (2,8,9),false,(231681/1000000)⟩, ⟨areaIndex (0,4,8),false,(222329/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[71, 36, 61, 47, 11],⟨areaIndex (2,8,9),true,(61147/500000)⟩⟩, .regular ⟨.polynomial 13,[75, 47, 66, 60, 23],⟨areaIndex (0,2,9),true,(140909/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[69, 38, 63, 43, 29],⟨areaIndex (3,8,9),true,(134931/1000000)⟩⟩, .regular ⟨.polynomial 15,[3, 82, 48, 81, 52, 79, 23],⟨areaIndex (0,1,7),true,(47599/500000)⟩⟩,
   .regular ⟨.polynomial 16,[51, 66, 40, 12, 50, 67, 14],⟨areaIndex (0,4,7),true,(94189/500000)⟩⟩, .regular ⟨.polynomial 17,[10, 66, 53, 79, 61, 3, 33],⟨areaIndex (1,2,8),true,(160699/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[64, 67, 9, 80, 62, 71, 34],⟨areaIndex (1,4,8),true,(104349/500000)⟩⟩, .regular ⟨.polynomial 19,[48, 86, 72, 12, 36, 33, 35],⟨areaIndex (1,2,4),true,(7627/31250)⟩⟩,
   .regular ⟨.polynomial 20,[44, 86, 69, 66, 73, 64, 32],⟨areaIndex (0,4,8),true,(137461/500000)⟩⟩, .regular ⟨.polynomial 20,[45, 87, 70, 67, 74, 65, 20],⟨areaIndex (1,3,9),true,(82781/200000)⟩⟩,
   .regular ⟨.polynomial 21,[55, 0, 45, 15, 54, 17, 35],⟨areaIndex (2,7,9),true,(111067/1000000)⟩⟩, .regular ⟨.polynomial 22,[45, 69, 47, 68, 48, 67, 35],⟨areaIndex (4,5,8),true,(1299/6250)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(1299/6250)⟩, ⟨areaIndex (2,7,9),true,(111067/1000000)⟩, ⟨areaIndex (1,3,9),true,(82781/200000)⟩,
   ⟨areaIndex (0,4,8),true,(137461/500000)⟩, ⟨areaIndex (1,2,4),true,(7627/31250)⟩, ⟨areaIndex (1,4,8),true,(104349/500000)⟩,
   ⟨areaIndex (1,2,8),true,(160699/1000000)⟩, ⟨areaIndex (0,4,7),true,(94189/500000)⟩, ⟨areaIndex (0,1,7),true,(47599/500000)⟩,
   ⟨areaIndex (3,8,9),true,(134931/1000000)⟩, ⟨areaIndex (0,2,9),true,(140909/1000000)⟩, ⟨areaIndex (2,8,9),true,(61147/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[20, 5, 75, 4, 83, 66, 45],⟨areaIndex (2,7,8),true,(53783/500000)⟩⟩, .regular ⟨.polynomial 24,[76, 17, 74, 67, 75, 6, 46],⟨areaIndex (7,8,9),true,(7173/62500)⟩⟩,
   .regular ⟨.polynomial 25,[72, 59, 56, 74, 68, 64, 32],⟨areaIndex (1,3,7),true,(32599/200000)⟩⟩, .regular ⟨.polynomial 26,[93, 51, 71, 80, 90, 56, 37],⟨areaIndex (0,3,8),true,(182581/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[85, 2, 57, 79, 81, 54, 44],⟨areaIndex (4,7,8),true,(12101/100000)⟩⟩, .regular ⟨.polynomial 28,[19, 3, 56, 80, 81, 55, 45],⟨areaIndex (5,7,8),true,(31759/250000)⟩⟩,
   .regular ⟨.polynomial 29,[97, 15, 23, 79, 96, 17, 50],⟨areaIndex (1,8,9),true,(178833/1000000)⟩⟩, .regular ⟨.polynomial 30,[15, 14, 73],⟨areaIndex (0,1,4),true,(5884/15625)⟩⟩,
   .regular ⟨.polynomial 31,[11, 47, 56],⟨areaIndex (0,8,9),false,(14023/31250)⟩⟩, .regular ⟨.polynomial 32,[84, 83, 7],⟨areaIndex (0,8,9),true,(9399/31250)⟩⟩,
   .regular ⟨.polynomial 33,[16, 78, 70],⟨areaIndex (1,2,3),true,(346699/1000000)⟩⟩, .regular ⟨.polynomial 34,[16, 4, 59],⟨areaIndex (1,4,9),true,(480531/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(480531/1000000)⟩, ⟨areaIndex (1,2,3),true,(346699/1000000)⟩, ⟨areaIndex (0,8,9),true,(9399/31250)⟩,
   ⟨areaIndex (0,8,9),false,(14023/31250)⟩, ⟨areaIndex (0,1,4),true,(5884/15625)⟩, ⟨areaIndex (1,8,9),true,(178833/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(31759/250000)⟩, ⟨areaIndex (4,7,8),true,(12101/100000)⟩, ⟨areaIndex (0,3,8),true,(182581/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(32599/200000)⟩, ⟨areaIndex (7,8,9),true,(7173/62500)⟩, ⟨areaIndex (2,7,8),true,(53783/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 35,[72, 71, 27],⟨areaIndex (2,3,4),true,(284553/1000000)⟩⟩, .regular ⟨.polynomial 36,[72, 24, 61],⟨areaIndex (2,4,9),true,(154147/500000)⟩⟩,
   .regular ⟨.polynomial 37,[71, 13, 8],⟨areaIndex (2,5,8),true,(163801/500000)⟩⟩, .regular ⟨.polynomial 38,[72, 16, 62],⟨areaIndex (2,5,9),true,(297067/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[16, 64, 62],⟨areaIndex (4,5,9),true,(4923/12500)⟩⟩, .regular ⟨.polynomial 40,[12, 65, 15],⟨areaIndex (4,7,9),true,(164389/500000)⟩⟩,
   .support 41 ⟨areaIndex (4,7,9), areaIndex (2,4,9), areaIndex (2,4,7), (1023/1000)⟩ [0, 47] ⟨areaIndex (2,4,7),true,(194541/1000000)⟩, .regular ⟨.polynomial 42,[8],⟨areaIndex (1,2,5),true,(346699/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[75],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.polynomial 44,[8],⟨areaIndex (2,4,5),false,(715447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 7,2,8, false⟩,[67, 88, 29, 30, 105, 28, 81],⟨areaIndex (2,7,8),true,(141993/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,8), 7,3,4, false⟩,[66, 0, 98, 43, 104, 10, 38],⟨areaIndex (3,4,7),true,(134777/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(134777/1000000)⟩, ⟨areaIndex (2,7,8),true,(141993/1000000)⟩, ⟨areaIndex (2,4,5),false,(715447/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(346699/1000000)⟩, ⟨areaIndex (2,4,7),true,(194541/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(164389/500000)⟩, ⟨areaIndex (4,5,9),true,(4923/12500)⟩, ⟨areaIndex (2,5,9),true,(297067/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(163801/500000)⟩, ⟨areaIndex (2,4,9),true,(154147/500000)⟩, ⟨areaIndex (2,3,4),true,(284553/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,3), 8,1,2, false⟩,[64, 33, 14, 20, 115, 13, 95],⟨areaIndex (1,2,8),true,(1907/10000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[64, 73, 15, 28, 64],⟨areaIndex (0,4,8),false,(42289/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,1,9, false⟩,[65, 74, 16, 29, 112, 14],⟨areaIndex (1,8,9),true,(49399/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,2,9, false⟩,[66, 75, 17, 30, 37, 13],⟨areaIndex (2,8,9),true,(32397/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[67, 76, 18, 31, 107, 81],⟨areaIndex (3,8,9),true,(34823/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,0,3, true⟩,[20, 27, 103, 104, 25, 108],⟨areaIndex (0,3,7),true,(18167/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,0,4, true⟩,[21, 28, 104, 105, 33, 107],⟨areaIndex (0,4,7),true,(200807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,3,9, false⟩,[22, 29, 105, 106, 71, 57],⟨areaIndex (3,7,9),false,(250507/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[23, 30, 106, 107, 110, 32, 15],⟨areaIndex (4,5,7),true,(179149/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,9, false⟩,[24, 31, 107, 108, 72, 57],⟨areaIndex (4,7,9),false,(12707/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,2,9, true⟩,[70, 5, 7, 102, 72, 65],⟨areaIndex (2,8,9),false,(228681/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,3,5, false⟩,[71, 6, 8, 103, 104, 86],⟨areaIndex (3,5,8),true,(261993/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(261993/1000000)⟩, ⟨areaIndex (2,8,9),false,(228681/1000000)⟩, ⟨areaIndex (4,7,9),false,(12707/25000)⟩,
   ⟨areaIndex (4,5,7),true,(179149/1000000)⟩, ⟨areaIndex (3,7,9),false,(250507/500000)⟩, ⟨areaIndex (0,4,7),true,(200807/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(18167/100000)⟩, ⟨areaIndex (3,8,9),true,(34823/250000)⟩, ⟨areaIndex (2,8,9),true,(32397/250000)⟩,
   ⟨areaIndex (1,8,9),true,(49399/250000)⟩, ⟨areaIndex (0,4,8),false,(42289/100000)⟩, ⟨areaIndex (1,2,8),true,(1907/10000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[72, 7, 9, 104, 102, 12, 18],⟨areaIndex (4,7,8),true,(27617/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[72, 4, 50, 103, 26, 24, 99],⟨areaIndex (2,3,7),true,(368403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,8, false⟩,[73, 5, 51, 104, 13, 97, 23],⟨areaIndex (2,7,8),true,(7297/50000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,9, false⟩,[74, 6, 52, 105, 110, 25, 23],⟨areaIndex (2,7,9),true,(153539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[75, 7, 53, 106, 108, 55, 4],⟨areaIndex (3,7,8),true,(57531/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[20, 53, 98, 3, 21, 110],⟨areaIndex (1,5,7),true,(94037/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,5,9, false⟩,[21, 54, 99, 4, 70, 93],⟨areaIndex (5,7,9),false,(185329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[21, 10, 100, 24, 134, 35, 131],⟨areaIndex (0,1,7),true,(129861/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,0,9, true⟩,[73, 92, 16, 103, 54, 83],⟨areaIndex (0,8,9),false,(421613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 8,2,5, false⟩,[74, 93, 17, 104, 23, 73],⟨areaIndex (2,5,8),false,(510397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 8,3,4, false⟩,[75, 94, 18, 105, 33, 99],⟨areaIndex (3,4,8),true,(9979/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[1, 41, 8, 104, 34, 102, 0],⟨areaIndex (3,4,7),true,(70957/500000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(70957/500000)⟩, ⟨areaIndex (3,4,8),true,(9979/100000)⟩, ⟨areaIndex (2,5,8),false,(510397/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(421613/1000000)⟩, ⟨areaIndex (0,1,7),true,(129861/1000000)⟩, ⟨areaIndex (5,7,9),false,(185329/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(94037/500000)⟩, ⟨areaIndex (3,7,8),true,(57531/500000)⟩, ⟨areaIndex (2,7,9),true,(153539/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(7297/50000)⟩, ⟨areaIndex (2,3,7),true,(368403/1000000)⟩, ⟨areaIndex (4,7,8),true,(27617/200000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[16, 46, 19, 7, 18, 127],⟨areaIndex (0,3,8),true,(20989/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,0,4, true⟩,[17, 47, 20, 8, 130, 18, 126],⟨areaIndex (0,4,8),true,(34811/125000)⟩⟩,
   .regular ⟨.polynomial 45,[125, 9],⟨areaIndex (0,3,9),true,(22341/31250)⟩⟩, .regular ⟨.polynomial 46,[126, 14],⟨areaIndex (0,4,9),true,(147587/200000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 22, 49],⟨areaIndex (0,1,3),true,(237263/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 22, 119],⟨areaIndex (0,1,4),true,(105917/250000)⟩⟩,
   .regular ⟨.polynomial 49,[94, 44, 25],⟨areaIndex (0,3,8),false,(170471/500000)⟩⟩, .regular ⟨.polynomial 50,[30, 123, 115],⟨areaIndex (1,2,3),true,(3767/10000)⟩⟩,
   .regular ⟨.polynomial 51,[61, 29, 104],⟨areaIndex (1,4,9),true,(249647/500000)⟩⟩, .regular ⟨.polynomial 52,[117, 116, 10],⟨areaIndex (2,3,4),true,(28579/100000)⟩⟩,
   .regular ⟨.polynomial 53,[115, 18, 105],⟨areaIndex (2,5,9),true,(339539/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 133, 8, 134, 14],⟨areaIndex (0,3,7),true,(101997/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(101997/500000)⟩, ⟨areaIndex (2,5,9),true,(339539/1000000)⟩, ⟨areaIndex (2,3,4),true,(28579/100000)⟩,
   ⟨areaIndex (1,4,9),true,(249647/500000)⟩, ⟨areaIndex (1,2,3),true,(3767/10000)⟩, ⟨areaIndex (0,3,8),false,(170471/500000)⟩,
   ⟨areaIndex (0,1,4),true,(105917/250000)⟩, ⟨areaIndex (0,1,3),true,(237263/500000)⟩, ⟨areaIndex (0,4,9),true,(147587/200000)⟩,
   ⟨areaIndex (0,3,9),true,(22341/31250)⟩, ⟨areaIndex (0,4,8),true,(34811/125000)⟩, ⟨areaIndex (0,3,8),true,(20989/100000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[10, 134, 8, 135, 15],⟨areaIndex (0,4,7),true,(56051/250000)⟩⟩, .regular ⟨.polynomial 56,[1, 32, 10, 20, 29],⟨areaIndex (0,3,8),true,(220899/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[6, 117, 131, 4, 41],⟨areaIndex (1,3,4),true,(150787/500000)⟩⟩, .regular ⟨.polynomial 8,[5, 111, 122, 116, 92],⟨areaIndex (3,4,8),true,(20013/200000)⟩⟩,
   .regular ⟨.polynomial 58,[152, 5, 140, 44, 97],⟨areaIndex (0,2,5),true,(72447/500000)⟩⟩, .regular ⟨.polynomial 59,[140, 36, 55, 24, 10],⟨areaIndex (7,8,9),true,(139499/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[15, 114, 56, 119, 105],⟨areaIndex (3,8,9),true,(70837/500000)⟩⟩, .regular ⟨.polynomial 60,[118, 1, 93, 24, 35],⟨areaIndex (5,8,9),true,(99029/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[5, 58, 4, 154, 136, 16, 108],⟨areaIndex (1,4,8),true,(227209/1000000)⟩⟩, .regular ⟨.polynomial 20,[117, 16, 59, 6, 17, 137, 105],⟨areaIndex (0,4,8),true,(151963/500000)⟩⟩,
   .regular ⟨.polynomial 20,[118, 17, 60, 7, 18, 138, 44],⟨areaIndex (1,3,9),true,(120281/250000)⟩⟩, .regular ⟨.polynomial 22,[3, 8, 119, 140, 54, 139, 107],⟨areaIndex (4,5,8),true,(215253/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(215253/1000000)⟩, ⟨areaIndex (1,3,9),true,(120281/250000)⟩, ⟨areaIndex (0,4,8),true,(151963/500000)⟩,
   ⟨areaIndex (1,4,8),true,(227209/1000000)⟩, ⟨areaIndex (5,8,9),true,(99029/1000000)⟩, ⟨areaIndex (3,8,9),true,(70837/500000)⟩,
   ⟨areaIndex (7,8,9),true,(139499/1000000)⟩, ⟨areaIndex (0,2,5),true,(72447/500000)⟩, ⟨areaIndex (3,4,8),true,(20013/200000)⟩,
   ⟨areaIndex (1,3,4),true,(150787/500000)⟩, ⟨areaIndex (0,3,8),true,(220899/1000000)⟩, ⟨areaIndex (0,4,7),true,(56051/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 24,[147, 15, 62, 138, 146, 3, 117],⟨areaIndex (7,8,9),true,(143859/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 130, 139, 8, 12, 53, 51],⟨areaIndex (0,1,7),true,(182553/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[33, 9, 149, 136, 12, 131, 28],⟨areaIndex (0,3,7),true,(224971/1000000)⟩⟩, .regular ⟨.polynomial 25,[12, 132, 27, 55, 141, 137, 53],⟨areaIndex (1,3,7),true,(3382/15625)⟩⟩,
   .regular ⟨.polynomial 63,[1, 124, 35, 24, 151, 129, 42],⟨areaIndex (0,3,8),true,(238151/1000000)⟩⟩, .regular ⟨.polynomial 27,[158, 4, 130, 152, 25, 36, 117],⟨areaIndex (4,7,8),true,(243/1600)⟩⟩,
   .regular ⟨.polynomial 64,[4, 3, 2],⟨areaIndex (0,1,3),true,(155993/250000)⟩⟩, .regular ⟨.polynomial 65,[0, 119, 8],⟨areaIndex (0,1,9),true,(162047/500000)⟩⟩,
   .regular ⟨.polynomial 66,[5, 120, 154],⟨areaIndex (3,7,9),false,(463031/1000000)⟩⟩, .regular ⟨.polynomial 67,[4, 121, 14],⟨areaIndex (0,8,9),false,(401177/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[157, 156, 9],⟨areaIndex (0,8,9),true,(329859/1000000)⟩⟩, .regular ⟨.polynomial 68,[42, 16, 10],⟨areaIndex (3,7,9),true,(80119/200000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(80119/200000)⟩, ⟨areaIndex (0,8,9),true,(329859/1000000)⟩, ⟨areaIndex (0,8,9),false,(401177/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(463031/1000000)⟩, ⟨areaIndex (0,1,9),true,(162047/500000)⟩, ⟨areaIndex (0,1,3),true,(155993/250000)⟩,
   ⟨areaIndex (4,7,8),true,(243/1600)⟩, ⟨areaIndex (0,3,8),true,(238151/1000000)⟩, ⟨areaIndex (1,3,7),true,(3382/15625)⟩,
   ⟨areaIndex (0,3,7),true,(224971/1000000)⟩, ⟨areaIndex (0,1,7),true,(182553/1000000)⟩, ⟨areaIndex (7,8,9),true,(143859/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[12, 132, 16],⟨areaIndex (4,5,9),true,(203641/500000)⟩⟩, .regular ⟨.polynomial 40,[7, 133, 12],⟨areaIndex (4,7,9),true,(194367/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 7,4,9, false⟩,[126, 2, 160, 11, 125, 139],⟨areaIndex (4,7,9),false,(464687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,1,9, false⟩,[127, 20, 4, 10, 7, 16],⟨areaIndex (1,8,9),true,(52399/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 8,0,4, false⟩,[127, 136, 5, 18, 127],⟨areaIndex (0,4,8),false,(393799/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 8,3,9, true⟩,[128, 137, 6, 19, 38, 142],⟨areaIndex (3,8,9),true,(73751/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,2,9, true⟩,[8, 17, 164, 165, 132, 55],⟨areaIndex (2,7,9),false,(278373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,8), 7,4,5, false⟩,[9, 18, 165, 166, 169, 19, 6],⟨areaIndex (4,5,7),true,(48549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,8), 7,4,8, false⟩,[10, 19, 166, 167, 3, 140],⟨areaIndex (4,7,8),false,(189661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 8,3,5, false⟩,[129, 3, 5, 161, 162, 144],⟨areaIndex (3,5,8),true,(272227/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 8,4,7, false⟩,[130, 4, 6, 162, 160, 46, 8],⟨areaIndex (4,7,8),true,(76613/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,3,8, true⟩,[130, 3, 53, 161, 163, 31, 1],⟨areaIndex (3,7,8),true,(11723/100000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(11723/100000)⟩, ⟨areaIndex (4,7,8),true,(76613/500000)⟩, ⟨areaIndex (3,5,8),true,(272227/1000000)⟩,
   ⟨areaIndex (4,7,8),false,(189661/1000000)⟩, ⟨areaIndex (4,5,7),true,(48549/250000)⟩, ⟨areaIndex (2,7,9),false,(278373/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(73751/500000)⟩, ⟨areaIndex (0,4,8),false,(393799/1000000)⟩, ⟨areaIndex (1,8,9),true,(52399/200000)⟩,
   ⟨areaIndex (4,7,9),false,(464687/1000000)⟩, ⟨areaIndex (4,7,9),true,(194367/500000)⟩, ⟨areaIndex (4,5,9),true,(203641/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(3,7,9), 8,0,3, true⟩,[15, 23, 6, 0, 21, 45],⟨areaIndex (0,3,8),true,(252667/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,7,9), 8,2,9, true⟩,[16, 24, 7, 1, 128, 6],⟨areaIndex (2,8,9),false,(218663/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[173, 3],⟨areaIndex (0,4,9),true,(188269/250000)⟩⟩, .regular ⟨.polynomial 49,[139, 16, 9],⟨areaIndex (0,3,8),false,(303641/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[140, 3, 10],⟨areaIndex (0,8,9),false,(380833/1000000)⟩⟩, .regular ⟨.polynomial 69,[0, 176, 175],⟨areaIndex (7,8,9),false,(194833/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[6, 12, 29],⟨areaIndex (3,7,9),true,(408591/1000000)⟩⟩, .regular ⟨.polynomial 71,[178, 0, 177, 7, 1],⟨areaIndex (0,3,7),true,(250991/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[179, 14, 21, 8, 4],⟨areaIndex (7,8,9),true,(172529/1000000)⟩⟩, .regular ⟨.polynomial 72,[165, 153, 164, 15, 7],⟨areaIndex (3,4,8),true,(6393/62500)⟩⟩,
   .regular ⟨.polynomial 73,[0, 1, 10, 154, 13],⟨areaIndex (3,8,9),true,(150531/1000000)⟩⟩, .regular ⟨.polynomial 63,[3, 155, 11, 8, 182, 160, 20],⟨areaIndex (0,3,8),true,(136481/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,3,8),true,(136481/500000)⟩, ⟨areaIndex (3,8,9),true,(150531/1000000)⟩, ⟨areaIndex (3,4,8),true,(6393/62500)⟩,
   ⟨areaIndex (7,8,9),true,(172529/1000000)⟩, ⟨areaIndex (0,3,7),true,(250991/1000000)⟩, ⟨areaIndex (3,7,9),true,(408591/1000000)⟩,
   ⟨areaIndex (7,8,9),false,(194833/1000000)⟩, ⟨areaIndex (0,8,9),false,(380833/1000000)⟩, ⟨areaIndex (0,3,8),false,(303641/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(188269/250000)⟩, ⟨areaIndex (2,8,9),false,(218663/1000000)⟩, ⟨areaIndex (0,3,8),true,(252667/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 67,[0, 148, 1],⟨areaIndex (0,8,9),false,(357509/1000000)⟩⟩, .regular ⟨.polynomial 32,[183, 0, 4],⟨areaIndex (0,7,8),false,(4599/50000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,7,8),false,(4599/50000)⟩, ⟨areaIndex (0,8,9),false,(357509/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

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
  exact false_of_endpoints (l := 185) (u := 0)
    (index := areaIndex (0,7,8)) (low := (93/1000))
    (high := (4599/50000)) hb12
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.ABSE.RmpmmppStage0
