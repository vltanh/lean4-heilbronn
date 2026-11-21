module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmppmpppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((26099/200000),(164899/250000)), ((106957/1000000),(201211/500000)), ((77757/125000),(204899/250000)), ((635803/1000000),(907/1000)), ((77757/125000),(204899/250000)), ((635803/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((1033/2500),(181651/250000)), ((26099/200000),(407629/1000000)), ((21391/200000),(482129/1000000)), ((89357/250000),(221633/250000)), ((44309/50000),(1)), ((391493/1000000),(66269/100000))]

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
   Bracket.fact (1,3,7) false, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) true, Bracket.fact (1,7,9) true, Bracket.fact (0,4,7) false,
   Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true, Bracket.fact (1,4,8) true,
   Bracket.fact (2,4,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(338205865949/500000000000)⟩, ⟨areaIndex (2,5,9),false,(9877178633/12500000000)⟩, ⟨areaIndex (2,4,5),false,(204899/250000)⟩,
   ⟨areaIndex (2,3,4),false,(47243/125000)⟩, ⟨areaIndex (1,4,5),false,(204899/250000)⟩, ⟨areaIndex (1,2,9),false,(47225873891/100000000000)⟩,
   ⟨areaIndex (1,2,4),false,(712639/1000000)⟩, ⟨areaIndex (1,2,3),false,(646363573/1000000000)⟩, ⟨areaIndex (0,4,5),false,(35632140999/50000000000)⟩,
   ⟨areaIndex (0,2,9),false,(82766478753/125000000000)⟩, ⟨areaIndex (0,2,7),false,(40315938479/125000000000)⟩, ⟨areaIndex (0,2,4),false,(204899/250000)⟩,
   ⟨areaIndex (0,1,4),false,(84698537713/125000000000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(2622821367/12500000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(45101/250000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(11628004593/25000000000)⟩,
   ⟨areaIndex (1,4,9),true,(10365048097/50000000000)⟩, ⟨areaIndex (1,4,5),true,(434458489497/1000000000000)⟩, ⟨areaIndex (1,3,5),true,(635803/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(109600591/500000000)⟩, ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(69821978051/500000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,9),true,(37390423337/125000000000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(8602041951/62500000000)⟩, ⟨areaIndex (0,2,4),true,(77757/125000)⟩, ⟨areaIndex (0,2,3),true,(13900777289/31250000000)⟩,
   ⟨areaIndex (0,1,9),true,(71778811093/500000000000)⟩, ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(34834968801/200000000000)⟩, ⟨areaIndex (0,1,3),true,(46135306939/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (338205865949/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (9877178633/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (204899/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (47243/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (204899/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (47225873891/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (712639/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (646363573/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (35632140999/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (82766478753/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,7) true false
      [((1),[2, 9]), ((-1),[0, 2]), ((1),[0, 8])] (40315938479/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (204899/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (84698537713/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (2622821367/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (45101/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (11628004593/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (10365048097/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (434458489497/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (635803/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (109600591/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (69821978051/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,4,9) false true
      [((1),[4, 13]), ((-1),[0, 4]), ((-1),[12]), ((1),[0, 12])] (37390423337/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (8602041951/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (77757/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (13900777289/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (71778811093/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (34834968801/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (46135306939/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,4,5) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨2,0,4,5,8⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,4,7,8⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,5⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 2 1 4 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 1 2 8 9

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 1 7 0 2 4 5

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 1 7 2 3 5 9

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 1 9 2 3 7 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 9 2 4 7 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 7 0 1 4 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 1 2 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (1,2,3,7)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (2,3,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (2,4,5,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (2,4,7,8)

def clause23 : Clause := [(relation23.index facts false).getD []]

def terms24 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause24 : Clause := [(terms24.index facts).getD []]

theorem clause24_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause24).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms24 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms24,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms25 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause25 : Clause := [(terms25.index facts).getD []]

theorem clause25_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause25).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms25 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms25,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms26 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause26 : Clause := [(terms26.index facts).getD []]

theorem clause26_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause26).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms26 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms26,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms27 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause27 : Clause := [(terms27.index facts).getD []]

theorem clause27_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause27).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms27 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms27,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms28 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation29 : Relation := .fan (1,2,3) 7

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .fan (2,3,8) 7

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .fan (2,4,8) 7

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .fan (2,5,9) 7

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .plucker ⟨3,2,4,8,9⟩

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .six 1 9 2 3 4 5

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .six 2 5 1 3 4 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .six 2 5 1 3 7 9

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 7 9 2 3 4 5

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .affine (1,2,4,7)

def clause42 : Clause := [(relation42.index facts true).getD []]

def terms43 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause43 : Clause := [(terms43.index facts).getD []]

theorem clause43_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause43).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms43 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms43,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation44 : Relation := .fan (1,2,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,1,4,5,7⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .six 2 5 1 3 4 9

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 2 5 1 4 7 9

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (2,5,7,9)

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 2 4 0 1 7 9

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .affine (1,2,7,9)

def clause51 : Clause := [(relation51.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   clause24_holds S hs,
   clause25_holds S hs,
   clause26_holds S hs,
   clause27_holds S hs,
   clause28_holds S hs,
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   clause43_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[2, 28, 26],⟨areaIndex (4,5,7),false,(158399/250000)⟩⟩, .regular ⟨.polynomial 1,[3, 26, 17],⟨areaIndex (2,4,8),false,(158399/250000)⟩⟩,
   .regular ⟨.polynomial 2,[59, 49, 56, 51, 14],⟨areaIndex (0,2,5),true,(123671/1000000)⟩⟩, .regular ⟨.polynomial 3,[52, 28, 0, 30, 5],⟨areaIndex (0,2,8),true,(28171/250000)⟩⟩,
   .regular ⟨.polynomial 4,[53, 28, 0, 32, 2],⟨areaIndex (0,2,7),true,(53923/500000)⟩⟩, .regular ⟨.polynomial 5,[38, 31, 37, 33, 7],⟨areaIndex (2,3,7),true,(99219/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[35, 30, 34, 31, 4],⟨areaIndex (2,5,7),true,(28879/250000)⟩⟩, .regular ⟨.polynomial 7,[57, 26, 55, 37, 10],⟨areaIndex (0,3,9),true,(35831/250000)⟩⟩,
   .regular ⟨.polynomial 8,[40, 27, 38, 29, 11],⟨areaIndex (3,5,9),true,(38731/200000)⟩⟩, .regular ⟨.polynomial 9,[63, 38, 56, 52, 13],⟨areaIndex (0,2,5),true,(31571/250000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 23, 3, 26, 9],⟨areaIndex (2,5,8),true,(118821/1000000)⟩⟩, .regular ⟨.polynomial 11,[51, 2, 46, 41, 12],⟨areaIndex (1,3,9),true,(123119/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(123119/1000000)⟩, ⟨areaIndex (2,5,8),true,(118821/1000000)⟩, ⟨areaIndex (0,2,5),true,(31571/250000)⟩,
   ⟨areaIndex (3,5,9),true,(38731/200000)⟩, ⟨areaIndex (0,3,9),true,(35831/250000)⟩, ⟨areaIndex (2,5,7),true,(28879/250000)⟩,
   ⟨areaIndex (2,3,7),true,(99219/1000000)⟩, ⟨areaIndex (0,2,7),true,(53923/500000)⟩, ⟨areaIndex (0,2,8),true,(28171/250000)⟩,
   ⟨areaIndex (0,2,5),true,(123671/1000000)⟩, ⟨areaIndex (2,4,8),false,(158399/250000)⟩, ⟨areaIndex (4,5,7),false,(158399/250000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[26, 69, 46, 61, 48, 7, 21],⟨areaIndex (1,4,7),true,(67099/500000)⟩⟩, .regular ⟨.polynomial 13,[54, 58, 35, 68, 53, 59, 24],⟨areaIndex (1,8,9),true,(124891/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[43, 67, 61, 56, 4, 1, 25],⟨areaIndex (1,5,7),true,(32771/250000)⟩⟩, .regular ⟨.polynomial 15,[47, 49, 6, 57, 45, 0, 16],⟨areaIndex (1,3,7),true,(119901/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[10, 2, 40, 4, 47, 50, 21],⟨areaIndex (3,7,8),true,(52713/500000)⟩⟩, .regular ⟨.polynomial 17,[45, 3, 41, 53, 44, 51, 22],⟨areaIndex (4,7,8),true,(120359/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[73, 42, 64, 60, 70, 46, 28],⟨areaIndex (1,4,8),true,(20771/200000)⟩⟩, .regular ⟨.polynomial 19,[51, 53, 57, 42, 62, 36, 26],⟨areaIndex (5,7,9),true,(105713/500000)⟩⟩,
   .regular ⟨.polynomial 20,[62, 4, 14],⟨areaIndex (1,2,3),true,(7803/25000)⟩⟩, .regular ⟨.polynomial 21,[15, 45, 4],⟨areaIndex (2,3,8),true,(59529/200000)⟩⟩,
   .regular ⟨.polynomial 22,[24, 50, 15],⟨areaIndex (4,5,7),false,(15277/25000)⟩⟩, .regular ⟨.polynomial 23,[51, 47, 5],⟨areaIndex (2,4,8),true,(306359/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(306359/1000000)⟩, ⟨areaIndex (4,5,7),false,(15277/25000)⟩, ⟨areaIndex (2,3,8),true,(59529/200000)⟩,
   ⟨areaIndex (1,2,3),true,(7803/25000)⟩, ⟨areaIndex (5,7,9),true,(105713/500000)⟩, ⟨areaIndex (1,4,8),true,(20771/200000)⟩,
   ⟨areaIndex (4,7,8),true,(120359/1000000)⟩, ⟨areaIndex (3,7,8),true,(52713/500000)⟩, ⟨areaIndex (1,3,7),true,(119901/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(32771/250000)⟩, ⟨areaIndex (1,8,9),true,(124891/1000000)⟩, ⟨areaIndex (1,4,7),true,(67099/500000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.support 24 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [0, 24] ⟨areaIndex (4,8,9),true,(103793/1000000)⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(7803/25000)⟩⟩,
   .regular ⟨.polynomial 26,[73],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 27,[48],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 28,[57],⟨areaIndex (2,3,4),false,(153/500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,1,3, false⟩,[37, 45, 73, 75, 85, 68, 67],⟨areaIndex (1,3,8),true,(123977/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,1,9, false⟩,[38, 46, 74, 76, 81, 66, 65],⟨areaIndex (1,8,9),true,(2423/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,9, true⟩,[39, 47, 75, 77, 23, 50, 22],⟨areaIndex (3,8,9),true,(56351/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,4, false⟩,[37, 55, 66, 74, 71, 65, 51],⟨areaIndex (3,4,7),true,(16883/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[38, 56, 67, 75, 3, 11, 1],⟨areaIndex (3,7,8),true,(43939/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[39, 57, 68, 76, 71, 63, 49],⟨areaIndex (4,5,7),true,(10919/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[40, 58, 69, 77, 16, 11, 10],⟨areaIndex (4,7,8),true,(28739/200000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(28739/200000)⟩, ⟨areaIndex (4,5,7),true,(10919/31250)⟩, ⟨areaIndex (3,7,8),true,(43939/250000)⟩,
   ⟨areaIndex (3,4,7),true,(16883/125000)⟩, ⟨areaIndex (3,8,9),true,(56351/500000)⟩, ⟨areaIndex (1,8,9),true,(2423/12500)⟩,
   ⟨areaIndex (1,3,8),true,(123977/500000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(7803/25000)⟩, ⟨areaIndex (4,8,9),true,(103793/1000000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[8, 54, 25, 14, 93, 92, 90],⟨areaIndex (0,1,8),true,(3281/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[9, 55, 26, 15, 11, 75],⟨areaIndex (1,5,8),true,(3603/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[10, 56, 27, 16, 10],⟨areaIndex (2,3,8),false,(695179/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[11, 57, 28, 17, 72, 41],⟨areaIndex (2,4,8),false,(302277/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[1, 6, 64, 34, 14, 78, 2],⟨areaIndex (1,5,7),true,(234689/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[43, 6, 34, 69, 74, 73],⟨areaIndex (2,3,7),true,(4167/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[44, 7, 35, 70, 14, 63],⟨areaIndex (3,5,7),false,(33157/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[45, 8, 36, 71, 73, 62, 34],⟨areaIndex (3,7,9),true,(104421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,0,2, false⟩,[46, 60, 33, 20, 93, 17],⟨areaIndex (0,2,8),true,(19447/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[5, 9, 69, 73, 102, 100, 8],⟨areaIndex (0,1,7),true,(26833/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 10, 70, 74, 95, 1],⟨areaIndex (0,2,7),true,(15701/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 11, 71, 75, 76, 36],⟨areaIndex (2,5,7),true,(62519/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(62519/500000)⟩, ⟨areaIndex (0,2,7),true,(15701/125000)⟩, ⟨areaIndex (0,1,7),true,(26833/250000)⟩,
   ⟨areaIndex (0,2,8),true,(19447/100000)⟩, ⟨areaIndex (3,7,9),true,(104421/1000000)⟩, ⟨areaIndex (3,5,7),false,(33157/50000)⟩,
   ⟨areaIndex (2,3,7),true,(4167/40000)⟩, ⟨areaIndex (1,5,7),true,(234689/1000000)⟩, ⟨areaIndex (2,4,8),false,(302277/500000)⟩,
   ⟨areaIndex (2,3,8),false,(695179/1000000)⟩, ⟨areaIndex (1,5,8),true,(3603/31250)⟩, ⟨areaIndex (0,1,8),true,(3281/31250)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 61, 14, 66, 104, 102, 2],⟨areaIndex (0,1,8),true,(107847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[26, 62, 13, 65, 98, 22, 2],⟨areaIndex (0,2,8),true,(14827/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[27, 63, 14, 66, 79, 2],⟨areaIndex (2,5,8),true,(124649/1000000)⟩⟩, .regular ⟨.polynomial 29,[93, 35, 9],⟨areaIndex (1,2,3),true,(79269/250000)⟩⟩,
   .regular ⟨.polynomial 30,[10, 76, 18],⟨areaIndex (2,3,8),true,(372931/1000000)⟩⟩, .regular ⟨.polynomial 0,[55, 81, 5],⟨areaIndex (4,5,7),false,(300779/500000)⟩⟩,
   .regular ⟨.polynomial 1,[56, 3, 70],⟨areaIndex (2,4,8),false,(601947/1000000)⟩⟩, .regular ⟨.polynomial 31,[83, 79, 19],⟨areaIndex (2,4,8),true,(65939/200000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 79, 36],⟨areaIndex (2,5,9),true,(53683/125000)⟩⟩, .regular ⟨.polynomial 5,[90, 9, 89, 85, 59],⟨areaIndex (2,3,7),true,(106271/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[91, 1, 88, 87, 30],⟨areaIndex (2,4,9),true,(156581/1000000)⟩⟩, .regular ⟨.polynomial 6,[88, 83, 87, 8, 4],⟨areaIndex (2,5,7),true,(1581/12500)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(1581/12500)⟩, ⟨areaIndex (2,4,9),true,(156581/1000000)⟩, ⟨areaIndex (2,3,7),true,(106271/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(53683/125000)⟩, ⟨areaIndex (2,4,8),true,(65939/200000)⟩, ⟨areaIndex (2,4,8),false,(601947/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(300779/500000)⟩, ⟨areaIndex (2,3,8),true,(372931/1000000)⟩, ⟨areaIndex (1,2,3),true,(79269/250000)⟩,
   ⟨areaIndex (2,5,8),true,(124649/1000000)⟩, ⟨areaIndex (0,2,8),true,(14827/62500)⟩, ⟨areaIndex (0,1,8),true,(107847/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 34,[8, 79, 99, 90, 31],⟨areaIndex (1,3,9),true,(81493/500000)⟩⟩, .regular ⟨.polynomial 8,[93, 80, 91, 82, 32],⟨areaIndex (3,5,9),true,(119593/500000)⟩⟩,
   .regular ⟨.polynomial 35,[9, 81, 92, 82, 33],⟨areaIndex (3,8,9),true,(70803/500000)⟩⟩, .regular ⟨.polynomial 36,[92, 82, 4, 84, 34],⟨areaIndex (4,5,9),true,(258509/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[8, 83, 5, 84, 35],⟨areaIndex (4,8,9),true,(147789/1000000)⟩⟩, .regular ⟨.polynomial 10,[94, 78, 5, 81, 11],⟨areaIndex (2,5,8),true,(25369/200000)⟩⟩,
   .regular ⟨.polynomial 15,[98, 100, 4, 108, 96, 25, 67],⟨areaIndex (1,3,7),true,(137453/1000000)⟩⟩, .regular ⟨.polynomial 38,[100, 102, 88, 107, 96, 6, 39],⟨areaIndex (1,4,9),true,(245831/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[96, 37, 92, 0, 12, 102, 73],⟨areaIndex (4,7,8),true,(37877/250000)⟩⟩, .regular ⟨.polynomial 39,[108, 9, 36, 43, 2, 98, 41],⟨areaIndex (1,4,7),true,(182219/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 44, 104, 102, 9, 10, 71],⟨areaIndex (1,3,7),true,(29803/200000)⟩⟩, .regular ⟨.polynomial 18,[126, 95, 117, 113, 22, 99, 81],⟨areaIndex (1,4,8),true,(13517/125000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(13517/125000)⟩, ⟨areaIndex (1,3,7),true,(29803/200000)⟩, ⟨areaIndex (1,4,7),true,(182219/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(37877/250000)⟩, ⟨areaIndex (1,4,9),true,(245831/1000000)⟩, ⟨areaIndex (1,3,7),true,(137453/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(25369/200000)⟩, ⟨areaIndex (4,8,9),true,(147789/1000000)⟩, ⟨areaIndex (4,5,9),true,(258509/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70803/500000)⟩, ⟨areaIndex (3,5,9),true,(119593/500000)⟩, ⟨areaIndex (1,3,9),true,(81493/500000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 19,[104, 106, 110, 95, 46, 28, 79],⟨areaIndex (5,7,9),true,(241757/1000000)⟩⟩, .regular ⟨.polynomial 41,[106, 0, 94, 96, 102, 29, 45],⟨areaIndex (4,7,9),true,(1719/12500)⟩⟩,
   .regular ⟨.polynomial 20,[116, 3, 16],⟨areaIndex (1,2,3),true,(174143/500000)⟩⟩, .regular ⟨.polynomial 42,[117, 5, 103],⟨areaIndex (1,2,4),true,(368219/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[18, 100, 42],⟨areaIndex (2,3,8),true,(375027/1000000)⟩⟩, .regular ⟨.polynomial 22,[79, 105, 17],⟨areaIndex (4,5,7),false,(150029/250000)⟩⟩,
   .regular ⟨.polynomial 23,[106, 102, 9],⟨areaIndex (2,4,8),true,(84377/250000)⟩⟩, .regular ⟨.polynomial 43,[15],⟨areaIndex (2,5,9),false,(741491/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5],⟨areaIndex (1,2,5),true,(174143/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[86, 104, 115, 123, 51, 4, 18],⟨areaIndex (3,7,8),true,(41703/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[87, 105, 116, 124, 119, 111, 18],⟨areaIndex (4,5,7),true,(378917/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[88, 106, 117, 125, 11, 4, 18],⟨areaIndex (4,7,8),true,(80557/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(80557/500000)⟩, ⟨areaIndex (4,5,7),true,(378917/1000000)⟩, ⟨areaIndex (3,7,8),true,(41703/200000)⟩,
   ⟨areaIndex (1,2,5),true,(174143/500000)⟩, ⟨areaIndex (2,5,9),false,(741491/1000000)⟩, ⟨areaIndex (2,4,8),true,(84377/250000)⟩,
   ⟨areaIndex (4,5,7),false,(150029/250000)⟩, ⟨areaIndex (2,3,8),true,(375027/1000000)⟩, ⟨areaIndex (1,2,4),true,(368219/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(174143/500000)⟩, ⟨areaIndex (4,7,9),true,(1719/12500)⟩, ⟨areaIndex (5,7,9),true,(241757/1000000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[56, 102, 18, 7, 117, 86],⟨areaIndex (2,4,8),false,(595707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[87, 2, 25, 113, 9, 4],⟨areaIndex (1,2,7),true,(96343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[88, 3, 26, 114, 119, 118],⟨areaIndex (2,3,7),true,(26647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[89, 4, 27, 115, 59, 108],⟨areaIndex (3,5,7),false,(649763/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[90, 5, 28, 116, 118, 107, 26],⟨areaIndex (3,7,9),true,(109587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[91, 105, 23, 10, 119, 108, 27],⟨areaIndex (3,8,9),true,(153199/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[5, 6, 114, 118, 147, 145, 41],⟨areaIndex (0,1,7),true,(10799/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[6, 7, 115, 119, 140, 41],⟨areaIndex (0,2,7),true,(134149/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[7, 8, 116, 120, 121, 26],⟨areaIndex (2,5,7),true,(128147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 106, 11, 111, 149, 147, 2],⟨areaIndex (0,1,8),true,(108247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[16, 107, 10, 110, 143, 67, 2],⟨areaIndex (0,2,8),true,(31081/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[17, 108, 11, 111, 124, 2],⟨areaIndex (2,5,8),true,(7963/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(7963/62500)⟩, ⟨areaIndex (0,2,8),true,(31081/125000)⟩, ⟨areaIndex (0,1,8),true,(108247/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(128147/1000000)⟩, ⟨areaIndex (0,2,7),true,(134149/1000000)⟩, ⟨areaIndex (0,1,7),true,(10799/100000)⟩,
   ⟨areaIndex (3,8,9),true,(153199/1000000)⟩, ⟨areaIndex (3,7,9),true,(109587/1000000)⟩, ⟨areaIndex (3,5,7),false,(649763/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26647/250000)⟩, ⟨areaIndex (1,2,7),true,(96343/1000000)⟩, ⟨areaIndex (2,4,8),false,(595707/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 29,[10, 25, 9],⟨areaIndex (1,2,3),true,(175973/500000)⟩⟩, .regular ⟨.polynomial 44,[11, 27, 125],⟨areaIndex (1,2,4),true,(185781/500000)⟩⟩,
   .regular ⟨.polynomial 0,[100, 126, 5],⟨areaIndex (4,5,7),false,(598449/1000000)⟩⟩, .regular ⟨.polynomial 31,[127, 123, 15],⟨areaIndex (2,4,8),true,(173557/500000)⟩⟩,
   .regular ⟨.polynomial 32,[7, 123, 27],⟨areaIndex (2,5,9),true,(57863/125000)⟩⟩, .regular ⟨.polynomial 45,[3, 8, 20, 129, 103],⟨areaIndex (1,2,7),true,(19523/200000)⟩⟩,
   .regular ⟨.polynomial 5,[135, 9, 134, 130, 104],⟨areaIndex (2,3,7),true,(21391/200000)⟩⟩, .regular ⟨.polynomial 33,[136, 2, 133, 132, 75],⟨areaIndex (2,4,9),true,(5101/31250)⟩⟩,
   .regular ⟨.polynomial 6,[133, 128, 132, 8, 19],⟨areaIndex (2,5,7),true,(25647/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 124, 144, 135, 76],⟨areaIndex (1,3,9),true,(173583/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[161, 6, 152, 8, 117],⟨areaIndex (1,4,8),true,(115927/1000000)⟩⟩, .regular ⟨.polynomial 36,[136, 126, 3, 128, 78],⟨areaIndex (4,5,9),true,(260531/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(260531/1000000)⟩, ⟨areaIndex (1,4,8),true,(115927/1000000)⟩, ⟨areaIndex (1,3,9),true,(173583/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(25647/200000)⟩, ⟨areaIndex (2,4,9),true,(5101/31250)⟩, ⟨areaIndex (2,3,7),true,(21391/200000)⟩,
   ⟨areaIndex (1,2,7),true,(19523/200000)⟩, ⟨areaIndex (2,5,9),true,(57863/125000)⟩, ⟨areaIndex (2,4,8),true,(173557/500000)⟩,
   ⟨areaIndex (4,5,7),false,(598449/1000000)⟩, ⟨areaIndex (1,2,4),true,(185781/500000)⟩, ⟨areaIndex (1,2,3),true,(175973/500000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 37,[8, 127, 4, 128, 79],⟨areaIndex (4,8,9),true,(31021/200000)⟩⟩, .regular ⟨.polynomial 10,[138, 122, 4, 125, 10],⟨areaIndex (2,5,8),true,(3993/31250)⟩⟩,
   .regular ⟨.polynomial 47,[149, 9, 129, 29, 4, 139, 82],⟨areaIndex (1,4,9),true,(280403/1000000)⟩⟩, .regular ⟨.polynomial 40,[22, 30, 145, 143, 5, 6, 31],⟨areaIndex (1,3,7),true,(168537/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 31, 146, 141, 1, 7, 32],⟨areaIndex (1,4,7),true,(200131/1000000)⟩⟩, .regular ⟨.polynomial 19,[145, 147, 151, 136, 32, 24, 120],⟨areaIndex (5,7,9),true,(15649/62500)⟩⟩,
   .regular ⟨.polynomial 20,[12, 2, 11],⟨areaIndex (1,2,3),true,(373107/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 2, 143],⟨areaIndex (1,2,4),true,(195373/500000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 140, 34],⟨areaIndex (2,3,8),true,(40847/100000)⟩⟩, .regular ⟨.polynomial 22,[119, 145, 12],⟨areaIndex (4,5,7),false,(598361/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[10],⟨areaIndex (2,5,9),false,(739469/1000000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(373107/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(373107/1000000)⟩, ⟨areaIndex (2,5,9),false,(739469/1000000)⟩, ⟨areaIndex (4,5,7),false,(598361/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(40847/100000)⟩, ⟨areaIndex (1,2,4),true,(195373/500000)⟩, ⟨areaIndex (1,2,3),true,(373107/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(15649/62500)⟩, ⟨areaIndex (1,4,7),true,(200131/1000000)⟩, ⟨areaIndex (1,3,7),true,(168537/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(280403/1000000)⟩, ⟨areaIndex (2,5,8),true,(3993/31250)⟩, ⟨areaIndex (4,8,9),true,(31021/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[125, 143, 154, 18, 90, 3, 30],⟨areaIndex (3,7,8),true,(13883/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[126, 144, 155, 19, 158, 150, 13],⟨areaIndex (4,5,7),true,(380143/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[127, 145, 156, 20, 15, 22, 13],⟨areaIndex (4,7,8),true,(169551/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[95, 141, 13, 6, 156, 125],⟨areaIndex (2,4,8),false,(594681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[126, 2, 19, 152, 8, 4],⟨areaIndex (1,2,7),true,(103473/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[127, 3, 20, 153, 158, 157],⟨areaIndex (2,3,7),true,(53487/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[128, 4, 21, 154, 98, 147],⟨areaIndex (3,5,7),false,(647621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 4, 151, 155, 184, 182, 33],⟨areaIndex (0,1,7),true,(108079/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 5, 152, 156, 177, 33],⟨areaIndex (0,2,7),true,(68083/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 6, 153, 157, 158, 19],⟨areaIndex (2,5,7),true,(64257/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 143, 9, 148, 186, 184, 2],⟨areaIndex (0,1,8),true,(10831/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 144, 8, 147, 180, 104, 2],⟨areaIndex (0,2,8),true,(126079/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(126079/500000)⟩, ⟨areaIndex (0,1,8),true,(10831/100000)⟩, ⟨areaIndex (2,5,7),true,(64257/500000)⟩,
   ⟨areaIndex (0,2,7),true,(68083/500000)⟩, ⟨areaIndex (0,1,7),true,(108079/1000000)⟩, ⟨areaIndex (3,5,7),false,(647621/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(53487/500000)⟩, ⟨areaIndex (1,2,7),true,(103473/1000000)⟩, ⟨areaIndex (2,4,8),false,(594681/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(169551/1000000)⟩, ⟨areaIndex (4,5,7),true,(380143/1000000)⟩, ⟨areaIndex (3,7,8),true,(13883/62500)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[14, 145, 9, 148, 161, 2],⟨areaIndex (2,5,8),true,(63919/500000)⟩⟩, .regular ⟨.polynomial 29,[8, 21, 7],⟨areaIndex (1,2,3),true,(47373/125000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 21, 162],⟨areaIndex (1,2,4),true,(99151/250000)⟩⟩, .regular ⟨.polynomial 30,[9, 159, 14],⟨areaIndex (2,3,8),true,(211051/500000)⟩⟩,
   .regular ⟨.polynomial 0,[138, 164, 6],⟨areaIndex (4,5,7),false,(299041/500000)⟩⟩, .regular ⟨.polynomial 31,[165, 161, 14],⟨areaIndex (2,4,8),true,(355551/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 161, 24],⟨areaIndex (2,5,9),true,(235949/500000)⟩⟩, .regular ⟨.polynomial 45,[4, 9, 19, 167, 141],⟨areaIndex (1,2,7),true,(26131/250000)⟩⟩,
   .regular ⟨.polynomial 5,[173, 10, 172, 168, 142],⟨areaIndex (2,3,7),true,(26759/250000)⟩⟩, .regular ⟨.polynomial 33,[174, 2, 171, 170, 113],⟨areaIndex (2,4,9),true,(165021/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[171, 166, 170, 9, 18],⟨areaIndex (2,5,7),true,(32131/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 162, 182, 173, 114],⟨areaIndex (1,3,9),true,(181801/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(181801/1000000)⟩, ⟨areaIndex (2,5,7),true,(32131/250000)⟩, ⟨areaIndex (2,4,9),true,(165021/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(26759/250000)⟩, ⟨areaIndex (1,2,7),true,(26131/250000)⟩, ⟨areaIndex (2,5,9),true,(235949/500000)⟩,
   ⟨areaIndex (2,4,8),true,(355551/1000000)⟩, ⟨areaIndex (4,5,7),false,(299041/500000)⟩, ⟨areaIndex (2,3,8),true,(211051/500000)⟩,
   ⟨areaIndex (1,2,4),true,(99151/250000)⟩, ⟨areaIndex (1,2,3),true,(47373/125000)⟩, ⟨areaIndex (2,5,8),true,(63919/500000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 35,[8, 163, 174, 164, 115],⟨areaIndex (3,8,9),true,(3131/20000)⟩⟩, .regular ⟨.polynomial 46,[200, 7, 191, 10, 156],⟨areaIndex (1,4,8),true,(60281/500000)⟩⟩,
   .regular ⟨.polynomial 36,[175, 165, 4, 167, 117],⟨areaIndex (4,5,9),true,(10443/40000)⟩⟩, .regular ⟨.polynomial 37,[9, 166, 5, 167, 118],⟨areaIndex (4,8,9),true,(158213/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[177, 161, 5, 164, 11],⟨areaIndex (2,5,8),true,(1279/10000)⟩⟩, .regular ⟨.polynomial 39,[188, 6, 116, 29, 37, 178, 121],⟨areaIndex (1,4,7),true,(215579/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[61, 30, 184, 182, 6, 7, 31],⟨areaIndex (1,3,7),true,(43543/250000)⟩⟩, .regular ⟨.polynomial 19,[183, 185, 189, 174, 31, 62, 158],⟨areaIndex (5,7,9),true,(3978/15625)⟩⟩,
   .regular ⟨.polynomial 20,[12, 1, 11],⟨areaIndex (1,2,3),true,(96433/250000)⟩⟩, .regular ⟨.polynomial 42,[13, 3, 181],⟨areaIndex (1,2,4),true,(413103/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 178, 33],⟨areaIndex (2,3,8),true,(105541/250000)⟩⟩, .regular ⟨.polynomial 22,[157, 183, 12],⟨areaIndex (4,5,7),false,(74759/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(74759/125000)⟩, ⟨areaIndex (2,3,8),true,(105541/250000)⟩, ⟨areaIndex (1,2,4),true,(413103/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(96433/250000)⟩, ⟨areaIndex (5,7,9),true,(3978/15625)⟩, ⟨areaIndex (1,3,7),true,(43543/250000)⟩,
   ⟨areaIndex (1,4,7),true,(215579/1000000)⟩, ⟨areaIndex (2,5,8),true,(1279/10000)⟩, ⟨areaIndex (4,8,9),true,(158213/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(10443/40000)⟩, ⟨areaIndex (1,4,8),true,(60281/500000)⟩, ⟨areaIndex (3,8,9),true,(3131/20000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 43,[9],⟨areaIndex (2,5,9),false,(29557/40000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(96433/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[163, 181, 192, 18, 128, 3, 13],⟨areaIndex (3,7,8),true,(28357/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[164, 182, 193, 19, 196, 188, 12],⟨areaIndex (4,5,7),true,(47559/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[165, 183, 194, 20, 14, 22, 12],⟨areaIndex (4,7,8),true,(17517/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[133, 179, 12, 6, 194, 163],⟨areaIndex (2,4,8),false,(37159/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[164, 2, 19, 190, 8, 4],⟨areaIndex (1,2,7),true,(108549/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[165, 3, 20, 191, 196, 195],⟨areaIndex (2,3,7),true,(53519/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[166, 4, 21, 192, 136, 185],⟨areaIndex (3,5,7),false,(647269/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[3, 4, 189, 193, 222, 220, 34],⟨areaIndex (0,1,7),true,(27023/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[4, 5, 190, 194, 215, 34],⟨areaIndex (0,2,7),true,(68373/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[5, 6, 191, 195, 196, 18],⟨areaIndex (2,5,7),true,(128563/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(128563/1000000)⟩, ⟨areaIndex (0,2,7),true,(68373/500000)⟩, ⟨areaIndex (0,1,7),true,(27023/250000)⟩,
   ⟨areaIndex (3,5,7),false,(647269/1000000)⟩, ⟨areaIndex (2,3,7),true,(53519/500000)⟩, ⟨areaIndex (1,2,7),true,(108549/1000000)⟩,
   ⟨areaIndex (2,4,8),false,(37159/62500)⟩, ⟨areaIndex (4,7,8),true,(17517/100000)⟩, ⟨areaIndex (4,5,7),true,(47559/125000)⟩,
   ⟨areaIndex (3,7,8),true,(28357/125000)⟩, ⟨areaIndex (1,2,5),true,(96433/250000)⟩, ⟨areaIndex (2,5,9),false,(29557/40000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[3, 181, 9, 186, 224, 222, 2],⟨areaIndex (0,1,8),true,(108321/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[13, 182, 8, 185, 218, 142, 2],⟨areaIndex (0,2,8),true,(63469/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[14, 183, 9, 186, 199, 2],⟨areaIndex (2,5,8),true,(31977/250000)⟩⟩, .regular ⟨.polynomial 29,[8, 20, 7],⟨areaIndex (1,2,3),true,(389759/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[9, 22, 200],⟨areaIndex (1,2,4),true,(52141/125000)⟩⟩, .regular ⟨.polynomial 30,[9, 197, 14],⟨areaIndex (2,3,8),true,(213447/500000)⟩⟩,
   .regular ⟨.polynomial 0,[176, 202, 6],⟨areaIndex (4,5,7),false,(598033/1000000)⟩⟩, .regular ⟨.polynomial 31,[203, 199, 14],⟨areaIndex (2,4,8),true,(36117/100000)⟩⟩,
   .regular ⟨.polynomial 32,[8, 199, 24],⟨areaIndex (2,5,9),true,(95231/200000)⟩⟩, .regular ⟨.polynomial 45,[4, 9, 19, 205, 179],⟨areaIndex (1,2,7),true,(273/2500)⟩⟩,
   .regular ⟨.polynomial 5,[211, 10, 210, 206, 180],⟨areaIndex (2,3,7),true,(53523/500000)⟩⟩, .regular ⟨.polynomial 33,[212, 2, 209, 208, 151],⟨areaIndex (2,4,9),true,(165867/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(165867/1000000)⟩, ⟨areaIndex (2,3,7),true,(53523/500000)⟩, ⟨areaIndex (1,2,7),true,(273/2500)⟩,
   ⟨areaIndex (2,5,9),true,(95231/200000)⟩, ⟨areaIndex (2,4,8),true,(36117/100000)⟩, ⟨areaIndex (4,5,7),false,(598033/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(213447/500000)⟩, ⟨areaIndex (1,2,4),true,(52141/125000)⟩, ⟨areaIndex (1,2,3),true,(389759/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(31977/250000)⟩, ⟨areaIndex (0,2,8),true,(63469/250000)⟩, ⟨areaIndex (0,1,8),true,(108321/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 6,[209, 204, 208, 9, 18],⟨areaIndex (2,5,7),true,(32141/250000)⟩⟩, .regular ⟨.polynomial 34,[9, 200, 220, 211, 152],⟨areaIndex (1,3,9),true,(46269/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8, 201, 212, 202, 153],⟨areaIndex (3,8,9),true,(158007/1000000)⟩⟩, .regular ⟨.polynomial 46,[238, 7, 229, 10, 194],⟨areaIndex (1,4,8),true,(24817/200000)⟩⟩,
   .regular ⟨.polynomial 36,[213, 203, 4, 205, 155],⟨areaIndex (4,5,9),true,(65333/250000)⟩⟩, .regular ⟨.polynomial 37,[9, 204, 5, 205, 156],⟨areaIndex (4,8,9),true,(160177/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[215, 199, 5, 202, 11],⟨areaIndex (2,5,8),true,(31979/250000)⟩⟩, .regular ⟨.polynomial 39,[226, 6, 154, 29, 36, 216, 159],⟨areaIndex (1,4,7),true,(11089/50000)⟩⟩,
   .regular ⟨.polynomial 40,[99, 30, 222, 220, 6, 7, 31],⟨areaIndex (1,3,7),true,(176753/1000000)⟩⟩, .regular ⟨.polynomial 19,[221, 223, 227, 212, 31, 100, 196],⟨areaIndex (5,7,9),true,(256733/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[12, 1, 11],⟨areaIndex (1,2,3),true,(392999/1000000)⟩⟩, .regular ⟨.polynomial 42,[13, 3, 219],⟨areaIndex (1,2,4),true,(21199/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(21199/50000)⟩, ⟨areaIndex (1,2,3),true,(392999/1000000)⟩, ⟨areaIndex (5,7,9),true,(256733/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(176753/1000000)⟩, ⟨areaIndex (1,4,7),true,(11089/50000)⟩, ⟨areaIndex (2,5,8),true,(31979/250000)⟩,
   ⟨areaIndex (4,8,9),true,(160177/1000000)⟩, ⟨areaIndex (4,5,9),true,(65333/250000)⟩, ⟨areaIndex (1,4,8),true,(24817/200000)⟩,
   ⟨areaIndex (3,8,9),true,(158007/1000000)⟩, ⟨areaIndex (1,3,9),true,(46269/250000)⟩, ⟨areaIndex (2,5,7),true,(32141/250000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 21,[13, 216, 33],⟨areaIndex (2,3,8),true,(213451/500000)⟩⟩, .regular ⟨.polynomial 22,[195, 221, 12],⟨areaIndex (4,5,7),false,(37377/62500)⟩⟩,
   .regular ⟨.polynomial 43,[9],⟨areaIndex (2,5,9),false,(184667/250000)⟩⟩, .regular ⟨.polynomial 25,[4],⟨areaIndex (1,2,5),true,(392999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[201, 219, 230, 18, 166, 3, 13],⟨areaIndex (3,7,8),true,(3573/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[202, 220, 231, 19, 234, 226, 12],⟨areaIndex (4,5,7),true,(95157/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[203, 221, 232, 20, 14, 22, 12],⟨areaIndex (4,7,8),true,(89559/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[171, 217, 12, 6, 232, 201],⟨areaIndex (2,4,8),false,(594527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[202, 2, 19, 228, 8, 4],⟨areaIndex (1,2,7),true,(1111/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[203, 3, 20, 229, 234, 233],⟨areaIndex (2,3,7),true,(107047/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[2, 3, 226, 230, 259, 257, 33],⟨areaIndex (0,1,7),true,(54047/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[3, 4, 227, 231, 252, 33],⟨areaIndex (0,2,7),true,(137019/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(137019/1000000)⟩, ⟨areaIndex (0,1,7),true,(54047/500000)⟩, ⟨areaIndex (2,3,7),true,(107047/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1111/10000)⟩, ⟨areaIndex (2,4,8),false,(594527/1000000)⟩, ⟨areaIndex (4,7,8),true,(89559/500000)⟩,
   ⟨areaIndex (4,5,7),true,(95157/250000)⟩, ⟨areaIndex (3,7,8),true,(3573/15625)⟩, ⟨areaIndex (1,2,5),true,(392999/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(184667/250000)⟩, ⟨areaIndex (4,5,7),false,(37377/62500)⟩, ⟨areaIndex (2,3,8),true,(213451/500000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[4, 5, 228, 232, 233, 17],⟨areaIndex (2,5,7),true,(128569/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[11, 218, 6, 221, 254, 178, 1],⟨areaIndex (0,2,8),true,(63743/250000)⟩⟩,
   .regular ⟨.polynomial 29,[5, 17, 4],⟨areaIndex (1,2,3),true,(3949/10000)⟩⟩, .regular ⟨.polynomial 44,[6, 19, 235],⟨areaIndex (1,2,4),true,(10647/25000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 232, 11],⟨areaIndex (2,3,8),true,(428719/1000000)⟩⟩, .regular ⟨.polynomial 0,[211, 237, 4],⟨areaIndex (4,5,7),false,(598027/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[238, 234, 11],⟨areaIndex (2,4,8),true,(182559/500000)⟩⟩, .regular ⟨.polynomial 32,[6, 234, 21],⟨areaIndex (2,5,9),true,(239151/500000)⟩⟩,
   .regular ⟨.polynomial 45,[4, 7, 16, 240, 214],⟨areaIndex (1,2,7),true,(111401/1000000)⟩⟩, .regular ⟨.polynomial 5,[246, 8, 245, 241, 215],⟨areaIndex (2,3,7),true,(13381/125000)⟩⟩,
   .regular ⟨.polynomial 33,[247, 2, 244, 243, 186],⟨areaIndex (2,4,9),true,(33259/200000)⟩⟩, .regular ⟨.polynomial 34,[8, 234, 254, 245, 186],⟨areaIndex (1,3,9),true,(93319/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(93319/500000)⟩, ⟨areaIndex (2,4,9),true,(33259/200000)⟩, ⟨areaIndex (2,3,7),true,(13381/125000)⟩,
   ⟨areaIndex (1,2,7),true,(111401/1000000)⟩, ⟨areaIndex (2,5,9),true,(239151/500000)⟩, ⟨areaIndex (2,4,8),true,(182559/500000)⟩,
   ⟨areaIndex (4,5,7),false,(598027/1000000)⟩, ⟨areaIndex (2,3,8),true,(428719/1000000)⟩, ⟨areaIndex (1,2,4),true,(10647/25000)⟩,
   ⟨areaIndex (1,2,3),true,(3949/10000)⟩, ⟨areaIndex (0,2,8),true,(63743/250000)⟩, ⟨areaIndex (2,5,7),true,(128569/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 35,[7, 235, 246, 236, 187],⟨areaIndex (3,8,9),true,(158561/1000000)⟩⟩, .regular ⟨.polynomial 46,[272, 6, 263, 9, 228],⟨areaIndex (1,4,8),true,(125917/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[247, 237, 3, 239, 189],⟨areaIndex (4,5,9),true,(130731/500000)⟩⟩, .regular ⟨.polynomial 37,[8, 238, 4, 239, 190],⟨areaIndex (4,8,9),true,(161507/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[249, 233, 15, 236, 10],⟨areaIndex (2,5,8),true,(63959/500000)⟩⟩, .regular ⟨.polynomial 39,[260, 16, 188, 25, 32, 250, 193],⟨areaIndex (1,4,7),true,(224839/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[133, 26, 256, 254, 6, 17, 27],⟨areaIndex (1,3,7),true,(35633/200000)⟩⟩, .regular ⟨.polynomial 19,[255, 257, 261, 246, 27, 134, 230],⟨areaIndex (5,7,9),true,(51593/200000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 1, 10],⟨areaIndex (1,2,3),true,(198307/500000)⟩⟩, .regular ⟨.polynomial 42,[12, 3, 253],⟨areaIndex (1,2,4),true,(10731/25000)⟩⟩,
   .regular ⟨.polynomial 21,[12, 250, 29],⟨areaIndex (2,3,8),true,(5359/12500)⟩⟩, .regular ⟨.polynomial 43,[8],⟨areaIndex (2,5,9),false,(369269/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(369269/500000)⟩, ⟨areaIndex (2,3,8),true,(5359/12500)⟩, ⟨areaIndex (1,2,4),true,(10731/25000)⟩,
   ⟨areaIndex (1,2,3),true,(198307/500000)⟩, ⟨areaIndex (5,7,9),true,(51593/200000)⟩, ⟨areaIndex (1,3,7),true,(35633/200000)⟩,
   ⟨areaIndex (1,4,7),true,(224839/1000000)⟩, ⟨areaIndex (2,5,8),true,(63959/500000)⟩, ⟨areaIndex (4,8,9),true,(161507/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(130731/500000)⟩, ⟨areaIndex (1,4,8),true,(125917/1000000)⟩, ⟨areaIndex (3,8,9),true,(158561/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(198307/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[234, 252, 263, 16, 199, 2, 12],⟨areaIndex (3,7,8),true,(114683/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[235, 253, 264, 17, 267, 259, 11],⟨areaIndex (4,5,7),true,(380707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[236, 254, 265, 18, 13, 20, 11],⟨areaIndex (4,7,8),true,(181417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[204, 250, 11, 5, 265, 234],⟨areaIndex (2,4,8),false,(148631/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[235, 2, 28, 261, 7, 4],⟨areaIndex (1,2,7),true,(56169/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,0,2, false⟩,[1, 2, 258, 262, 283, 28],⟨areaIndex (0,2,7),true,(137191/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[2, 3, 259, 263, 264, 14],⟨areaIndex (2,5,7),true,(12857/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[26, 249, 4, 252, 285, 209, 1],⟨areaIndex (0,2,8),true,(63903/250000)⟩⟩, .regular ⟨.polynomial 29,[3, 14, 23],⟨areaIndex (1,2,3),true,(397551/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[4, 16, 266],⟨areaIndex (1,2,4),true,(430177/1000000)⟩⟩, .regular ⟨.polynomial 30,[25, 263, 9],⟨areaIndex (2,3,8),true,(214707/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(214707/500000)⟩, ⟨areaIndex (1,2,4),true,(430177/1000000)⟩, ⟨areaIndex (1,2,3),true,(397551/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(63903/250000)⟩, ⟨areaIndex (2,5,7),true,(12857/100000)⟩, ⟨areaIndex (0,2,7),true,(137191/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(56169/500000)⟩, ⟨areaIndex (2,4,8),false,(148631/250000)⟩, ⟨areaIndex (4,7,8),true,(181417/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(380707/1000000)⟩, ⟨areaIndex (3,7,8),true,(114683/500000)⟩, ⟨areaIndex (1,2,5),true,(198307/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 0,[242, 268, 4],⟨areaIndex (4,5,7),false,(299013/500000)⟩⟩, .regular ⟨.polynomial 31,[269, 265, 9],⟨areaIndex (2,4,8),true,(367417/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[6, 265, 18],⟨areaIndex (2,5,9),true,(95907/200000)⟩⟩, .regular ⟨.polynomial 4,[292, 267, 6, 271, 10],⟨areaIndex (0,2,7),true,(137291/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 8, 15, 272, 246],⟨areaIndex (1,2,7),true,(22497/200000)⟩⟩, .regular ⟨.polynomial 33,[278, 2, 275, 274, 217],⟨areaIndex (2,4,9),true,(8327/50000)⟩⟩,
   .regular ⟨.polynomial 34,[8, 265, 285, 276, 217],⟨areaIndex (1,3,9),true,(46861/250000)⟩⟩, .regular ⟨.polynomial 35,[7, 266, 277, 267, 218],⟨areaIndex (3,8,9),true,(39693/250000)⟩⟩,
   .regular ⟨.polynomial 46,[303, 6, 294, 9, 259],⟨areaIndex (1,4,8),true,(126893/1000000)⟩⟩, .regular ⟨.polynomial 36,[278, 268, 3, 270, 220],⟨areaIndex (4,5,9),true,(8173/31250)⟩⟩,
   .regular ⟨.polynomial 37,[8, 269, 4, 270, 221],⟨areaIndex (4,8,9),true,(162281/1000000)⟩⟩, .regular ⟨.polynomial 10,[280, 264, 15, 267, 10],⟨areaIndex (2,5,8),true,(127919/1000000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(127919/1000000)⟩, ⟨areaIndex (4,8,9),true,(162281/1000000)⟩, ⟨areaIndex (4,5,9),true,(8173/31250)⟩,
   ⟨areaIndex (1,4,8),true,(126893/1000000)⟩, ⟨areaIndex (3,8,9),true,(39693/250000)⟩, ⟨areaIndex (1,3,9),true,(46861/250000)⟩,
   ⟨areaIndex (2,4,9),true,(8327/50000)⟩, ⟨areaIndex (1,2,7),true,(22497/200000)⟩, ⟨areaIndex (0,2,7),true,(137291/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(95907/200000)⟩, ⟨areaIndex (2,4,8),true,(367417/1000000)⟩, ⟨areaIndex (4,5,7),false,(299013/500000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[291, 16, 219, 23, 29, 281, 224],⟨areaIndex (1,4,7),true,(113229/500000)⟩⟩, .regular ⟨.polynomial 40,[164, 24, 287, 285, 6, 17, 25],⟨areaIndex (1,3,7),true,(89437/500000)⟩⟩,
   .regular ⟨.polynomial 19,[286, 288, 292, 277, 25, 165, 261],⟨areaIndex (5,7,9),true,(129289/500000)⟩⟩, .regular ⟨.polynomial 20,[10, 1, 41],⟨areaIndex (1,2,3),true,(398407/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[11, 3, 284],⟨areaIndex (1,2,4),true,(431943/1000000)⟩⟩, .regular ⟨.polynomial 43,[7],⟨areaIndex (2,5,9),false,(23077/31250)⟩⟩,
   .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(398407/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[264, 282, 293, 14, 229, 19, 11],⟨areaIndex (3,7,8),true,(22963/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[265, 283, 294, 15, 297, 289, 10],⟨areaIndex (4,5,7),true,(23797/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[266, 284, 295, 16, 12, 19, 10],⟨areaIndex (4,7,8),true,(182687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[234, 280, 10, 22, 295, 264],⟨areaIndex (2,4,8),false,(594523/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[265, 2, 27, 291, 6, 4],⟨areaIndex (1,2,7),true,(56483/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(56483/500000)⟩, ⟨areaIndex (2,4,8),false,(594523/1000000)⟩, ⟨areaIndex (4,7,8),true,(182687/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(23797/62500)⟩, ⟨areaIndex (3,7,8),true,(22963/100000)⟩, ⟨areaIndex (1,2,5),true,(398407/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(23077/31250)⟩, ⟨areaIndex (1,2,4),true,(431943/1000000)⟩, ⟨areaIndex (1,2,3),true,(398407/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(129289/500000)⟩, ⟨areaIndex (1,3,7),true,(89437/500000)⟩, ⟨areaIndex (1,4,7),true,(113229/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,2,5, true⟩,[1, 2, 288, 292, 293, 12],⟨areaIndex (2,5,7),true,(128571/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[24, 278, 3, 281, 314, 238, 21],⟨areaIndex (0,2,8),true,(255967/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[2, 12, 52],⟨areaIndex (1,2,3),true,(49861/125000)⟩⟩, .regular ⟨.polynomial 44,[3, 14, 295],⟨areaIndex (1,2,4),true,(54053/125000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 292, 8],⟨areaIndex (2,3,8),true,(214839/500000)⟩⟩, .regular ⟨.polynomial 0,[271, 297, 4],⟨areaIndex (4,5,7),false,(23921/40000)⟩⟩,
   .regular ⟨.polynomial 31,[298, 294, 8],⟨areaIndex (2,4,8),true,(368687/1000000)⟩⟩, .regular ⟨.polynomial 32,[6, 294, 16],⟨areaIndex (2,5,9),true,(480149/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[321, 296, 6, 300, 9],⟨areaIndex (0,2,7),true,(137347/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 8, 14, 301, 275],⟨areaIndex (1,2,7),true,(56521/500000)⟩⟩,
   .regular ⟨.polynomial 33,[307, 2, 304, 303, 246],⟨areaIndex (2,4,9),true,(83331/500000)⟩⟩, .regular ⟨.polynomial 34,[8, 294, 314, 305, 246],⟨areaIndex (1,3,9),true,(3757/20000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(3757/20000)⟩, ⟨areaIndex (2,4,9),true,(83331/500000)⟩, ⟨areaIndex (1,2,7),true,(56521/500000)⟩,
   ⟨areaIndex (0,2,7),true,(137347/1000000)⟩, ⟨areaIndex (2,5,9),true,(480149/1000000)⟩, ⟨areaIndex (2,4,8),true,(368687/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(23921/40000)⟩, ⟨areaIndex (2,3,8),true,(214839/500000)⟩, ⟨areaIndex (1,2,4),true,(54053/125000)⟩,
   ⟨areaIndex (1,2,3),true,(49861/125000)⟩, ⟨areaIndex (0,2,8),true,(255967/1000000)⟩, ⟨areaIndex (2,5,7),true,(128571/1000000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 35,[7, 295, 306, 296, 247],⟨areaIndex (3,8,9),true,(158853/1000000)⟩⟩, .regular ⟨.polynomial 46,[332, 6, 323, 9, 288],⟨areaIndex (1,4,8),true,(63709/500000)⟩⟩,
   .regular ⟨.polynomial 36,[307, 297, 3, 299, 249],⟨areaIndex (4,5,9),true,(261573/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 298, 4, 299, 250],⟨areaIndex (4,8,9),true,(10169/62500)⟩⟩,
   .regular ⟨.polynomial 39,[319, 15, 247, 21, 26, 309, 252],⟨areaIndex (1,4,7),true,(227267/1000000)⟩⟩, .regular ⟨.polynomial 40,[192, 22, 315, 313, 5, 16, 23],⟨areaIndex (1,3,7),true,(179229/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[314, 316, 320, 305, 23, 193, 289],⟨areaIndex (5,7,9),true,(129441/500000)⟩⟩, .regular ⟨.polynomial 20,[9, 1, 69],⟨areaIndex (1,2,3),true,(399319/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 3, 312],⟨areaIndex (1,2,4),true,(433309/1000000)⟩⟩, .regular ⟨.polynomial 49,[20, 308, 2],⟨areaIndex (2,5,9),true,(480453/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[7],⟨areaIndex (2,5,9),false,(738427/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(399319/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(399319/1000000)⟩, ⟨areaIndex (2,5,9),false,(738427/1000000)⟩, ⟨areaIndex (2,5,9),true,(480453/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(433309/1000000)⟩, ⟨areaIndex (1,2,3),true,(399319/1000000)⟩, ⟨areaIndex (5,7,9),true,(129441/500000)⟩,
   ⟨areaIndex (1,3,7),true,(179229/1000000)⟩, ⟨areaIndex (1,4,7),true,(227267/1000000)⟩, ⟨areaIndex (4,8,9),true,(10169/62500)⟩,
   ⟨areaIndex (4,5,9),true,(261573/1000000)⟩, ⟨areaIndex (1,4,8),true,(63709/500000)⟩, ⟨areaIndex (3,8,9),true,(158853/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[293, 311, 322, 14, 258, 19, 11],⟨areaIndex (3,7,8),true,(229731/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[294, 312, 323, 15, 326, 318, 10],⟨areaIndex (4,5,7),true,(190387/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[295, 313, 324, 16, 12, 19, 10],⟨areaIndex (4,7,8),true,(11461/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[293, 1, 26, 319, 6, 3],⟨areaIndex (1,2,7),true,(28321/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,5, true⟩,[294, 2, 27, 320, 264, 313],⟨areaIndex (3,5,7),false,(161803/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[23, 306, 2, 309, 342, 266, 20],⟨areaIndex (0,2,8),true,(1601/6250)⟩⟩,
   .regular ⟨.polynomial 29,[2, 12, 80],⟨areaIndex (1,2,3),true,(399561/1000000)⟩⟩, .regular ⟨.polynomial 44,[3, 14, 323],⟨areaIndex (1,2,4),true,(433551/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[82, 320, 7],⟨areaIndex (2,3,8),true,(429779/1000000)⟩⟩, .regular ⟨.polynomial 31,[325, 321, 6],⟨areaIndex (2,4,8),true,(11543/31250)⟩⟩,
   .regular ⟨.polynomial 4,[347, 322, 4, 326, 35],⟨areaIndex (0,2,7),true,(137377/1000000)⟩⟩, .regular ⟨.polynomial 45,[3, 34, 11, 327, 301],⟨areaIndex (1,2,7),true,(56661/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(56661/500000)⟩, ⟨areaIndex (0,2,7),true,(137377/1000000)⟩, ⟨areaIndex (2,4,8),true,(11543/31250)⟩,
   ⟨areaIndex (2,3,8),true,(429779/1000000)⟩, ⟨areaIndex (1,2,4),true,(433551/1000000)⟩, ⟨areaIndex (1,2,3),true,(399561/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(1601/6250)⟩, ⟨areaIndex (3,5,7),false,(161803/250000)⟩, ⟨areaIndex (1,2,7),true,(28321/250000)⟩,
   ⟨areaIndex (4,7,8),true,(11461/62500)⟩, ⟨areaIndex (4,5,7),true,(190387/500000)⟩, ⟨areaIndex (3,7,8),true,(229731/1000000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 33,[333, 14, 330, 329, 272],⟨areaIndex (2,4,9),true,(83361/500000)⟩⟩, .regular ⟨.polynomial 34,[6, 320, 340, 331, 272],⟨areaIndex (1,3,9),true,(37611/200000)⟩⟩,
   .regular ⟨.polynomial 35,[5, 321, 332, 322, 273],⟨areaIndex (3,8,9),true,(158883/1000000)⟩⟩, .regular ⟨.polynomial 46,[358, 5, 349, 7, 314],⟨areaIndex (1,4,8),true,(31923/250000)⟩⟩,
   .regular ⟨.polynomial 36,[333, 323, 3, 325, 275],⟨areaIndex (4,5,9),true,(261591/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 324, 4, 325, 276],⟨areaIndex (4,8,9),true,(162931/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[345, 41, 273, 18, 24, 335, 278],⟨areaIndex (1,4,7),true,(9107/40000)⟩⟩, .regular ⟨.polynomial 40,[218, 19, 341, 339, 5, 42, 20],⟨areaIndex (1,3,7),true,(179409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[340, 342, 346, 331, 20, 219, 315],⟨areaIndex (5,7,9),true,(64759/250000)⟩⟩, .regular ⟨.polynomial 20,[9, 1, 95],⟨areaIndex (1,2,3),true,(399779/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[10, 3, 338],⟨areaIndex (1,2,4),true,(433997/1000000)⟩⟩, .regular ⟨.polynomial 49,[46, 334, 2],⟨areaIndex (2,5,9),true,(480607/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(480607/1000000)⟩, ⟨areaIndex (1,2,4),true,(433997/1000000)⟩, ⟨areaIndex (1,2,3),true,(399779/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(64759/250000)⟩, ⟨areaIndex (1,3,7),true,(179409/1000000)⟩, ⟨areaIndex (1,4,7),true,(9107/40000)⟩,
   ⟨areaIndex (4,8,9),true,(162931/1000000)⟩, ⟨areaIndex (4,5,9),true,(261591/1000000)⟩, ⟨areaIndex (1,4,8),true,(31923/250000)⟩,
   ⟨areaIndex (3,8,9),true,(158883/1000000)⟩, ⟨areaIndex (1,3,9),true,(37611/200000)⟩, ⟨areaIndex (2,4,9),true,(83361/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 43,[7],⟨areaIndex (2,5,9),false,(738409/1000000)⟩⟩, .regular ⟨.polynomial 25,[3],⟨areaIndex (1,2,5),true,(399779/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[319, 337, 348, 14, 284, 17, 11],⟨areaIndex (3,7,8),true,(229769/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[320, 338, 349, 15, 352, 344, 10],⟨areaIndex (4,5,7),true,(76157/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[321, 339, 350, 16, 12, 18, 10],⟨areaIndex (4,7,8),true,(183741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[319, 1, 52, 345, 6, 3],⟨areaIndex (1,2,7),true,(28361/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[48, 331, 1, 334, 367, 291, 19],⟨areaIndex (0,2,8),true,(256263/1000000)⟩⟩, .regular ⟨.polynomial 29,[1, 11, 105],⟨areaIndex (1,2,3),true,(399901/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 13, 348],⟨areaIndex (1,2,4),true,(434119/1000000)⟩⟩, .regular ⟨.polynomial 30,[107, 345, 6],⟨areaIndex (2,3,8),true,(429817/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[350, 346, 5],⟨areaIndex (2,4,8),true,(369741/1000000)⟩⟩, .regular ⟨.polynomial 4,[372, 347, 4, 351, 60],⟨areaIndex (0,2,7),true,(137393/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(137393/1000000)⟩, ⟨areaIndex (2,4,8),true,(369741/1000000)⟩, ⟨areaIndex (2,3,8),true,(429817/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(434119/1000000)⟩, ⟨areaIndex (1,2,3),true,(399901/1000000)⟩, ⟨areaIndex (0,2,8),true,(256263/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(28361/250000)⟩, ⟨areaIndex (4,7,8),true,(183741/1000000)⟩, ⟨areaIndex (4,5,7),true,(76157/200000)⟩,
   ⟨areaIndex (3,7,8),true,(229769/1000000)⟩, ⟨areaIndex (1,2,5),true,(399779/1000000)⟩, ⟨areaIndex (2,5,9),false,(738409/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 45,[3, 59, 10, 352, 326],⟨areaIndex (1,2,7),true,(113463/1000000)⟩⟩, .regular ⟨.polynomial 33,[358, 13, 355, 354, 297],⟨areaIndex (2,4,9),true,(166753/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[6, 345, 365, 356, 297],⟨areaIndex (1,3,9),true,(94079/500000)⟩⟩, .regular ⟨.polynomial 35,[5, 346, 357, 347, 298],⟨areaIndex (3,8,9),true,(31779/200000)⟩⟩,
   .regular ⟨.polynomial 46,[383, 5, 374, 7, 339],⟨areaIndex (1,4,8),true,(63917/500000)⟩⟩, .regular ⟨.polynomial 36,[358, 348, 3, 350, 300],⟨areaIndex (4,5,9),true,(261601/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 349, 4, 350, 301],⟨areaIndex (4,8,9),true,(40763/250000)⟩⟩, .regular ⟨.polynomial 50,[128, 5, 365, 380, 382, 359, 337],⟨areaIndex (0,7,9),true,(62603/500000)⟩⟩,
   .regular ⟨.polynomial 39,[371, 67, 299, 18, 24, 361, 304],⟨areaIndex (1,4,7),true,(227881/1000000)⟩⟩, .regular ⟨.polynomial 40,[244, 19, 367, 365, 6, 68, 20],⟨areaIndex (1,3,7),true,(179499/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[366, 368, 372, 357, 20, 245, 341],⟨areaIndex (5,7,9),true,(129557/500000)⟩⟩, .regular ⟨.polynomial 41,[368, 0, 356, 358, 364, 246, 307],⟨areaIndex (4,7,9),true,(5797/40000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5797/40000)⟩, ⟨areaIndex (5,7,9),true,(129557/500000)⟩, ⟨areaIndex (1,3,7),true,(179499/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(227881/1000000)⟩, ⟨areaIndex (0,7,9),true,(62603/500000)⟩, ⟨areaIndex (4,8,9),true,(40763/250000)⟩,
   ⟨areaIndex (4,5,9),true,(261601/1000000)⟩, ⟨areaIndex (1,4,8),true,(63917/500000)⟩, ⟨areaIndex (3,8,9),true,(31779/200000)⟩,
   ⟨areaIndex (1,3,9),true,(94079/500000)⟩, ⟨areaIndex (2,4,9),true,(166753/1000000)⟩, ⟨areaIndex (1,2,7),true,(113463/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 20,[11, 2, 122],⟨areaIndex (1,2,3),true,(40001/100000)⟩⟩, .regular ⟨.polynomial 42,[12, 4, 365],⟨areaIndex (1,2,4),true,(54293/125000)⟩⟩,
   .regular ⟨.polynomial 51,[13, 372, 361],⟨areaIndex (1,2,9),true,(299463/1000000)⟩⟩, .regular ⟨.polynomial 25,[2],⟨areaIndex (1,2,5),true,(40001/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,4,5), 8,7,9, false⟩,[348, 356, 384, 386, 8, 4, 5],⟨areaIndex (7,8,9),true,(72627/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[346, 364, 375, 16, 311, 19, 13],⟨areaIndex (3,7,8),true,(28723/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,9), 7,4,5, false⟩,[347, 365, 376, 17, 379, 371, 12],⟨areaIndex (4,5,7),true,(380791/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,4,8, false⟩,[348, 366, 377, 18, 14, 20, 12],⟨areaIndex (4,7,8),true,(183933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,2, false⟩,[346, 1, 79, 372, 6, 4],⟨areaIndex (1,2,7),true,(4541/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[52, 358, 3, 363, 8, 5, 0],⟨areaIndex (1,2,8),true,(256403/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[76, 359, 2, 362, 395, 319, 22],⟨areaIndex (0,2,8),true,(256317/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(256317/1000000)⟩, ⟨areaIndex (1,2,8),true,(256403/1000000)⟩, ⟨areaIndex (1,2,7),true,(4541/40000)⟩,
   ⟨areaIndex (4,7,8),true,(183933/1000000)⟩, ⟨areaIndex (4,5,7),true,(380791/1000000)⟩, ⟨areaIndex (3,7,8),true,(28723/125000)⟩,
   ⟨areaIndex (7,8,9),true,(72627/500000)⟩, ⟨areaIndex (1,2,5),true,(40001/100000)⟩, ⟨areaIndex (1,2,9),true,(299463/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(54293/125000)⟩, ⟨areaIndex (1,2,3),true,(40001/100000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(256317/1000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(4541/40000)⟩,
   ⟨areaIndex (1,2,8),true,(256403/1000000)⟩, ⟨areaIndex (1,2,9),true,(299463/1000000)⟩, ⟨areaIndex (1,3,7),true,(179499/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(369741/1000000)⟩, ⟨areaIndex (2,5,7),true,(128571/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(127919/1000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(72627/500000)⟩]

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
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmppmppppStage1
