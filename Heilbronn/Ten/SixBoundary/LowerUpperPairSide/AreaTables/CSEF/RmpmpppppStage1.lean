module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_EF/rmpmppppp-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((135951/1000000),(594589/1000000)), ((109129/1000000),(7313/31250)), ((494061/1000000),(391241/500000)), ((663267/1000000),(907/1000)), ((109129/1000000),(7313/31250)), ((663267/1000000),(981463/1000000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((8797/20000),(777749/1000000)), ((69057/500000),(487831/1000000)), ((322379/1000000),(627773/1000000)), ((199473/500000),(803657/1000000)), ((227421/250000),(1)), ((122139/250000),(45199/62500))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) false, Bracket.fact (0,2,7) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (1,5,7) false,
   Bracket.fact (0,2,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,4,8) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true,
   Bracket.fact (1,3,7) false, Bracket.fact (3,5,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,7,9) true, Bracket.fact (4,8,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (4,7,9) true, Bracket.fact (5,7,9) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(530759094411/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(853857418981/1000000000000)⟩, ⟨areaIndex (2,4,9),false,(6127466121/7812500000)⟩,
   ⟨areaIndex (2,3,5),false,(944673735757/1000000000000)⟩, ⟨areaIndex (2,3,4),false,(213768081/250000000)⟩, ⟨areaIndex (1,5,9),false,(953277271009/1000000000000)⟩,
   ⟨areaIndex (1,4,9),false,(890871/1000000)⟩, ⟨areaIndex (1,4,5),false,(7313/31250)⟩, ⟨areaIndex (1,3,4),false,(890871/1000000)⟩,
   ⟨areaIndex (1,2,9),false,(30434882247/62500000000)⟩, ⟨areaIndex (1,2,3),false,(610731171/1000000000)⟩, ⟨areaIndex (0,3,4),false,(201625883059/250000000000)⟩,
   ⟨areaIndex (0,1,4),false,(7313/31250)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(279/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(93/1000)⟩,
   ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩,
   ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (2,4,9),true,(347/500)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(29066121121/250000000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(279/1000)⟩,
   ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(347/500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(168917/250000)⟩, ⟨areaIndex (1,4,7),true,(102917/500000)⟩, ⟨areaIndex (1,4,5),true,(109129/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(663267/1000000)⟩, ⟨areaIndex (1,3,4),true,(23937/31250)⟩,
   ⟨areaIndex (1,2,9),true,(279/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(34495853403/200000000000)⟩,
   ⟨areaIndex (1,2,4),true,(52009/200000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(66296166763/250000000000)⟩,
   ⟨areaIndex (0,2,3),true,(99119317569/250000000000)⟩, ⟨areaIndex (0,1,9),true,(162151880529/1000000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,3),true,(48374116941/250000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (530759094411/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (853857418981/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (6127466121/7812500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (944673735757/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (213768081/250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (953277271009/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (890871/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (7313/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (890871/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (30434882247/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (610731171/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (201625883059/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (7313/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (29066121121/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,9) false true
      [((1),[4, 13]), ((-1),[1, 13]), ((-1),[12]), ((1),[1])] (168917/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,7) false true
      [((1),[4, 9]), ((-1),[1, 9]), ((-1),[8]), ((1),[1])] (102917/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (109129/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (663267/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (23937/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (34495853403/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (52009/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (66296166763/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (99119317569/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (162151880529/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (48374116941/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (2,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,3,4,7,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,4,5,8,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,4,7,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,5,7,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨3,1,4,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨3,2,4,5,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,1,2,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨4,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,2,3,7,8⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨4,2,7,8,9⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,1,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨9,2,4,5,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 3 1 4 8 9

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 1 5 2 3 4 8

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 1 9 2 3 7 8

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 1 3 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 2 5 4 7 8 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 4 2 5 8 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 7 2 5 8 9

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 4 8 0 2 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 4 8 1 2 3 5

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .six 7 8 2 4 5 9

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .six 8 9 2 3 4 5

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (1,2,3,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,3,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (2,4,7,9)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (4,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def terms31 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (2,3,8) 7

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (2,8,9) 7

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .plucker ⟨2,1,4,5,9⟩

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .six 5 9 2 4 7 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .affine (2,3,4,7)

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .affine (2,3,4,8)

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .affine (2,4,8,9)

def clause40 : Clause := [(relation40.index facts true).getD []]

def terms41 : SignedPoly := [((1),[(2,3,8),(1,2,3)]), ((-1023/1000),[(2,3,8)]), ((1023/1000),[(1,3,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 8) (c := 0) (d := 1) (e := 2) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation42 : Relation := .fan (2,4,9) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 5 8 1 3 4 9

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (3,5,7,8)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,2,3) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (1,2,9) 7

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .affine (1,2,7,9)

def clause49 : Clause := [(relation49.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[4, 36, 32],⟨areaIndex (3,4,7),false,(669073/1000000)⟩⟩, .regular ⟨.polynomial 1,[3, 33, 28],⟨areaIndex (4,7,9),false,(149579/250000)⟩⟩,
   .regular ⟨.polynomial 2,[60, 52, 58, 55, 14],⟨areaIndex (0,2,5),true,(28469/200000)⟩⟩, .regular ⟨.polynomial 3,[47, 41, 45, 43, 9],⟨areaIndex (1,3,7),true,(2029/20000)⟩⟩,
   .regular ⟨.polynomial 4,[37, 30, 35, 33, 6],⟨areaIndex (2,5,8),true,(1932/15625)⟩⟩, .regular ⟨.polynomial 5,[36, 32, 35, 33, 5],⟨areaIndex (2,4,7),true,(68949/500000)⟩⟩,
   .regular ⟨.polynomial 6,[1, 33, 35, 34, 6],⟨areaIndex (2,5,7),true,(35817/250000)⟩⟩, .regular ⟨.polynomial 7,[51, 29, 3, 31, 6],⟨areaIndex (1,3,9),true,(120571/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 31, 43, 33, 11],⟨areaIndex (3,4,8),true,(23947/250000)⟩⟩, .regular ⟨.polynomial 9,[57, 25, 48, 3, 11],⟨areaIndex (1,4,7),true,(211299/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[0, 25, 49, 27, 8],⟨areaIndex (1,4,8),true,(68933/500000)⟩⟩, .regular ⟨.polynomial 11,[48, 28, 5, 2, 10],⟨areaIndex (2,4,8),true,(116207/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(116207/1000000)⟩, ⟨areaIndex (1,4,8),true,(68933/500000)⟩, ⟨areaIndex (1,4,7),true,(211299/1000000)⟩,
   ⟨areaIndex (3,4,8),true,(23947/250000)⟩, ⟨areaIndex (1,3,9),true,(120571/1000000)⟩, ⟨areaIndex (2,5,7),true,(35817/250000)⟩,
   ⟨areaIndex (2,4,7),true,(68949/500000)⟩, ⟨areaIndex (2,5,8),true,(1932/15625)⟩, ⟨areaIndex (1,3,7),true,(2029/20000)⟩,
   ⟨areaIndex (0,2,5),true,(28469/200000)⟩, ⟨areaIndex (4,7,9),false,(149579/250000)⟩, ⟨areaIndex (3,4,7),false,(669073/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 27, 0, 36, 14],⟨areaIndex (3,4,8),true,(9607/100000)⟩⟩, .regular ⟨.polynomial 13,[7, 28, 43, 30, 11],⟨areaIndex (2,4,8),true,(129307/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[70, 39, 64, 57, 21],⟨areaIndex (0,3,5),true,(300547/1000000)⟩⟩, .regular ⟨.polynomial 15,[45, 29, 41, 33, 16],⟨areaIndex (4,8,9),true,(13247/125000)⟩⟩,
   .regular ⟨.polynomial 16,[5, 67, 0, 73, 55, 68, 27],⟨areaIndex (1,8,9),true,(29809/250000)⟩⟩, .regular ⟨.polynomial 17,[4, 64, 3, 60, 52, 58, 21],⟨areaIndex (1,5,8),true,(155287/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[54, 1, 46, 10, 53, 56, 27],⟨areaIndex (3,7,8),true,(49541/500000)⟩⟩, .regular ⟨.polynomial 19,[41, 67, 57, 56, 11, 13, 21],⟨areaIndex (1,3,7),true,(33581/250000)⟩⟩,
   .regular ⟨.polynomial 20,[37, 49, 33, 53, 4, 13, 18],⟨areaIndex (2,5,8),true,(3783/25000)⟩⟩, .regular ⟨.polynomial 21,[0, 45, 35, 58, 47, 46, 22],⟨areaIndex (3,4,8),true,(61229/500000)⟩⟩,
   .regular ⟨.polynomial 22,[36, 16, 48, 42, 51, 39, 20],⟨areaIndex (2,5,8),true,(172673/1000000)⟩⟩, .regular ⟨.polynomial 23,[77, 42, 8, 9, 20, 1, 26],⟨areaIndex (0,4,8),true,(49311/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(49311/500000)⟩, ⟨areaIndex (2,5,8),true,(172673/1000000)⟩, ⟨areaIndex (3,4,8),true,(61229/500000)⟩,
   ⟨areaIndex (2,5,8),true,(3783/25000)⟩, ⟨areaIndex (1,3,7),true,(33581/250000)⟩, ⟨areaIndex (3,7,8),true,(49541/500000)⟩,
   ⟨areaIndex (1,5,8),true,(155287/1000000)⟩, ⟨areaIndex (1,8,9),true,(29809/250000)⟩, ⟨areaIndex (4,8,9),true,(13247/125000)⟩,
   ⟨areaIndex (0,3,5),true,(300547/1000000)⟩, ⟨areaIndex (2,4,8),true,(129307/1000000)⟩, ⟨areaIndex (3,4,8),true,(9607/100000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[73, 43, 67, 10, 71, 2, 27],⟨areaIndex (1,4,8),true,(140613/1000000)⟩⟩, .regular ⟨.polynomial 25,[58, 38, 43, 53, 54, 42, 27],⟨areaIndex (5,7,8),true,(3347/31250)⟩⟩,
   .regular ⟨.polynomial 26,[63, 40, 51, 52, 59, 47, 29],⟨areaIndex (4,8,9),true,(53617/500000)⟩⟩, .regular ⟨.polynomial 27,[73, 7, 63],⟨areaIndex (1,2,3),true,(80081/250000)⟩⟩,
   .regular ⟨.polynomial 28,[64, 56, 9],⟨areaIndex (2,3,8),true,(142541/500000)⟩⟩, .regular ⟨.polynomial 29,[23, 31, 56],⟨areaIndex (4,7,9),false,(276709/500000)⟩⟩,
   .regular ⟨.polynomial 30,[47, 3, 43],⟨areaIndex (4,7,9),true,(146617/500000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (1,2,5),true,(80081/250000)⟩⟩,
   .regular ⟨.polynomial 32,[57],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,3, false⟩,[44, 11, 9, 85, 90, 77],⟨areaIndex (1,3,8),true,(117707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,9, false⟩,[45, 12, 10, 86, 89, 26, 73],⟨areaIndex (1,8,9),true,(95447/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[44, 62, 73, 81, 1, 6, 56],⟨areaIndex (3,7,8),true,(67201/500000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(67201/500000)⟩, ⟨areaIndex (1,8,9),true,(95447/500000)⟩, ⟨areaIndex (1,3,8),true,(117707/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(80081/250000)⟩, ⟨areaIndex (4,7,9),true,(146617/500000)⟩,
   ⟨areaIndex (4,7,9),false,(276709/500000)⟩, ⟨areaIndex (2,3,8),true,(142541/500000)⟩, ⟨areaIndex (1,2,3),true,(80081/250000)⟩,
   ⟨areaIndex (4,8,9),true,(53617/500000)⟩, ⟨areaIndex (5,7,8),true,(3347/31250)⟩, ⟨areaIndex (1,4,8),true,(140613/1000000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[44, 14, 11, 2, 74, 58, 5],⟨areaIndex (7,8,9),true,(3733/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,4, false⟩,[42, 51, 2, 19, 81, 62, 61],⟨areaIndex (3,4,8),true,(31731/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[40, 7, 65, 32, 39, 56],⟨areaIndex (5,7,9),false,(29573/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[39, 2, 66, 67, 25, 69],⟨areaIndex (2,4,7),true,(7213/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[40, 3, 67, 68, 17, 69],⟨areaIndex (2,5,7),true,(151859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[11, 4, 14, 58, 1, 71],⟨areaIndex (2,4,8),true,(144577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[12, 5, 15, 59, 75, 1, 71],⟨areaIndex (2,5,8),true,(220247/1000000)⟩⟩, .regular ⟨.polynomial 33,[71, 17],⟨areaIndex (2,5,9),true,(353477/500000)⟩⟩,
   .regular ⟨.polynomial 0,[48, 80, 4],⟨areaIndex (3,4,7),false,(617813/1000000)⟩⟩, .regular ⟨.polynomial 34,[81, 73, 9],⟨areaIndex (2,3,8),true,(160201/500000)⟩⟩,
   .regular ⟨.polynomial 1,[48, 6, 73],⟨areaIndex (4,7,9),false,(34191/62500)⟩⟩, .regular ⟨.polynomial 35,[75, 74, 10],⟨areaIndex (2,8,9),true,(19091/62500)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(19091/62500)⟩, ⟨areaIndex (4,7,9),false,(34191/62500)⟩, ⟨areaIndex (2,3,8),true,(160201/500000)⟩,
   ⟨areaIndex (3,4,7),false,(617813/1000000)⟩, ⟨areaIndex (2,5,9),true,(353477/500000)⟩, ⟨areaIndex (2,5,8),true,(220247/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(144577/1000000)⟩, ⟨areaIndex (2,5,7),true,(151859/1000000)⟩, ⟨areaIndex (2,4,7),true,(7213/50000)⟩,
   ⟨areaIndex (5,7,9),false,(29573/50000)⟩, ⟨areaIndex (3,4,8),true,(31731/200000)⟩, ⟨areaIndex (7,8,9),true,(3733/31250)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.polynomial 36,[16, 78, 93, 81, 49],⟨areaIndex (1,2,4),true,(298343/1000000)⟩⟩, .regular ⟨.polynomial 5,[7, 76, 79, 77, 49],⟨areaIndex (2,4,7),true,(18367/125000)⟩⟩,
   .regular ⟨.polynomial 7,[94, 72, 30, 74, 5],⟨areaIndex (1,3,9),true,(33881/250000)⟩⟩, .regular ⟨.polynomial 13,[1, 24, 81, 68, 4],⟨areaIndex (2,4,8),true,(146783/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[74, 3, 90, 89, 1, 2, 54],⟨areaIndex (1,3,7),true,(8941/62500)⟩⟩, .regular ⟨.polynomial 24,[25, 72, 96, 1, 21, 15, 20],⟨areaIndex (1,4,8),true,(39243/200000)⟩⟩,
   .regular ⟨.polynomial 37,[4, 68, 71, 10, 82, 72, 15],⟨areaIndex (2,4,8),true,(148887/1000000)⟩⟩, .regular ⟨.polynomial 25,[88, 18, 73, 83, 11, 72, 57],⟨areaIndex (5,7,8),true,(56281/500000)⟩⟩,
   .regular ⟨.polynomial 26,[93, 70, 81, 8, 89, 77, 23],⟨areaIndex (4,8,9),true,(114401/1000000)⟩⟩, .regular ⟨.polynomial 27,[103, 4, 93],⟨areaIndex (1,2,3),true,(10283/31250)⟩⟩,
   .regular ⟨.polynomial 38,[62, 94, 8],⟨areaIndex (3,4,7),false,(615137/1000000)⟩⟩, .regular ⟨.polynomial 39,[63, 4, 21],⟨areaIndex (2,3,8),false,(547531/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(547531/1000000)⟩, ⟨areaIndex (3,4,7),false,(615137/1000000)⟩, ⟨areaIndex (1,2,3),true,(10283/31250)⟩,
   ⟨areaIndex (4,8,9),true,(114401/1000000)⟩, ⟨areaIndex (5,7,8),true,(56281/500000)⟩, ⟨areaIndex (2,4,8),true,(148887/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(39243/200000)⟩, ⟨areaIndex (1,3,7),true,(8941/62500)⟩, ⟨areaIndex (2,4,8),true,(146783/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(33881/250000)⟩, ⟨areaIndex (2,4,7),true,(18367/125000)⟩, ⟨areaIndex (1,2,4),true,(298343/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 29,[10, 62, 87],⟨areaIndex (4,7,9),false,(27219/50000)⟩⟩, .regular ⟨.polynomial 40,[6, 63, 4],⟨areaIndex (2,8,9),false,(130257/250000)⟩⟩,
   .regular ⟨.polynomial 30,[79, 5, 25],⟨areaIndex (4,7,9),true,(326857/1000000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 73] ⟨areaIndex (1,3,8),true,(129121/1000000)⟩,
   .regular ⟨.polynomial 31,[6],⟨areaIndex (1,2,5),true,(10283/31250)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[74, 92, 103, 111, 1, 19, 86],⟨areaIndex (3,7,8),true,(4479/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[74, 28, 12, 2, 104, 88, 3],⟨areaIndex (7,8,9),true,(63447/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 8,1,5, true⟩,[71, 29, 12, 21, 2, 110, 108],⟨areaIndex (1,5,8),true,(246423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 2, 96, 104, 3, 111, 0],⟨areaIndex (1,5,7),true,(42357/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[71, 6, 96, 19, 70, 87],⟨areaIndex (5,7,9),false,(29081/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[8, 3, 97, 98, 15, 100],⟨areaIndex (2,4,7),true,(150449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[9, 4, 98, 99, 28, 27],⟨areaIndex (2,5,7),true,(165499/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(165499/1000000)⟩, ⟨areaIndex (2,4,7),true,(150449/1000000)⟩, ⟨areaIndex (5,7,9),false,(29081/50000)⟩,
   ⟨areaIndex (1,5,7),true,(42357/125000)⟩, ⟨areaIndex (1,5,8),true,(246423/1000000)⟩, ⟨areaIndex (7,8,9),true,(63447/500000)⟩,
   ⟨areaIndex (3,7,8),true,(4479/31250)⟩, ⟨areaIndex (1,2,5),true,(10283/31250)⟩, ⟨areaIndex (1,3,8),true,(129121/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(326857/1000000)⟩, ⟨areaIndex (2,8,9),false,(130257/250000)⟩, ⟨areaIndex (4,7,9),false,(27219/50000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[13, 89, 6, 34, 115, 113, 3],⟨areaIndex (1,5,8),true,(252157/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,4, true⟩,[12, 6, 16, 90, 2, 103],⟨areaIndex (2,4,8),true,(150177/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[13, 7, 17, 91, 107, 2, 30],⟨areaIndex (2,5,8),true,(113761/500000)⟩⟩, .regular ⟨.polynomial 33,[103, 19],⟨areaIndex (2,5,9),true,(178103/250000)⟩⟩,
   .regular ⟨.polynomial 0,[80, 112, 5],⟨areaIndex (3,4,7),false,(76453/125000)⟩⟩, .regular ⟨.polynomial 34,[113, 105, 11],⟨areaIndex (2,3,8),true,(20583/62500)⟩⟩,
   .regular ⟨.polynomial 1,[80, 7, 105],⟨areaIndex (4,7,9),false,(540867/1000000)⟩⟩, .regular ⟨.polynomial 42,[81, 5, 22],⟨areaIndex (2,8,9),false,(259869/500000)⟩⟩,
   .regular ⟨.polynomial 35,[108, 107, 13],⟨areaIndex (2,8,9),true,(156447/500000)⟩⟩, .regular ⟨.polynomial 43,[23, 9, 16, 117, 48],⟨areaIndex (1,2,7),true,(46891/500000)⟩⟩,
   .regular ⟨.polynomial 36,[17, 112, 127, 115, 83],⟨areaIndex (1,2,4),true,(1909/6250)⟩⟩, .regular ⟨.polynomial 5,[9, 110, 113, 111, 3],⟨areaIndex (2,4,7),true,(151053/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(151053/1000000)⟩, ⟨areaIndex (1,2,4),true,(1909/6250)⟩, ⟨areaIndex (1,2,7),true,(46891/500000)⟩,
   ⟨areaIndex (2,8,9),true,(156447/500000)⟩, ⟨areaIndex (2,8,9),false,(259869/500000)⟩, ⟨areaIndex (4,7,9),false,(540867/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(20583/62500)⟩, ⟨areaIndex (3,4,7),false,(76453/125000)⟩, ⟨areaIndex (2,5,9),true,(178103/250000)⟩,
   ⟨areaIndex (2,5,8),true,(113761/500000)⟩, ⟨areaIndex (2,4,8),true,(150177/1000000)⟩, ⟨areaIndex (1,5,8),true,(252157/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 6,[9, 111, 8, 112, 4],⟨areaIndex (2,5,7),true,(42047/250000)⟩⟩, .regular ⟨.polynomial 7,[129, 107, 32, 109, 8],⟨areaIndex (1,3,9),true,(138223/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[3, 111, 127, 123, 94],⟨areaIndex (2,4,5),true,(58449/500000)⟩⟩, .regular ⟨.polynomial 13,[3, 30, 117, 104, 8],⟨areaIndex (2,4,8),true,(1891/12500)⟩⟩,
   .regular ⟨.polynomial 19,[110, 5, 126, 125, 2, 4, 90],⟨areaIndex (1,3,7),true,(18141/125000)⟩⟩, .regular ⟨.polynomial 24,[31, 108, 132, 1, 24, 51, 56],⟨areaIndex (1,4,8),true,(100963/500000)⟩⟩,
   .regular ⟨.polynomial 45,[134, 104, 114, 17, 4, 109, 96],⟨areaIndex (3,5,8),true,(24143/200000)⟩⟩, .regular ⟨.polynomial 37,[7, 105, 108, 15, 119, 109, 21],⟨areaIndex (2,4,8),true,(152937/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 25, 110, 120, 16, 109, 94],⟨areaIndex (5,7,8),true,(57207/500000)⟩⟩, .regular ⟨.polynomial 26,[130, 107, 118, 12, 6, 114, 60],⟨areaIndex (4,8,9),true,(28807/250000)⟩⟩,
   .regular ⟨.polynomial 27,[12, 5, 130],⟨areaIndex (1,2,3),true,(33191/100000)⟩⟩, .regular ⟨.polynomial 38,[99, 131, 11],⟨areaIndex (3,4,7),false,(30551/50000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,4,7),false,(30551/50000)⟩, ⟨areaIndex (1,2,3),true,(33191/100000)⟩, ⟨areaIndex (4,8,9),true,(28807/250000)⟩,
   ⟨areaIndex (5,7,8),true,(57207/500000)⟩, ⟨areaIndex (2,4,8),true,(152937/1000000)⟩, ⟨areaIndex (3,5,8),true,(24143/200000)⟩,
   ⟨areaIndex (1,4,8),true,(100963/500000)⟩, ⟨areaIndex (1,3,7),true,(18141/125000)⟩, ⟨areaIndex (2,4,8),true,(1891/12500)⟩,
   ⟨areaIndex (2,4,5),true,(58449/500000)⟩, ⟨areaIndex (1,3,9),true,(138223/1000000)⟩, ⟨areaIndex (2,5,7),true,(42047/250000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 39,[100, 4, 58],⟨areaIndex (2,3,8),false,(543481/1000000)⟩⟩, .regular ⟨.polynomial 29,[13, 99, 124],⟨areaIndex (4,7,9),false,(540263/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 100, 4],⟨areaIndex (2,8,9),false,(516151/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 33, 6],⟨areaIndex (3,5,7),true,(378457/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[117, 6, 33],⟨areaIndex (4,7,9),true,(167561/500000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [23, 111] ⟨areaIndex (1,3,8),true,(132719/1000000)⟩,
   .regular ⟨.polynomial 31,[7],⟨areaIndex (1,2,5),true,(33191/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[112, 130, 141, 21, 1, 25, 124],⟨areaIndex (3,7,8),true,(145719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[112, 66, 14, 2, 142, 126, 3],⟨areaIndex (7,8,9),true,(12907/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[72, 5, 20, 141, 10, 2],⟨areaIndex (1,2,7),true,(95579/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[9, 2, 134, 142, 3, 149, 33],⟨areaIndex (1,5,7),true,(343889/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[109, 6, 134, 23, 108, 125],⟨areaIndex (5,7,9),false,(288569/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(288569/500000)⟩, ⟨areaIndex (1,5,7),true,(343889/1000000)⟩, ⟨areaIndex (1,2,7),true,(95579/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(12907/100000)⟩, ⟨areaIndex (3,7,8),true,(145719/1000000)⟩, ⟨areaIndex (1,2,5),true,(33191/100000)⟩,
   ⟨areaIndex (1,3,8),true,(132719/1000000)⟩, ⟨areaIndex (4,7,9),true,(167561/500000)⟩, ⟨areaIndex (3,5,7),true,(378457/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(516151/1000000)⟩, ⟨areaIndex (4,7,9),false,(540263/1000000)⟩, ⟨areaIndex (2,3,8),false,(543481/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[9, 3, 135, 136, 16, 138],⟨areaIndex (2,4,7),true,(763/5000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[10, 4, 136, 137, 34, 33],⟨areaIndex (2,5,7),true,(169357/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[14, 127, 6, 72, 153, 151, 3],⟨areaIndex (1,5,8),true,(63607/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[13, 6, 17, 128, 24, 1, 35],⟨areaIndex (2,5,8),true,(230597/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[140, 19],⟨areaIndex (2,5,9),true,(89283/125000)⟩⟩, .regular ⟨.polynomial 47,[7, 24, 149],⟨areaIndex (1,2,3),true,(333707/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 152, 141],⟨areaIndex (1,2,9),true,(281579/1000000)⟩⟩, .regular ⟨.polynomial 0,[119, 151, 6],⟨areaIndex (3,4,7),false,(609473/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[152, 144, 12],⟨areaIndex (2,3,8),true,(331719/1000000)⟩⟩, .regular ⟨.polynomial 1,[119, 8, 144],⟨areaIndex (4,7,9),false,(134679/250000)⟩⟩,
   .regular ⟨.polynomial 35,[146, 145, 13],⟨areaIndex (2,8,9),true,(31507/100000)⟩⟩, .regular ⟨.polynomial 43,[5, 9, 16, 155, 86],⟨areaIndex (1,2,7),true,(96343/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(96343/1000000)⟩, ⟨areaIndex (2,8,9),true,(31507/100000)⟩, ⟨areaIndex (4,7,9),false,(134679/250000)⟩,
   ⟨areaIndex (2,3,8),true,(331719/1000000)⟩, ⟨areaIndex (3,4,7),false,(609473/1000000)⟩, ⟨areaIndex (1,2,9),true,(281579/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(333707/1000000)⟩, ⟨areaIndex (2,5,9),true,(89283/125000)⟩, ⟨areaIndex (2,5,8),true,(230597/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(63607/250000)⟩, ⟨areaIndex (2,5,7),true,(169357/1000000)⟩, ⟨areaIndex (2,4,7),true,(763/5000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 36,[17, 150, 5, 33, 121],⟨areaIndex (1,2,4),true,(1927/6250)⟩⟩, .regular ⟨.polynomial 6,[9, 148, 8, 149, 22],⟨areaIndex (2,5,7),true,(42561/250000)⟩⟩,
   .regular ⟨.polynomial 7,[166, 144, 33, 146, 6],⟨areaIndex (1,3,9),true,(139027/1000000)⟩⟩, .regular ⟨.polynomial 44,[2, 148, 164, 160, 131],⟨areaIndex (2,4,5),true,(117199/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[146, 3, 162, 161, 1, 15, 126],⟨areaIndex (1,3,7),true,(145899/1000000)⟩⟩, .regular ⟨.polynomial 24,[11, 144, 168, 33, 22, 87, 92],⟨areaIndex (1,4,8),true,(102057/500000)⟩⟩,
   .regular ⟨.polynomial 45,[170, 140, 150, 15, 3, 145, 132],⟨areaIndex (3,5,8),true,(30259/250000)⟩⟩, .regular ⟨.polynomial 37,[18, 141, 144, 14, 155, 145, 19],⟨areaIndex (2,4,8),true,(9667/62500)⟩⟩,
   .regular ⟨.polynomial 25,[4, 23, 146, 156, 15, 145, 130],⟨areaIndex (5,7,8),true,(115007/1000000)⟩⟩, .regular ⟨.polynomial 26,[166, 143, 154, 10, 5, 150, 96],⟨areaIndex (4,8,9),true,(57741/500000)⟩⟩,
   .regular ⟨.polynomial 27,[10, 5, 166],⟨areaIndex (1,2,3),true,(167621/500000)⟩⟩, .regular ⟨.polynomial 39,[135, 3, 93],⟨areaIndex (2,3,8),false,(270873/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,3,8),false,(270873/500000)⟩, ⟨areaIndex (1,2,3),true,(167621/500000)⟩, ⟨areaIndex (4,8,9),true,(57741/500000)⟩,
   ⟨areaIndex (5,7,8),true,(115007/1000000)⟩, ⟨areaIndex (2,4,8),true,(9667/62500)⟩, ⟨areaIndex (3,5,8),true,(30259/250000)⟩,
   ⟨areaIndex (1,4,8),true,(102057/500000)⟩, ⟨areaIndex (1,3,7),true,(145899/1000000)⟩, ⟨areaIndex (2,4,5),true,(117199/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(139027/1000000)⟩, ⟨areaIndex (2,5,7),true,(42561/250000)⟩, ⟨areaIndex (1,2,4),true,(1927/6250)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 40,[4, 134, 2],⟨areaIndex (2,8,9),false,(257081/500000)⟩⟩, .regular ⟨.polynomial 46,[6, 29, 4],⟨areaIndex (3,5,7),true,(190881/500000)⟩⟩,
   .regular ⟨.polynomial 30,[151, 4, 29],⟨areaIndex (4,7,9),true,(21097/62500)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [18, 145] ⟨areaIndex (1,3,8),true,(66841/500000)⟩,
   .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(167621/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[146, 164, 175, 17, 1, 20, 158],⟨areaIndex (3,7,8),true,(3659/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[146, 100, 12, 2, 176, 160, 3],⟨areaIndex (7,8,9),true,(4053/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[106, 5, 17, 175, 8, 2],⟨areaIndex (1,2,7),true,(97299/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[8, 2, 168, 176, 3, 183, 29],⟨areaIndex (1,5,7),true,(69289/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[143, 6, 168, 32, 142, 159],⟨areaIndex (5,7,9),false,(287727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[143, 156, 23, 30, 109, 176],⟨areaIndex (2,3,8),false,(538147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[10, 4, 170, 171, 15, 173],⟨areaIndex (2,4,7),true,(30701/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(30701/200000)⟩, ⟨areaIndex (2,3,8),false,(538147/1000000)⟩, ⟨areaIndex (5,7,9),false,(287727/500000)⟩,
   ⟨areaIndex (1,5,7),true,(69289/200000)⟩, ⟨areaIndex (1,2,7),true,(97299/1000000)⟩, ⟨areaIndex (7,8,9),true,(4053/31250)⟩,
   ⟨areaIndex (3,7,8),true,(3659/25000)⟩, ⟨areaIndex (1,2,5),true,(167621/500000)⟩, ⟨areaIndex (1,3,8),true,(66841/500000)⟩,
   ⟨areaIndex (4,7,9),true,(21097/62500)⟩, ⟨areaIndex (3,5,7),true,(190881/500000)⟩, ⟨areaIndex (2,8,9),false,(257081/500000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[11, 5, 171, 172, 32, 31],⟨areaIndex (2,5,7),true,(170903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[29, 162, 7, 107, 188, 186, 4],⟨areaIndex (1,5,8),true,(127731/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[28, 7, 16, 163, 22, 1, 33],⟨areaIndex (2,5,8),true,(28973/125000)⟩⟩, .regular ⟨.polynomial 33,[175, 18],⟨areaIndex (2,5,9),true,(714857/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 23, 184],⟨areaIndex (1,2,3),true,(168099/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 187, 176],⟨areaIndex (1,2,9),true,(283299/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[154, 186, 6],⟨areaIndex (3,4,7),false,(76071/125000)⟩⟩, .regular ⟨.polynomial 34,[187, 179, 13],⟨areaIndex (2,3,8),true,(8309/25000)⟩⟩,
   .regular ⟨.polynomial 1,[154, 8, 179],⟨areaIndex (4,7,9),false,(537811/1000000)⟩⟩, .regular ⟨.polynomial 35,[181, 180, 14],⟨areaIndex (2,8,9),true,(19731/62500)⟩⟩,
   .regular ⟨.polynomial 43,[5, 9, 17, 190, 121],⟨areaIndex (1,2,7),true,(48861/500000)⟩⟩, .regular ⟨.polynomial 36,[18, 185, 5, 31, 156],⟨areaIndex (1,2,4),true,(311363/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(311363/1000000)⟩, ⟨areaIndex (1,2,7),true,(48861/500000)⟩, ⟨areaIndex (2,8,9),true,(19731/62500)⟩,
   ⟨areaIndex (4,7,9),false,(537811/1000000)⟩, ⟨areaIndex (2,3,8),true,(8309/25000)⟩, ⟨areaIndex (3,4,7),false,(76071/125000)⟩,
   ⟨areaIndex (1,2,9),true,(283299/1000000)⟩, ⟨areaIndex (1,2,3),true,(168099/500000)⟩, ⟨areaIndex (2,5,9),true,(714857/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(28973/125000)⟩, ⟨areaIndex (1,5,8),true,(127731/500000)⟩, ⟨areaIndex (2,5,7),true,(170903/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 6,[9, 183, 8, 184, 23],⟨areaIndex (2,5,7),true,(6849/40000)⟩⟩, .regular ⟨.polynomial 7,[201, 179, 32, 181, 6],⟨areaIndex (1,3,9),true,(139351/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 183, 199, 195, 166],⟨areaIndex (2,4,5),true,(29379/250000)⟩⟩, .regular ⟨.polynomial 19,[181, 3, 197, 196, 1, 15, 161],⟨areaIndex (1,3,7),true,(36621/250000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 179, 203, 32, 23, 122, 127],⟨areaIndex (1,4,8),true,(206221/1000000)⟩⟩, .regular ⟨.polynomial 45,[205, 175, 185, 15, 3, 180, 167],⟨areaIndex (3,5,8),true,(60589/500000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 176, 179, 14, 190, 180, 20],⟨areaIndex (2,4,8),true,(155367/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 24, 181, 191, 15, 180, 165],⟨areaIndex (5,7,8),true,(14403/125000)⟩⟩,
   .regular ⟨.polynomial 26,[201, 178, 189, 10, 5, 185, 131],⟨areaIndex (4,8,9),true,(115579/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 201],⟨areaIndex (1,2,3),true,(168603/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 168, 1],⟨areaIndex (2,8,9),false,(51337/100000)⟩⟩, .regular ⟨.polynomial 46,[5, 29, 3],⟨areaIndex (3,5,7),true,(191381/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(191381/500000)⟩, ⟨areaIndex (2,8,9),false,(51337/100000)⟩, ⟨areaIndex (1,2,3),true,(168603/500000)⟩,
   ⟨areaIndex (4,8,9),true,(115579/1000000)⟩, ⟨areaIndex (5,7,8),true,(14403/125000)⟩, ⟨areaIndex (2,4,8),true,(155367/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(60589/500000)⟩, ⟨areaIndex (1,4,8),true,(206221/1000000)⟩, ⟨areaIndex (1,3,7),true,(36621/250000)⟩,
   ⟨areaIndex (2,4,5),true,(29379/250000)⟩, ⟨areaIndex (1,3,9),true,(139351/1000000)⟩, ⟨areaIndex (2,5,7),true,(6849/40000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 30,[185, 3, 29],⟨areaIndex (4,7,9),true,(13531/40000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 179] ⟨areaIndex (1,3,8),true,(133941/1000000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(168603/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[180, 198, 209, 16, 1, 19, 192],⟨areaIndex (3,7,8),true,(36633/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[180, 134, 11, 2, 210, 194, 3],⟨areaIndex (7,8,9),true,(32469/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[140, 5, 16, 209, 7, 2],⟨areaIndex (1,2,7),true,(49117/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 2, 202, 210, 3, 217, 28],⟨areaIndex (1,5,7),true,(174097/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[177, 6, 202, 31, 176, 193],⟨areaIndex (5,7,9),false,(574469/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[177, 190, 22, 29, 143, 210],⟨areaIndex (2,3,8),false,(536757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[10, 4, 204, 205, 14, 207],⟨areaIndex (2,4,7),true,(153867/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[11, 5, 205, 206, 31, 30],⟨areaIndex (2,5,7),true,(171489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[28, 196, 7, 141, 222, 220, 4],⟨areaIndex (1,5,8),true,(51227/200000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(51227/200000)⟩, ⟨areaIndex (2,5,7),true,(171489/1000000)⟩, ⟨areaIndex (2,4,7),true,(153867/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(536757/1000000)⟩, ⟨areaIndex (5,7,9),false,(574469/1000000)⟩, ⟨areaIndex (1,5,7),true,(174097/500000)⟩,
   ⟨areaIndex (1,2,7),true,(49117/500000)⟩, ⟨areaIndex (7,8,9),true,(32469/250000)⟩, ⟨areaIndex (3,7,8),true,(36633/250000)⟩,
   ⟨areaIndex (1,2,5),true,(168603/500000)⟩, ⟨areaIndex (1,3,8),true,(133941/1000000)⟩, ⟨areaIndex (4,7,9),true,(13531/40000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[27, 7, 15, 197, 21, 1, 32],⟨areaIndex (2,5,8),true,(232409/1000000)⟩⟩, .regular ⟨.polynomial 33,[209, 17],⟨areaIndex (2,5,9),true,(357537/500000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 22, 218],⟨areaIndex (1,2,3),true,(168859/500000)⟩⟩, .regular ⟨.polynomial 48,[9, 221, 210],⟨areaIndex (1,2,9),true,(142117/500000)⟩⟩,
   .regular ⟨.polynomial 0,[188, 220, 6],⟨areaIndex (3,4,7),false,(304103/500000)⟩⟩, .regular ⟨.polynomial 34,[221, 213, 13],⟨areaIndex (2,3,8),true,(83133/250000)⟩⟩,
   .regular ⟨.polynomial 1,[188, 8, 213],⟨areaIndex (4,7,9),false,(537449/1000000)⟩⟩, .regular ⟨.polynomial 35,[215, 214, 14],⟨areaIndex (2,8,9),true,(78969/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 9, 17, 224, 155],⟨areaIndex (1,2,7),true,(24607/250000)⟩⟩, .regular ⟨.polynomial 36,[18, 219, 5, 30, 190],⟨areaIndex (1,2,4),true,(313193/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 217, 8, 218, 23],⟨areaIndex (2,5,7),true,(85821/500000)⟩⟩, .regular ⟨.polynomial 7,[235, 213, 31, 215, 6],⟨areaIndex (1,3,9),true,(34881/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(34881/250000)⟩, ⟨areaIndex (2,5,7),true,(85821/500000)⟩, ⟨areaIndex (1,2,4),true,(313193/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(24607/250000)⟩, ⟨areaIndex (2,8,9),true,(78969/250000)⟩, ⟨areaIndex (4,7,9),false,(537449/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(83133/250000)⟩, ⟨areaIndex (3,4,7),false,(304103/500000)⟩, ⟨areaIndex (1,2,9),true,(142117/500000)⟩,
   ⟨areaIndex (1,2,3),true,(168859/500000)⟩, ⟨areaIndex (2,5,9),true,(357537/500000)⟩, ⟨areaIndex (2,5,8),true,(232409/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 44,[2, 217, 233, 229, 200],⟨areaIndex (2,4,5),true,(117707/1000000)⟩⟩, .regular ⟨.polynomial 19,[215, 3, 231, 230, 1, 15, 195],⟨areaIndex (1,3,7),true,(146799/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 213, 237, 31, 23, 156, 161],⟨areaIndex (1,4,8),true,(207229/1000000)⟩⟩, .regular ⟨.polynomial 45,[239, 209, 219, 15, 3, 214, 201],⟨areaIndex (3,5,8),true,(60633/500000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 210, 213, 14, 224, 214, 20],⟨areaIndex (2,4,8),true,(155727/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 24, 215, 225, 15, 214, 199],⟨areaIndex (5,7,8),true,(28827/250000)⟩⟩,
   .regular ⟨.polynomial 26,[235, 212, 223, 10, 5, 219, 165],⟨areaIndex (4,8,9),true,(115617/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 235],⟨areaIndex (1,2,3),true,(338227/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 202, 1],⟨areaIndex (2,8,9),false,(128243/250000)⟩⟩, .regular ⟨.polynomial 46,[5, 29, 3],⟨areaIndex (3,5,7),true,(191553/500000)⟩⟩,
   .regular ⟨.polynomial 30,[219, 3, 29],⟨areaIndex (4,7,9),true,(338493/1000000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 213] ⟨areaIndex (1,3,8),true,(13401/100000)⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(13401/100000)⟩, ⟨areaIndex (4,7,9),true,(338493/1000000)⟩, ⟨areaIndex (3,5,7),true,(191553/500000)⟩,
   ⟨areaIndex (2,8,9),false,(128243/250000)⟩, ⟨areaIndex (1,2,3),true,(338227/1000000)⟩, ⟨areaIndex (4,8,9),true,(115617/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(28827/250000)⟩, ⟨areaIndex (2,4,8),true,(155727/1000000)⟩, ⟨areaIndex (3,5,8),true,(60633/500000)⟩,
   ⟨areaIndex (1,4,8),true,(207229/1000000)⟩, ⟨areaIndex (1,3,7),true,(146799/1000000)⟩, ⟨areaIndex (2,4,5),true,(117707/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(338227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[214, 232, 243, 16, 1, 19, 226],⟨areaIndex (3,7,8),true,(73289/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[214, 168, 11, 2, 244, 228, 3],⟨areaIndex (7,8,9),true,(16241/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[174, 5, 16, 243, 7, 2],⟨areaIndex (1,2,7),true,(49343/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 2, 236, 244, 3, 251, 28],⟨areaIndex (1,5,7),true,(349093/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[211, 6, 236, 31, 210, 227],⟨areaIndex (5,7,9),false,(22963/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[211, 224, 22, 29, 177, 244],⟨areaIndex (2,3,8),false,(21441/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[10, 4, 238, 239, 14, 241],⟨areaIndex (2,4,7),true,(38513/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[11, 5, 239, 240, 31, 30],⟨areaIndex (2,5,7),true,(6871/40000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[28, 230, 7, 175, 256, 254, 4],⟨areaIndex (1,5,8),true,(256457/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[27, 7, 15, 231, 21, 1, 32],⟨areaIndex (2,5,8),true,(116353/500000)⟩⟩, .regular ⟨.polynomial 33,[243, 17],⟨areaIndex (2,5,9),true,(357579/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(357579/500000)⟩, ⟨areaIndex (2,5,8),true,(116353/500000)⟩, ⟨areaIndex (1,5,8),true,(256457/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(6871/40000)⟩, ⟨areaIndex (2,4,7),true,(38513/250000)⟩, ⟨areaIndex (2,3,8),false,(21441/40000)⟩,
   ⟨areaIndex (5,7,9),false,(22963/40000)⟩, ⟨areaIndex (1,5,7),true,(349093/1000000)⟩, ⟨areaIndex (1,2,7),true,(49343/500000)⟩,
   ⟨areaIndex (7,8,9),true,(16241/125000)⟩, ⟨areaIndex (3,7,8),true,(73289/500000)⟩, ⟨areaIndex (1,2,5),true,(338227/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[8, 22, 252],⟨areaIndex (1,2,3),true,(67697/200000)⟩⟩, .regular ⟨.polynomial 48,[9, 255, 244],⟨areaIndex (1,2,9),true,(142343/500000)⟩⟩,
   .regular ⟨.polynomial 0,[222, 254, 6],⟨areaIndex (3,4,7),false,(608021/1000000)⟩⟩, .regular ⟨.polynomial 34,[255, 247, 13],⟨areaIndex (2,3,8),true,(166289/500000)⟩⟩,
   .regular ⟨.polynomial 1,[222, 8, 247],⟨areaIndex (4,7,9),false,(33579/62500)⟩⟩, .regular ⟨.polynomial 35,[249, 248, 14],⟨areaIndex (2,8,9),true,(39491/125000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 9, 17, 258, 189],⟨areaIndex (1,2,7),true,(19757/200000)⟩⟩, .regular ⟨.polynomial 36,[18, 253, 5, 30, 224],⟨areaIndex (1,2,4),true,(314149/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 251, 8, 252, 23],⟨areaIndex (2,5,7),true,(42961/250000)⟩⟩, .regular ⟨.polynomial 7,[269, 247, 31, 249, 6],⟨areaIndex (1,3,9),true,(69807/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 251, 267, 263, 234],⟨areaIndex (2,4,5),true,(117807/1000000)⟩⟩, .regular ⟨.polynomial 19,[249, 3, 265, 264, 1, 15, 229],⟨areaIndex (1,3,7),true,(146963/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(146963/1000000)⟩, ⟨areaIndex (2,4,5),true,(117807/1000000)⟩, ⟨areaIndex (1,3,9),true,(69807/500000)⟩,
   ⟨areaIndex (2,5,7),true,(42961/250000)⟩, ⟨areaIndex (1,2,4),true,(314149/1000000)⟩, ⟨areaIndex (1,2,7),true,(19757/200000)⟩,
   ⟨areaIndex (2,8,9),true,(39491/125000)⟩, ⟨areaIndex (4,7,9),false,(33579/62500)⟩, ⟨areaIndex (2,3,8),true,(166289/500000)⟩,
   ⟨areaIndex (3,4,7),false,(608021/1000000)⟩, ⟨areaIndex (1,2,9),true,(142343/500000)⟩, ⟨areaIndex (1,2,3),true,(67697/200000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 24,[11, 247, 271, 31, 23, 190, 195],⟨areaIndex (1,4,8),true,(207749/1000000)⟩⟩, .regular ⟨.polynomial 45,[273, 243, 253, 15, 3, 248, 235],⟨areaIndex (3,5,8),true,(121309/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 244, 247, 14, 258, 248, 20],⟨areaIndex (2,4,8),true,(155877/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 24, 249, 259, 15, 248, 233],⟨areaIndex (5,7,8),true,(57671/500000)⟩⟩,
   .regular ⟨.polynomial 26,[269, 246, 257, 10, 5, 253, 199],⟨areaIndex (4,8,9),true,(115633/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 269],⟨areaIndex (1,2,3),true,(84687/250000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 236, 1],⟨areaIndex (2,8,9),false,(256403/500000)⟩⟩, .regular ⟨.polynomial 46,[5, 29, 3],⟨areaIndex (3,5,7),true,(383229/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[253, 3, 29],⟨areaIndex (4,7,9),true,(338561/1000000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 247] ⟨areaIndex (1,3,8),true,(33507/250000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(84687/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[248, 266, 277, 16, 1, 19, 260],⟨areaIndex (3,7,8),true,(14659/100000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(14659/100000)⟩, ⟨areaIndex (1,2,5),true,(84687/250000)⟩, ⟨areaIndex (1,3,8),true,(33507/250000)⟩,
   ⟨areaIndex (4,7,9),true,(338561/1000000)⟩, ⟨areaIndex (3,5,7),true,(383229/1000000)⟩, ⟨areaIndex (2,8,9),false,(256403/500000)⟩,
   ⟨areaIndex (1,2,3),true,(84687/250000)⟩, ⟨areaIndex (4,8,9),true,(115633/1000000)⟩, ⟨areaIndex (5,7,8),true,(57671/500000)⟩,
   ⟨areaIndex (2,4,8),true,(155877/1000000)⟩, ⟨areaIndex (3,5,8),true,(121309/1000000)⟩, ⟨areaIndex (1,4,8),true,(207749/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[248, 202, 11, 2, 278, 262, 3],⟨areaIndex (7,8,9),true,(129943/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[208, 5, 16, 277, 7, 2],⟨areaIndex (1,2,7),true,(49457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 2, 270, 278, 3, 285, 28],⟨areaIndex (1,5,7),true,(174771/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[245, 6, 270, 31, 244, 261],⟨areaIndex (5,7,9),false,(573873/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[245, 258, 22, 29, 211, 278],⟨areaIndex (2,3,8),false,(535677/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[10, 4, 272, 273, 14, 275],⟨areaIndex (2,4,7),true,(154129/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[11, 5, 273, 274, 31, 30],⟨areaIndex (2,5,7),true,(1719/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[28, 264, 7, 209, 290, 288, 4],⟨areaIndex (1,5,8),true,(256619/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[27, 7, 15, 265, 21, 1, 32],⟨areaIndex (2,5,8),true,(4657/20000)⟩⟩, .regular ⟨.polynomial 33,[277, 17],⟨areaIndex (2,5,9),true,(89399/125000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 22, 286],⟨areaIndex (1,2,3),true,(338877/1000000)⟩⟩, .regular ⟨.polynomial 48,[9, 289, 278],⟨areaIndex (1,2,9),true,(142457/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,9),true,(142457/500000)⟩, ⟨areaIndex (1,2,3),true,(338877/1000000)⟩, ⟨areaIndex (2,5,9),true,(89399/125000)⟩,
   ⟨areaIndex (2,5,8),true,(4657/20000)⟩, ⟨areaIndex (1,5,8),true,(256619/1000000)⟩, ⟨areaIndex (2,5,7),true,(1719/10000)⟩,
   ⟨areaIndex (2,4,7),true,(154129/1000000)⟩, ⟨areaIndex (2,3,8),false,(535677/1000000)⟩, ⟨areaIndex (5,7,9),false,(573873/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(174771/500000)⟩, ⟨areaIndex (1,2,7),true,(49457/500000)⟩, ⟨areaIndex (7,8,9),true,(129943/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 0,[256, 288, 6],⟨areaIndex (3,4,7),false,(75993/125000)⟩⟩, .regular ⟨.polynomial 34,[289, 281, 13],⟨areaIndex (2,3,8),true,(33259/100000)⟩⟩,
   .regular ⟨.polynomial 1,[256, 8, 281],⟨areaIndex (4,7,9),false,(537187/1000000)⟩⟩, .regular ⟨.polynomial 35,[283, 282, 14],⟨areaIndex (2,8,9),true,(315943/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 9, 17, 292, 223],⟨areaIndex (1,2,7),true,(98959/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 287, 5, 30, 258],⟨areaIndex (1,2,4),true,(314637/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 285, 8, 286, 23],⟨areaIndex (2,5,7),true,(42983/250000)⟩⟩, .regular ⟨.polynomial 7,[303, 281, 31, 283, 6],⟨areaIndex (1,3,9),true,(139657/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 285, 301, 297, 268],⟨areaIndex (2,4,5),true,(58929/500000)⟩⟩, .regular ⟨.polynomial 19,[283, 3, 299, 298, 1, 15, 263],⟨areaIndex (1,3,7),true,(147043/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 281, 305, 31, 23, 224, 229],⟨areaIndex (1,4,8),true,(20799/100000)⟩⟩, .regular ⟨.polynomial 45,[307, 277, 287, 15, 3, 282, 269],⟨areaIndex (3,5,8),true,(12133/100000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(12133/100000)⟩, ⟨areaIndex (1,4,8),true,(20799/100000)⟩, ⟨areaIndex (1,3,7),true,(147043/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(58929/500000)⟩, ⟨areaIndex (1,3,9),true,(139657/1000000)⟩, ⟨areaIndex (2,5,7),true,(42983/250000)⟩,
   ⟨areaIndex (1,2,4),true,(314637/1000000)⟩, ⟨areaIndex (1,2,7),true,(98959/1000000)⟩, ⟨areaIndex (2,8,9),true,(315943/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(537187/1000000)⟩, ⟨areaIndex (2,3,8),true,(33259/100000)⟩, ⟨areaIndex (3,4,7),false,(75993/125000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 37,[18, 278, 281, 14, 292, 282, 20],⟨areaIndex (2,4,8),true,(3119/20000)⟩⟩, .regular ⟨.polynomial 25,[4, 24, 283, 293, 15, 282, 267],⟨areaIndex (5,7,8),true,(115357/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[303, 280, 291, 10, 5, 287, 233],⟨areaIndex (4,8,9),true,(2891/25000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 303],⟨areaIndex (1,2,3),true,(169501/500000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 270, 1],⟨areaIndex (2,8,9),false,(256363/500000)⟩⟩, .regular ⟨.polynomial 46,[5, 29, 3],⟨areaIndex (3,5,7),true,(383277/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[287, 3, 29],⟨areaIndex (4,7,9),true,(338583/1000000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 281] ⟨areaIndex (1,3,8),true,(134033/1000000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(169501/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[282, 300, 311, 16, 1, 19, 294],⟨areaIndex (3,7,8),true,(146593/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[282, 236, 11, 2, 312, 296, 3],⟨areaIndex (7,8,9),true,(32487/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[242, 5, 16, 311, 7, 2],⟨areaIndex (1,2,7),true,(99021/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(99021/1000000)⟩, ⟨areaIndex (7,8,9),true,(32487/250000)⟩, ⟨areaIndex (3,7,8),true,(146593/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(169501/500000)⟩, ⟨areaIndex (1,3,8),true,(134033/1000000)⟩, ⟨areaIndex (4,7,9),true,(338583/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(383277/1000000)⟩, ⟨areaIndex (2,8,9),false,(256363/500000)⟩, ⟨areaIndex (1,2,3),true,(169501/500000)⟩,
   ⟨areaIndex (4,8,9),true,(2891/25000)⟩, ⟨areaIndex (5,7,8),true,(115357/1000000)⟩, ⟨areaIndex (2,4,8),true,(3119/20000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 2, 304, 312, 3, 319, 28],⟨areaIndex (1,5,7),true,(174881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[279, 6, 304, 31, 278, 295],⟨areaIndex (5,7,9),false,(57379/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,2,3, true⟩,[279, 292, 22, 29, 245, 312],⟨areaIndex (2,3,8),false,(535509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[10, 4, 306, 307, 14, 309],⟨areaIndex (2,4,7),true,(77083/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[11, 5, 307, 308, 31, 30],⟨areaIndex (2,5,7),true,(171959/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[28, 298, 7, 243, 324, 322, 4],⟨areaIndex (1,5,8),true,(51339/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[27, 7, 15, 299, 21, 1, 32],⟨areaIndex (2,5,8),true,(232917/1000000)⟩⟩, .regular ⟨.polynomial 33,[311, 17],⟨areaIndex (2,5,9),true,(715207/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[8, 22, 320],⟨areaIndex (1,2,3),true,(42383/125000)⟩⟩, .regular ⟨.polynomial 48,[9, 323, 312],⟨areaIndex (1,2,9),true,(285021/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[290, 322, 6],⟨areaIndex (3,4,7),false,(607907/1000000)⟩⟩, .regular ⟨.polynomial 34,[323, 315, 13],⟨areaIndex (2,3,8),true,(332593/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(332593/1000000)⟩, ⟨areaIndex (3,4,7),false,(607907/1000000)⟩, ⟨areaIndex (1,2,9),true,(285021/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(42383/125000)⟩, ⟨areaIndex (2,5,9),true,(715207/1000000)⟩, ⟨areaIndex (2,5,8),true,(232917/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(51339/200000)⟩, ⟨areaIndex (2,5,7),true,(171959/1000000)⟩, ⟨areaIndex (2,4,7),true,(77083/500000)⟩,
   ⟨areaIndex (2,3,8),false,(535509/1000000)⟩, ⟨areaIndex (5,7,9),false,(57379/100000)⟩, ⟨areaIndex (1,5,7),true,(174881/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 1,[290, 8, 315],⟨areaIndex (4,7,9),false,(10743/20000)⟩⟩, .regular ⟨.polynomial 35,[317, 316, 14],⟨areaIndex (2,8,9),true,(78987/250000)⟩⟩,
   .regular ⟨.polynomial 43,[5, 9, 17, 326, 257],⟨areaIndex (1,2,7),true,(99043/1000000)⟩⟩, .regular ⟨.polynomial 36,[18, 321, 5, 30, 292],⟨areaIndex (1,2,4),true,(78719/250000)⟩⟩,
   .regular ⟨.polynomial 6,[9, 319, 8, 320, 23],⟨areaIndex (2,5,7),true,(171973/1000000)⟩⟩, .regular ⟨.polynomial 7,[337, 315, 31, 317, 6],⟨areaIndex (1,3,9),true,(69839/500000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 319, 335, 331, 302],⟨areaIndex (2,4,5),true,(117883/1000000)⟩⟩, .regular ⟨.polynomial 19,[317, 3, 333, 332, 1, 15, 297],⟨areaIndex (1,3,7),true,(73541/500000)⟩⟩,
   .regular ⟨.polynomial 24,[11, 315, 339, 31, 23, 258, 263],⟨areaIndex (1,4,8),true,(208107/1000000)⟩⟩, .regular ⟨.polynomial 45,[341, 311, 321, 15, 3, 316, 303],⟨areaIndex (3,5,8),true,(121341/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[18, 312, 315, 14, 326, 316, 20],⟨areaIndex (2,4,8),true,(155981/1000000)⟩⟩, .regular ⟨.polynomial 25,[4, 24, 317, 327, 15, 316, 301],⟨areaIndex (5,7,8),true,(28841/250000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (5,7,8),true,(28841/250000)⟩, ⟨areaIndex (2,4,8),true,(155981/1000000)⟩, ⟨areaIndex (3,5,8),true,(121341/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(208107/1000000)⟩, ⟨areaIndex (1,3,7),true,(73541/500000)⟩, ⟨areaIndex (2,4,5),true,(117883/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(69839/500000)⟩, ⟨areaIndex (2,5,7),true,(171973/1000000)⟩, ⟨areaIndex (1,2,4),true,(78719/250000)⟩,
   ⟨areaIndex (1,2,7),true,(99043/1000000)⟩, ⟨areaIndex (2,8,9),true,(78987/250000)⟩, ⟨areaIndex (4,7,9),false,(10743/20000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 26,[337, 314, 325, 10, 5, 321, 267],⟨areaIndex (4,8,9),true,(115643/1000000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 337],⟨areaIndex (1,2,3),true,(2713/8000)⟩⟩,
   .regular ⟨.polynomial 40,[3, 304, 1],⟨areaIndex (2,8,9),false,(128173/250000)⟩⟩, .regular ⟨.polynomial 46,[5, 29, 3],⟨areaIndex (3,5,7),true,(191649/500000)⟩⟩,
   .regular ⟨.polynomial 30,[321, 3, 29],⟨areaIndex (4,7,9),true,(338591/1000000)⟩⟩, .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 315] ⟨areaIndex (1,3,8),true,(67017/500000)⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (1,2,5),true,(2713/8000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,9), 7,3,8, false⟩,[316, 334, 345, 16, 1, 19, 328],⟨areaIndex (3,7,8),true,(73297/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[316, 270, 11, 2, 346, 330, 3],⟨areaIndex (7,8,9),true,(129949/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[276, 5, 16, 345, 7, 2],⟨areaIndex (1,2,7),true,(1548/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,8), 7,1,5, true⟩,[31, 2, 338, 346, 3, 353, 28],⟨areaIndex (1,5,7),true,(349867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,5,9, false⟩,[313, 6, 338, 31, 312, 329],⟨areaIndex (5,7,9),false,(573749/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(573749/1000000)⟩, ⟨areaIndex (1,5,7),true,(349867/1000000)⟩, ⟨areaIndex (1,2,7),true,(1548/15625)⟩,
   ⟨areaIndex (7,8,9),true,(129949/1000000)⟩, ⟨areaIndex (3,7,8),true,(73297/500000)⟩, ⟨areaIndex (1,2,5),true,(2713/8000)⟩,
   ⟨areaIndex (1,3,8),true,(67017/500000)⟩, ⟨areaIndex (4,7,9),true,(338591/1000000)⟩, ⟨areaIndex (3,5,7),true,(191649/500000)⟩,
   ⟨areaIndex (2,8,9),false,(128173/250000)⟩, ⟨areaIndex (1,2,3),true,(2713/8000)⟩, ⟨areaIndex (4,8,9),true,(115643/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[9, 3, 339, 340, 13, 342],⟨areaIndex (2,4,7),true,(77091/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,5, true⟩,[10, 4, 340, 341, 30, 29],⟨areaIndex (2,5,7),true,(34397/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,7), 8,1,5, true⟩,[27, 331, 6, 276, 357, 355, 3],⟨areaIndex (1,5,8),true,(64183/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,7,9), 8,2,5, true⟩,[26, 6, 14, 332, 20, 1, 31],⟨areaIndex (2,5,8),true,(58237/250000)⟩⟩,
   .regular ⟨.polynomial 33,[344, 16],⟨areaIndex (2,5,9),true,(357607/500000)⟩⟩, .regular ⟨.polynomial 47,[7, 21, 353],⟨areaIndex (1,2,3),true,(169577/500000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 356, 345],⟨areaIndex (1,2,9),true,(17817/62500)⟩⟩, .regular ⟨.polynomial 0,[323, 355, 6],⟨areaIndex (3,4,7),false,(607891/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[356, 348, 12],⟨areaIndex (2,3,8),true,(166297/500000)⟩⟩, .regular ⟨.polynomial 35,[349, 348, 12],⟨areaIndex (2,8,9),true,(315949/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[4, 8, 15, 358, 289],⟨areaIndex (1,2,7),true,(49541/500000)⟩⟩, .regular ⟨.polynomial 36,[16, 353, 4, 28, 324],⟨areaIndex (1,2,4),true,(314991/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(314991/1000000)⟩, ⟨areaIndex (1,2,7),true,(49541/500000)⟩, ⟨areaIndex (2,8,9),true,(315949/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(166297/500000)⟩, ⟨areaIndex (3,4,7),false,(607891/1000000)⟩, ⟨areaIndex (1,2,9),true,(17817/62500)⟩,
   ⟨areaIndex (1,2,3),true,(169577/500000)⟩, ⟨areaIndex (2,5,9),true,(357607/500000)⟩, ⟨areaIndex (2,5,8),true,(58237/250000)⟩,
   ⟨areaIndex (1,5,8),true,(64183/250000)⟩, ⟨areaIndex (2,5,7),true,(34397/200000)⟩, ⟨areaIndex (2,4,7),true,(77091/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 6,[8, 351, 7, 352, 21],⟨areaIndex (2,5,7),true,(21499/125000)⟩⟩, .regular ⟨.polynomial 7,[369, 347, 29, 349, 5],⟨areaIndex (1,3,9),true,(17461/125000)⟩⟩,
   .regular ⟨.polynomial 44,[2, 351, 367, 363, 334],⟨areaIndex (2,4,5),true,(23579/200000)⟩⟩, .regular ⟨.polynomial 19,[349, 3, 365, 364, 1, 14, 329],⟨areaIndex (1,3,7),true,(1471/10000)⟩⟩,
   .regular ⟨.polynomial 24,[10, 347, 371, 29, 21, 290, 295],⟨areaIndex (1,4,8),true,(208161/1000000)⟩⟩, .regular ⟨.polynomial 45,[373, 343, 353, 14, 3, 348, 335],⟨areaIndex (3,5,8),true,(24269/200000)⟩⟩,
   .regular ⟨.polynomial 37,[17, 344, 347, 13, 358, 348, 18],⟨areaIndex (2,4,8),true,(38999/250000)⟩⟩, .regular ⟨.polynomial 25,[4, 22, 349, 359, 14, 348, 333],⟨areaIndex (5,7,8),true,(115367/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[369, 346, 357, 10, 5, 353, 299],⟨areaIndex (4,8,9),true,(28911/250000)⟩⟩, .regular ⟨.polynomial 27,[10, 5, 369],⟨areaIndex (1,2,3),true,(169591/500000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 372, 361],⟨areaIndex (1,2,9),true,(142541/500000)⟩⟩, .regular ⟨.polynomial 40,[4, 337, 2],⟨areaIndex (2,8,9),false,(128169/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,8,9),false,(128169/250000)⟩, ⟨areaIndex (1,2,9),true,(142541/500000)⟩, ⟨areaIndex (1,2,3),true,(169591/500000)⟩,
   ⟨areaIndex (4,8,9),true,(28911/250000)⟩, ⟨areaIndex (5,7,8),true,(115367/1000000)⟩, ⟨areaIndex (2,4,8),true,(38999/250000)⟩,
   ⟨areaIndex (3,5,8),true,(24269/200000)⟩, ⟨areaIndex (1,4,8),true,(208161/1000000)⟩, ⟨areaIndex (1,3,7),true,(1471/10000)⟩,
   ⟨areaIndex (2,4,5),true,(23579/200000)⟩, ⟨areaIndex (1,3,9),true,(17461/125000)⟩, ⟨areaIndex (2,5,7),true,(21499/125000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 46,[6, 28, 4],⟨areaIndex (3,5,7),true,(191653/500000)⟩⟩, .regular ⟨.polynomial 30,[354, 4, 28],⟨areaIndex (4,7,9),true,(338593/1000000)⟩⟩,
   .support 41 ⟨areaIndex (2,3,8), areaIndex (1,2,3), areaIndex (1,3,8), (1023/1000)⟩ [17, 348] ⟨areaIndex (1,3,8),true,(26807/200000)⟩, .regular ⟨.polynomial 31,[5],⟨areaIndex (1,2,5),true,(169591/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,7,9, false⟩,[348, 302, 11, 1, 378, 362, 2],⟨areaIndex (7,8,9),true,(2599/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[308, 4, 16, 377, 7, 1],⟨areaIndex (1,2,7),true,(12387/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[6, 1, 369, 370, 11, 372],⟨areaIndex (2,4,7),true,(15419/100000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(15419/100000)⟩, ⟨areaIndex (1,2,7),true,(12387/125000)⟩, ⟨areaIndex (7,8,9),true,(2599/20000)⟩,
   ⟨areaIndex (1,2,5),true,(169591/500000)⟩, ⟨areaIndex (1,3,8),true,(26807/200000)⟩, ⟨areaIndex (4,7,9),true,(338593/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(191653/500000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(12387/125000)⟩, ⟨areaIndex (1,2,9),true,(142541/500000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(166297/500000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(15419/100000)⟩, ⟨areaIndex (2,4,8),true,(38999/250000)⟩, ⟨areaIndex (2,4,9),true,(347/500)⟩,
   ⟨areaIndex (2,5,9),true,(357607/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(31731/200000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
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
  have hb27 := replay_sound hs hx hr hb26 steps26_checked
  have hb28 := replay_sound hs hx hr hb27 steps27_checked
  have hb29 := replay_sound hs hx hr hb28 steps28_checked
  have hsub : exported.all (state28.contains) = true := by decide +kernel
  intro e he
  exact hb29 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSEF.RmpmpppppStage1
