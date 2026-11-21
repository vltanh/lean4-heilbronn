module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121659/500000),(598847/1000000)), ((15363/125000),(97947/250000)), ((94371/200000),(740739/1000000)), ((36421/50000),(907/1000)), ((23207/125000),(318049/500000)), ((394843/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((517059/1000000),(790911/1000000)), ((225303/1000000),(249837/500000)), ((238429/1000000),(277151/500000)), ((36211/100000),(676663/1000000)), ((888923/1000000),(1)), ((70299/200000),(586899/1000000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (5,7,9) true, Bracket.fact (5,8,9) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (4,7,9) true, Bracket.fact (3,5,7) true,
   Bracket.fact (4,8,9) true, Bracket.fact (3,5,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false,
   Bracket.fact (1,3,7) false, Bracket.fact (1,3,8) true, Bracket.fact (2,4,7) false,
   Bracket.fact (2,4,8) true, Bracket.fact (1,4,8) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (1,8,9) false, Bracket.fact (0,8,9) false, Bracket.fact (0,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(244523209359/500000000000)⟩, ⟨areaIndex (2,8,9),false,(494373666109/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(161015245529/200000000000)⟩,
   ⟨areaIndex (2,3,9),false,(11735487529/40000000000)⟩, ⟨areaIndex (2,3,5),false,(191223497/200000000)⟩, ⟨areaIndex (1,5,9),false,(118653529337/125000000000)⟩,
   ⟨areaIndex (1,4,9),false,(5343993661/6250000000)⟩, ⟨areaIndex (1,2,9),false,(72521348733/200000000000)⟩, ⟨areaIndex (0,5,9),false,(378341/500000)⟩,
   ⟨areaIndex (0,3,9),false,(111101/200000)⟩, ⟨areaIndex (0,3,5),false,(378341/500000)⟩, ⟨areaIndex (0,2,9),false,(29660463823/50000000000)⟩,
   ⟨areaIndex (0,2,4),false,(357638980581/500000000000)⟩, ⟨areaIndex (0,2,3),false,(827107945067/1000000000000)⟩, ⟨areaIndex (0,1,9),false,(18668079469/31250000000)⟩,
   ⟨areaIndex (0,1,5),false,(37057365927/125000000000)⟩, ⟨areaIndex (0,1,3),false,(179894411891/250000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(141521/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(372151942213/500000000000)⟩,
   ⟨areaIndex (2,3,4),true,(16774179861/50000000000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(2694662123/15625000000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(95710339549/125000000000)⟩,
   ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩, ⟨areaIndex (0,3,5),true,(190839/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,7),true,(59375850471/500000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(2158948299/15625000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (244523209359/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (494373666109/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (161015245529/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (11735487529/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (191223497/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (118653529337/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (5343993661/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (72521348733/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (378341/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (111101/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (378341/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (29660463823/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (357638980581/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (827107945067/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (18668079469/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (37057365927/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (179894411891/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (141521/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (372151942213/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (16774179861/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (2694662123/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (95710339549/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (190839/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (59375850471/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (2158948299/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def terms0 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause0 : Clause := [(terms0.index facts).getD []]

theorem clause0_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause0).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms0 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms0,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,9) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,3,5) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 0 1 2 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 0 8 2 3 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 4 0 3 8 9

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 5 8 0 2 3 7

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 8 1 3 5 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 7 8 1 4 5 9

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,1,7,9)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,3,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,3,8,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,5,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,7,8)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms29 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause29 : Clause := [(terms29.index facts).getD []]

theorem clause29_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause29).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms29 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms29,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms30 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms31 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation32 : Relation := .fan (0,3,9) 8

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .fan (0,5,7) 8

def clause33 : Clause := [(relation33.index facts false).getD []]

def relation34 : Relation := .fan (0,5,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (1,2,3) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (1,5,7) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (2,4,5) 8

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨9,0,1,3,7⟩

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .six 0 9 1 5 7 8

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 9 2 3 5 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 9 2 5 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 1 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .six 5 7 0 3 8 9

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .affine (1,3,7,9)

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .affine (2,5,7,8)

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (1,3,9) 7

def clause48 : Clause := [(relation48.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 45],⟨areaIndex (2,7,8),false,(113629/500000)⟩⟩, .regular ⟨.polynomial 1,[54, 45, 35],⟨areaIndex (0,1,9),true,(304751/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 46, 25],⟨areaIndex (0,2,7),false,(40721/100000)⟩⟩, .regular ⟨.polynomial 3,[7, 34, 30],⟨areaIndex (3,5,7),false,(292059/500000)⟩⟩,
   .regular ⟨.polynomial 4,[60, 54, 58, 56, 20],⟨areaIndex (0,2,5),true,(57179/500000)⟩⟩, .regular ⟨.polynomial 5,[57, 48, 56, 53, 14],⟨areaIndex (0,2,8),true,(32579/200000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 47, 60, 48, 22],⟨areaIndex (1,2,5),true,(135017/1000000)⟩⟩, .regular ⟨.polynomial 7,[59, 34, 2, 38, 11],⟨areaIndex (0,2,7),true,(53409/250000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 12, 3, 39, 60],⟨areaIndex (2,5,7),false,(109137/200000)⟩⟩, .regular ⟨.polynomial 8,[51, 36, 2, 40, 13],⟨areaIndex (1,2,7),true,(47273/500000)⟩⟩,
   .regular ⟨.polynomial 9,[41, 35, 40, 37, 14],⟨areaIndex (2,7,9),true,(47321/500000)⟩⟩, .regular ⟨.polynomial 10,[40, 31, 36, 32, 15],⟨areaIndex (4,5,9),true,(68/625)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(68/625)⟩, ⟨areaIndex (2,7,9),true,(47321/500000)⟩, ⟨areaIndex (1,2,7),true,(47273/500000)⟩,
   ⟨areaIndex (2,5,7),false,(109137/200000)⟩, ⟨areaIndex (0,2,7),true,(53409/250000)⟩, ⟨areaIndex (1,2,5),true,(135017/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(32579/200000)⟩, ⟨areaIndex (0,2,5),true,(57179/500000)⟩, ⟨areaIndex (3,5,7),false,(292059/500000)⟩,
   ⟨areaIndex (0,2,7),false,(40721/100000)⟩, ⟨areaIndex (0,1,9),true,(304751/1000000)⟩, ⟨areaIndex (2,7,8),false,(113629/500000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[6, 30, 57, 38, 11],⟨areaIndex (0,5,8),true,(104719/1000000)⟩⟩, .regular ⟨.polynomial 12,[39, 30, 35, 31, 12],⟨areaIndex (5,8,9),true,(19029/125000)⟩⟩,
   .regular ⟨.polynomial 13,[50, 39, 21, 14, 19],⟨areaIndex (2,4,9),true,(16029/50000)⟩⟩, .regular ⟨.polynomial 14,[40, 32, 4, 1, 16],⟨areaIndex (5,7,9),true,(9981/62500)⟩⟩,
   .regular ⟨.polynomial 15,[43, 14, 0, 72, 5, 70, 18],⟨areaIndex (0,1,7),true,(8437/62500)⟩⟩, .regular ⟨.polynomial 16,[49, 62, 44, 65, 48, 4, 13],⟨areaIndex (0,2,8),true,(179597/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[66, 3, 61, 51, 65, 46, 30],⟨areaIndex (3,8,9),true,(15197/125000)⟩⟩, .regular ⟨.polynomial 18,[71, 37, 50, 6, 68, 45, 16],⟨areaIndex (3,5,8),true,(246133/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[61, 37, 40, 55, 59, 38, 25],⟨areaIndex (3,7,8),true,(116217/1000000)⟩⟩, .regular ⟨.polynomial 20,[59, 38, 9, 56, 57, 39, 26],⟨areaIndex (4,7,8),true,(1911/20000)⟩⟩,
   .regular ⟨.polynomial 21,[5, 66, 56],⟨areaIndex (0,1,9),true,(10031/31250)⟩⟩, .regular ⟨.polynomial 22,[71, 68, 2],⟨areaIndex (0,3,7),true,(302217/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(302217/1000000)⟩, ⟨areaIndex (0,1,9),true,(10031/31250)⟩, ⟨areaIndex (4,7,8),true,(1911/20000)⟩,
   ⟨areaIndex (3,7,8),true,(116217/1000000)⟩, ⟨areaIndex (3,5,8),true,(246133/1000000)⟩, ⟨areaIndex (3,8,9),true,(15197/125000)⟩,
   ⟨areaIndex (0,2,8),true,(179597/1000000)⟩, ⟨areaIndex (0,1,7),true,(8437/62500)⟩, ⟨areaIndex (5,7,9),true,(9981/62500)⟩,
   ⟨areaIndex (2,4,9),true,(16029/50000)⟩, ⟨areaIndex (5,8,9),true,(19029/125000)⟩, ⟨areaIndex (0,5,8),true,(104719/1000000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[72, 67, 5],⟨areaIndex (0,3,9),true,(38447/125000)⟩⟩, .regular ⟨.polynomial 24,[12, 70, 43],⟨areaIndex (0,5,7),true,(290719/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[13, 69, 12],⟨areaIndex (0,5,9),true,(349951/1000000)⟩⟩, .regular ⟨.polynomial 26,[17, 67, 58],⟨areaIndex (1,2,3),true,(140273/500000)⟩⟩,
   .regular ⟨.polynomial 27,[59, 52, 7],⟨areaIndex (2,3,8),true,(302217/1000000)⟩⟩, .support 28 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 20] ⟨areaIndex (0,2,5),true,(33911/250000)⟩,
   .regular ⟨.polynomial 29,[2],⟨areaIndex (1,2,5),true,(140273/500000)⟩⟩, .regular ⟨.polynomial 30,[52],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[46, 66, 76, 15, 88, 43],⟨areaIndex (0,2,7),false,(39403/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[47, 67, 77, 16, 48, 41],⟨areaIndex (0,5,7),false,(283617/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[48, 68, 78, 17, 89, 40],⟨areaIndex (1,4,7),false,(567303/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[48, 66, 11, 27, 5, 3],⟨areaIndex (2,5,7),false,(458357/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,5,7),false,(458357/1000000)⟩, ⟨areaIndex (1,4,7),false,(567303/1000000)⟩, ⟨areaIndex (0,5,7),false,(283617/500000)⟩,
   ⟨areaIndex (0,2,7),false,(39403/100000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(140273/500000)⟩,
   ⟨areaIndex (0,2,5),true,(33911/250000)⟩, ⟨areaIndex (2,3,8),true,(302217/1000000)⟩, ⟨areaIndex (1,2,3),true,(140273/500000)⟩,
   ⟨areaIndex (0,5,9),true,(349951/1000000)⟩, ⟨areaIndex (0,5,7),true,(290719/1000000)⟩, ⟨areaIndex (0,3,9),true,(38447/125000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,3,5, false⟩,[49, 67, 12, 28, 86, 68],⟨areaIndex (3,5,7),true,(293419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,9, true⟩,[50, 8, 85, 19, 12, 67],⟨areaIndex (3,8,9),true,(61421/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 9, 86, 20, 84, 67, 59],⟨areaIndex (4,5,8),true,(113913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[50, 28, 83, 31, 12, 64],⟨areaIndex (5,7,9),true,(164633/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[49, 2, 83, 88, 51, 43],⟨areaIndex (2,8,9),false,(443703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[7, 59, 86, 28, 16, 61, 60],⟨areaIndex (3,8,9),true,(27227/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[7, 20, 77, 79, 96, 88, 16],⟨areaIndex (0,5,8),true,(31353/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[11, 6, 70, 74, 95, 13],⟨areaIndex (0,2,7),true,(227387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[12, 7, 71, 75, 16, 13],⟨areaIndex (1,2,7),true,(14383/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[13, 8, 72, 76, 75, 70],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[14, 9, 73, 77, 14],⟨areaIndex (3,5,7),false,(107/200)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[15, 27, 73, 18, 16, 88],⟨areaIndex (1,5,8),true,(154641/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(154641/1000000)⟩, ⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(14383/125000)⟩, ⟨areaIndex (0,2,7),true,(227387/1000000)⟩, ⟨areaIndex (0,5,8),true,(31353/250000)⟩,
   ⟨areaIndex (3,8,9),true,(27227/200000)⟩, ⟨areaIndex (2,8,9),false,(443703/1000000)⟩, ⟨areaIndex (5,7,9),true,(164633/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(113913/1000000)⟩, ⟨areaIndex (3,8,9),true,(61421/500000)⟩, ⟨areaIndex (3,5,7),true,(293419/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[12, 66, 72, 74, 73, 8],⟨areaIndex (5,8,9),true,(34843/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[51, 9, 3, 76, 105, 103, 26],⟨areaIndex (0,1,7),true,(17201/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 67, 4, 74, 75, 1],⟨areaIndex (5,7,9),true,(92317/500000)⟩⟩, .regular ⟨.polynomial 31,[29, 68],⟨areaIndex (1,4,9),true,(3477/5000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 96, 86],⟨areaIndex (0,1,9),true,(35801/100000)⟩⟩, .regular ⟨.polynomial 2,[9, 97, 7],⟨areaIndex (0,2,9),true,(210077/500000)⟩⟩,
   .regular ⟨.polynomial 32,[102, 97, 12],⟨areaIndex (0,3,9),true,(64427/200000)⟩⟩, .regular ⟨.polynomial 33,[12, 100, 73],⟨areaIndex (0,5,7),true,(77853/250000)⟩⟩,
   .regular ⟨.polynomial 34,[13, 99, 7],⟨areaIndex (0,5,9),true,(392627/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 97, 88],⟨areaIndex (1,2,3),true,(37633/125000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 93, 76],⟨areaIndex (1,5,7),true,(340641/1000000)⟩⟩, .regular ⟨.polynomial 37,[87, 85, 20],⟨areaIndex (2,4,5),true,(299913/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(299913/1000000)⟩, ⟨areaIndex (1,5,7),true,(340641/1000000)⟩, ⟨areaIndex (1,2,3),true,(37633/125000)⟩,
   ⟨areaIndex (0,5,9),true,(392627/1000000)⟩, ⟨areaIndex (0,5,7),true,(77853/250000)⟩, ⟨areaIndex (0,3,9),true,(64427/200000)⟩,
   ⟨areaIndex (0,2,9),true,(210077/500000)⟩, ⟨areaIndex (0,1,9),true,(35801/100000)⟩, ⟨areaIndex (1,4,9),true,(3477/5000)⟩,
   ⟨areaIndex (5,7,9),true,(92317/500000)⟩, ⟨areaIndex (0,1,7),true,(17201/100000)⟩, ⟨areaIndex (5,8,9),true,(34843/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 8,[2, 87, 29, 91, 28],⟨areaIndex (1,2,7),true,(971/8000)⟩⟩, .regular ⟨.polynomial 38,[115, 86, 4, 30, 66],⟨areaIndex (0,2,5),true,(36807/200000)⟩⟩,
   .regular ⟨.polynomial 10,[2, 82, 87, 83, 30],⟨areaIndex (4,5,9),true,(23591/200000)⟩⟩, .regular ⟨.polynomial 39,[89, 12, 88, 81, 27],⟨areaIndex (5,8,9),true,(178273/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 98, 108, 103, 78],⟨areaIndex (3,7,9),true,(5849/62500)⟩⟩, .regular ⟨.polynomial 14,[90, 82, 19, 1, 24],⟨areaIndex (5,7,9),true,(185547/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[98, 111, 93, 114, 97, 23, 19],⟨areaIndex (0,2,8),true,(199683/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 110, 85, 14, 19, 111, 75],⟨areaIndex (1,7,8),true,(104873/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[100, 112, 95, 13, 99, 11, 79],⟨areaIndex (3,5,7),true,(329749/1000000)⟩⟩, .regular ⟨.polynomial 43,[96, 112, 87, 15, 95, 113, 77],⟨areaIndex (2,7,8),true,(97359/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[104, 8, 114, 39, 17, 97, 72],⟨areaIndex (0,1,7),true,(35547/200000)⟩⟩, .regular ⟨.polynomial 45,[119, 5, 114, 2, 16, 89, 37],⟨areaIndex (3,8,9),true,(137299/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(137299/1000000)⟩, ⟨areaIndex (0,1,7),true,(35547/200000)⟩, ⟨areaIndex (2,7,8),true,(97359/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(329749/1000000)⟩, ⟨areaIndex (1,7,8),true,(104873/1000000)⟩, ⟨areaIndex (0,2,8),true,(199683/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(185547/1000000)⟩, ⟨areaIndex (3,7,9),true,(5849/62500)⟩, ⟨areaIndex (5,8,9),true,(178273/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(23591/200000)⟩, ⟨areaIndex (0,2,5),true,(36807/200000)⟩, ⟨areaIndex (1,2,7),true,(971/8000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 18,[124, 90, 103, 29, 48, 98, 39],⟨areaIndex (3,5,8),true,(264729/1000000)⟩⟩, .regular ⟨.polynomial 19,[114, 90, 93, 5, 112, 91, 78],⟨areaIndex (3,7,8),true,(117987/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[112, 91, 11, 6, 22, 92, 79],⟨areaIndex (4,7,8),true,(98059/1000000)⟩⟩, .regular ⟨.polynomial 21,[4, 119, 109],⟨areaIndex (0,1,9),true,(72747/200000)⟩⟩,
   .regular ⟨.polynomial 22,[124, 121, 2],⟨areaIndex (0,3,7),true,(303987/1000000)⟩⟩, .regular ⟨.polynomial 23,[125, 120, 5],⟨areaIndex (0,3,9),true,(323299/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[17, 118, 109],⟨areaIndex (1,2,3),true,(2459/8000)⟩⟩, .regular ⟨.polynomial 46,[119, 113, 14],⟨areaIndex (1,3,9),true,(8737/31250)⟩⟩,
   .regular ⟨.polynomial 27,[111, 10, 6],⟨areaIndex (2,3,8),true,(154173/500000)⟩⟩, .regular ⟨.polynomial 47,[107, 11, 99],⟨areaIndex (2,5,7),true,(283359/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(2459/8000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[97, 117, 127, 12, 5, 3],⟨areaIndex (3,7,9),true,(2933/31250)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(2933/31250)⟩, ⟨areaIndex (1,2,5),true,(2459/8000)⟩, ⟨areaIndex (2,5,7),true,(283359/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(154173/500000)⟩, ⟨areaIndex (1,3,9),true,(8737/31250)⟩, ⟨areaIndex (1,2,3),true,(2459/8000)⟩,
   ⟨areaIndex (0,3,9),true,(323299/1000000)⟩, ⟨areaIndex (0,3,7),true,(303987/1000000)⟩, ⟨areaIndex (0,1,9),true,(72747/200000)⟩,
   ⟨areaIndex (4,7,8),true,(98059/1000000)⟩, ⟨areaIndex (3,7,8),true,(117987/1000000)⟩, ⟨areaIndex (3,5,8),true,(264729/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[97, 115, 7, 40, 22, 52],⟨areaIndex (2,5,7),false,(18039/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[98, 4, 133, 18, 131, 25, 106],⟨areaIndex (4,5,8),true,(23253/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[52, 104, 131, 43, 8, 106, 2],⟨areaIndex (3,8,9),true,(17411/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[52, 12, 19, 124, 141, 133, 31],⟨areaIndex (0,5,8),true,(25761/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[56, 19, 6, 119, 140, 26],⟨areaIndex (0,2,7),true,(47137/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[57, 20, 7, 120, 10, 6],⟨areaIndex (1,2,7),true,(25509/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[58, 21, 8, 121, 120, 115],⟨areaIndex (2,7,9),true,(50107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[59, 22, 9, 122, 59],⟨areaIndex (3,5,7),false,(530641/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[60, 19, 118, 11, 9, 133],⟨areaIndex (1,5,8),true,(5257/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 111, 23, 119, 118, 27],⟨areaIndex (5,8,9),true,(9069/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[96, 28, 3, 12, 150, 148, 18],⟨areaIndex (0,1,7),true,(188289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[54, 112, 4, 25, 120, 1],⟨areaIndex (5,7,9),true,(46607/250000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(46607/250000)⟩, ⟨areaIndex (0,1,7),true,(188289/1000000)⟩, ⟨areaIndex (5,8,9),true,(9069/50000)⟩,
   ⟨areaIndex (1,5,8),true,(5257/31250)⟩, ⟨areaIndex (3,5,7),false,(530641/1000000)⟩, ⟨areaIndex (2,7,9),true,(50107/500000)⟩,
   ⟨areaIndex (1,2,7),true,(25509/200000)⟩, ⟨areaIndex (0,2,7),true,(47137/200000)⟩, ⟨areaIndex (0,5,8),true,(25761/200000)⟩,
   ⟨areaIndex (3,8,9),true,(17411/125000)⟩, ⟨areaIndex (4,5,8),true,(23253/200000)⟩, ⟨areaIndex (2,5,7),false,(18039/40000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 0,[141, 26],⟨areaIndex (0,2,3),true,(697209/1000000)⟩⟩, .regular ⟨.polynomial 31,[22, 114],⟨areaIndex (1,4,9),true,(697909/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 142, 132],⟨areaIndex (0,1,9),true,(374289/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 143, 8],⟨areaIndex (0,2,9),true,(428899/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[148, 143, 13],⟨areaIndex (0,3,9),true,(40661/125000)⟩⟩, .regular ⟨.polynomial 33,[13, 146, 119],⟨areaIndex (0,5,7),true,(62961/200000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 145, 8],⟨areaIndex (0,5,9),true,(80637/200000)⟩⟩, .regular ⟨.polynomial 35,[13, 143, 134],⟨areaIndex (1,2,3),true,(62709/200000)⟩⟩,
   .regular ⟨.polynomial 48,[144, 138, 20],⟨areaIndex (1,3,9),true,(17491/62500)⟩⟩, .regular ⟨.polynomial 36,[12, 37, 123],⟨areaIndex (1,5,7),true,(366097/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[134, 132, 20],⟨areaIndex (2,4,5),true,(60453/200000)⟩⟩, .regular ⟨.polynomial 7,[10, 25, 45, 138, 75],⟨areaIndex (0,2,7),true,(236687/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(236687/1000000)⟩, ⟨areaIndex (2,4,5),true,(60453/200000)⟩, ⟨areaIndex (1,5,7),true,(366097/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(17491/62500)⟩, ⟨areaIndex (1,2,3),true,(62709/200000)⟩, ⟨areaIndex (0,5,9),true,(80637/200000)⟩,
   ⟨areaIndex (0,5,7),true,(62961/200000)⟩, ⟨areaIndex (0,3,9),true,(40661/125000)⟩, ⟨areaIndex (0,2,9),true,(428899/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(374289/1000000)⟩, ⟨areaIndex (1,4,9),true,(697909/1000000)⟩, ⟨areaIndex (0,2,3),true,(697209/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 8,[4, 26, 25, 139, 76],⟨areaIndex (1,2,7),true,(2023/15625)⟩⟩, .regular ⟨.polynomial 38,[163, 134, 6, 26, 114],⟨areaIndex (0,2,5),true,(198551/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 130, 135, 131, 78],⟨areaIndex (4,5,9),true,(59161/500000)⟩⟩, .regular ⟨.polynomial 39,[137, 15, 136, 129, 26],⟨areaIndex (5,8,9),true,(181561/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 146, 156, 7, 126],⟨areaIndex (3,7,9),true,(1472/15625)⟩⟩, .regular ⟨.polynomial 14,[138, 130, 22, 1, 72],⟨areaIndex (5,7,9),true,(186469/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[146, 159, 32, 162, 145, 26, 22],⟨areaIndex (0,2,8),true,(101341/500000)⟩⟩, .regular ⟨.polynomial 41,[9, 158, 133, 16, 22, 159, 123],⟨areaIndex (1,7,8),true,(13959/125000)⟩⟩,
   .regular ⟨.polynomial 42,[148, 160, 34, 15, 147, 13, 127],⟨areaIndex (3,5,7),true,(335277/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 160, 135, 17, 143, 161, 125],⟨areaIndex (2,7,8),true,(9897/100000)⟩⟩,
   .regular ⟨.polynomial 44,[152, 8, 162, 35, 19, 36, 120],⟨areaIndex (0,1,7),true,(190179/1000000)⟩⟩, .regular ⟨.polynomial 18,[22, 137, 150, 31, 42, 145, 86],⟨areaIndex (3,5,8),true,(53341/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(53341/200000)⟩, ⟨areaIndex (0,1,7),true,(190179/1000000)⟩, ⟨areaIndex (2,7,8),true,(9897/100000)⟩,
   ⟨areaIndex (3,5,7),true,(335277/1000000)⟩, ⟨areaIndex (1,7,8),true,(13959/125000)⟩, ⟨areaIndex (0,2,8),true,(101341/500000)⟩,
   ⟨areaIndex (5,7,9),true,(186469/1000000)⟩, ⟨areaIndex (3,7,9),true,(1472/15625)⟩, ⟨areaIndex (5,8,9),true,(181561/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(59161/500000)⟩, ⟨areaIndex (0,2,5),true,(198551/1000000)⟩, ⟨areaIndex (1,2,7),true,(2023/15625)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 19,[161, 137, 140, 4, 15, 138, 125],⟨areaIndex (3,7,8),true,(23817/200000)⟩⟩, .regular ⟨.polynomial 20,[159, 138, 10, 5, 23, 139, 126],⟨areaIndex (4,7,8),true,(99193/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 166, 156],⟨areaIndex (0,1,9),true,(376179/1000000)⟩⟩, .regular ⟨.polynomial 22,[171, 168, 2],⟨areaIndex (0,3,7),true,(61017/200000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 164, 155],⟨areaIndex (1,2,3),true,(19717/62500)⟩⟩, .regular ⟨.polynomial 46,[165, 159, 12],⟨areaIndex (1,3,9),true,(17513/62500)⟩⟩,
   .regular ⟨.polynomial 27,[157, 8, 5],⟨areaIndex (2,3,8),true,(62211/200000)⟩⟩, .regular ⟨.polynomial 47,[153, 9, 145],⟨areaIndex (2,5,7),true,(28497/100000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(19717/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[143, 163, 173, 10, 28, 3],⟨areaIndex (3,7,9),true,(94263/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[143, 161, 6, 22, 20, 98],⟨areaIndex (2,5,7),false,(448139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[144, 4, 179, 16, 177, 24, 152],⟨areaIndex (4,5,8),true,(116529/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(116529/1000000)⟩, ⟨areaIndex (2,5,7),false,(448139/1000000)⟩, ⟨areaIndex (3,7,9),true,(94263/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19717/62500)⟩, ⟨areaIndex (2,5,7),true,(28497/100000)⟩, ⟨areaIndex (2,3,8),true,(62211/200000)⟩,
   ⟨areaIndex (1,3,9),true,(17513/62500)⟩, ⟨areaIndex (1,2,3),true,(19717/62500)⟩, ⟨areaIndex (0,3,7),true,(61017/200000)⟩,
   ⟨areaIndex (0,1,9),true,(376179/1000000)⟩, ⟨areaIndex (4,7,8),true,(99193/1000000)⟩, ⟨areaIndex (3,7,8),true,(23817/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[98, 150, 177, 44, 31, 152, 2],⟨areaIndex (3,8,9),true,(8743/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[98, 11, 17, 170, 187, 179, 31],⟨areaIndex (0,5,8),true,(129361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[102, 17, 6, 165, 37, 24],⟨areaIndex (0,2,7),true,(119707/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[103, 18, 7, 166, 10, 6],⟨areaIndex (1,2,7),true,(26293/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[104, 19, 8, 167, 166, 161],⟨areaIndex (2,7,9),true,(100379/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[105, 20, 9, 168, 105],⟨areaIndex (3,5,7),false,(52903/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[106, 18, 164, 11, 9, 179],⟨areaIndex (1,5,8),true,(6851/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 157, 21, 165, 164, 25],⟨areaIndex (5,8,9),true,(182719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[142, 26, 3, 12, 196, 194, 17],⟨areaIndex (0,1,7),true,(38647/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[100, 158, 4, 23, 166, 1],⟨areaIndex (5,7,9),true,(93399/500000)⟩⟩,
   .regular ⟨.polynomial 0,[187, 24],⟨areaIndex (0,2,3),true,(34941/50000)⟩⟩, .regular ⟨.polynomial 31,[21, 160],⟨areaIndex (1,4,9),true,(699043/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,4,9),true,(699043/1000000)⟩, ⟨areaIndex (0,2,3),true,(34941/50000)⟩, ⟨areaIndex (5,7,9),true,(93399/500000)⟩,
   ⟨areaIndex (0,1,7),true,(38647/200000)⟩, ⟨areaIndex (5,8,9),true,(182719/1000000)⟩, ⟨areaIndex (1,5,8),true,(6851/40000)⟩,
   ⟨areaIndex (3,5,7),false,(52903/100000)⟩, ⟨areaIndex (2,7,9),true,(100379/1000000)⟩, ⟨areaIndex (1,2,7),true,(26293/200000)⟩,
   ⟨areaIndex (0,2,7),true,(119707/500000)⟩, ⟨areaIndex (0,5,8),true,(129361/1000000)⟩, ⟨areaIndex (3,8,9),true,(8743/62500)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 1,[3, 188, 178],⟨areaIndex (0,1,9),true,(75847/200000)⟩⟩, .regular ⟨.polynomial 2,[10, 189, 8],⟨areaIndex (0,2,9),true,(432793/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[194, 189, 13],⟨areaIndex (0,3,9),true,(5092/15625)⟩⟩, .regular ⟨.polynomial 33,[13, 192, 165],⟨areaIndex (0,5,7),true,(315361/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 191, 8],⟨areaIndex (0,5,9),true,(10127/25000)⟩⟩, .regular ⟨.polynomial 35,[13, 189, 180],⟨areaIndex (1,2,3),true,(63493/200000)⟩⟩,
   .regular ⟨.polynomial 48,[190, 184, 20],⟨areaIndex (1,3,9),true,(280263/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 35, 169],⟨areaIndex (1,5,7),true,(375947/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[180, 178, 20],⟨areaIndex (2,4,5),true,(302529/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 25, 43, 184, 121],⟨areaIndex (0,2,7),true,(2999/12500)⟩⟩,
   .regular ⟨.polynomial 8,[4, 26, 25, 185, 122],⟨areaIndex (1,2,7),true,(132091/1000000)⟩⟩, .regular ⟨.polynomial 38,[209, 180, 6, 26, 160],⟨areaIndex (0,2,5),true,(10131/50000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(10131/50000)⟩, ⟨areaIndex (1,2,7),true,(132091/1000000)⟩, ⟨areaIndex (0,2,7),true,(2999/12500)⟩,
   ⟨areaIndex (2,4,5),true,(302529/1000000)⟩, ⟨areaIndex (1,5,7),true,(375947/1000000)⟩, ⟨areaIndex (1,3,9),true,(280263/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(63493/200000)⟩, ⟨areaIndex (0,5,9),true,(10127/25000)⟩, ⟨areaIndex (0,5,7),true,(315361/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(5092/15625)⟩, ⟨areaIndex (0,2,9),true,(432793/1000000)⟩, ⟨areaIndex (0,1,9),true,(75847/200000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 10,[3, 176, 181, 177, 124],⟨areaIndex (4,5,9),true,(29591/250000)⟩⟩, .regular ⟨.polynomial 39,[183, 15, 182, 175, 26],⟨areaIndex (5,8,9),true,(182787/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[11, 192, 202, 7, 172],⟨areaIndex (3,7,9),true,(18873/200000)⟩⟩, .regular ⟨.polynomial 14,[184, 176, 22, 1, 118],⟨areaIndex (5,7,9),true,(93407/500000)⟩⟩,
   .regular ⟨.polynomial 16,[192, 205, 32, 208, 191, 26, 22],⟨areaIndex (0,2,8),true,(1273/6250)⟩⟩, .regular ⟨.polynomial 41,[9, 204, 179, 16, 22, 205, 169],⟨areaIndex (1,7,8),true,(56933/500000)⟩⟩,
   .regular ⟨.polynomial 42,[194, 206, 34, 15, 193, 13, 173],⟨areaIndex (3,5,7),true,(168373/500000)⟩⟩, .regular ⟨.polynomial 43,[35, 206, 181, 17, 189, 207, 171],⟨areaIndex (2,7,8),true,(49823/500000)⟩⟩,
   .regular ⟨.polynomial 44,[198, 8, 208, 35, 19, 36, 166],⟨areaIndex (0,1,7),true,(48521/250000)⟩⟩, .regular ⟨.polynomial 18,[22, 183, 196, 31, 41, 191, 132],⟨areaIndex (3,5,8),true,(66869/250000)⟩⟩,
   .regular ⟨.polynomial 19,[207, 183, 186, 4, 15, 184, 171],⟨areaIndex (3,7,8),true,(29863/250000)⟩⟩, .regular ⟨.polynomial 20,[205, 184, 10, 5, 23, 185, 172],⟨areaIndex (4,7,8),true,(99583/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(99583/1000000)⟩, ⟨areaIndex (3,7,8),true,(29863/250000)⟩, ⟨areaIndex (3,5,8),true,(66869/250000)⟩,
   ⟨areaIndex (0,1,7),true,(48521/250000)⟩, ⟨areaIndex (2,7,8),true,(49823/500000)⟩, ⟨areaIndex (3,5,7),true,(168373/500000)⟩,
   ⟨areaIndex (1,7,8),true,(56933/500000)⟩, ⟨areaIndex (0,2,8),true,(1273/6250)⟩, ⟨areaIndex (5,7,9),true,(93407/500000)⟩,
   ⟨areaIndex (3,7,9),true,(18873/200000)⟩, ⟨areaIndex (5,8,9),true,(182787/1000000)⟩, ⟨areaIndex (4,5,9),true,(29591/250000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 21,[3, 212, 202],⟨areaIndex (0,1,9),true,(95021/250000)⟩⟩, .regular ⟨.polynomial 22,[217, 214, 2],⟨areaIndex (0,3,7),true,(76363/250000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 210, 201],⟨areaIndex (1,2,3),true,(318091/1000000)⟩⟩, .regular ⟨.polynomial 46,[211, 205, 12],⟨areaIndex (1,3,9),true,(56073/200000)⟩⟩,
   .regular ⟨.polynomial 27,[203, 8, 5],⟨areaIndex (2,3,8),true,(156049/500000)⟩⟩, .regular ⟨.polynomial 47,[199, 9, 191],⟨areaIndex (2,5,7),true,(142823/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(318091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[189, 209, 219, 10, 28, 3],⟨areaIndex (3,7,9),true,(94381/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[189, 207, 6, 22, 20, 144],⟨areaIndex (2,5,7),false,(447279/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[190, 4, 225, 16, 223, 24, 198],⟨areaIndex (4,5,8),true,(116559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[144, 196, 223, 44, 31, 198, 2],⟨areaIndex (3,8,9),true,(70033/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[144, 11, 17, 216, 233, 225, 31],⟨areaIndex (0,5,8),true,(32363/250000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(32363/250000)⟩, ⟨areaIndex (3,8,9),true,(70033/500000)⟩, ⟨areaIndex (4,5,8),true,(116559/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(447279/1000000)⟩, ⟨areaIndex (3,7,9),true,(94381/1000000)⟩, ⟨areaIndex (1,2,5),true,(318091/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(142823/500000)⟩, ⟨areaIndex (2,3,8),true,(156049/500000)⟩, ⟨areaIndex (1,3,9),true,(56073/200000)⟩,
   ⟨areaIndex (1,2,3),true,(318091/1000000)⟩, ⟨areaIndex (0,3,7),true,(76363/250000)⟩, ⟨areaIndex (0,1,9),true,(95021/250000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[148, 17, 6, 211, 37, 24],⟨areaIndex (0,2,7),true,(120429/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[149, 18, 7, 212, 10, 6],⟨areaIndex (1,2,7),true,(132793/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[150, 19, 8, 213, 212, 207],⟨areaIndex (2,7,9),true,(3139/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[151, 20, 9, 214, 151],⟨areaIndex (3,5,7),false,(264177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[152, 18, 210, 11, 9, 225],⟨areaIndex (1,5,8),true,(34463/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 203, 21, 211, 210, 25],⟨areaIndex (5,8,9),true,(91571/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[188, 26, 3, 12, 242, 240, 17],⟨areaIndex (0,1,7),true,(194859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[146, 204, 4, 23, 212, 1],⟨areaIndex (5,7,9),true,(93461/500000)⟩⟩,
   .regular ⟨.polynomial 0,[233, 24],⟨areaIndex (0,2,3),true,(87437/125000)⟩⟩, .regular ⟨.polynomial 31,[21, 206],⟨areaIndex (1,4,9),true,(699433/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 234, 224],⟨areaIndex (0,1,9),true,(380859/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 235, 8],⟨areaIndex (0,2,9),true,(217153/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(217153/500000)⟩, ⟨areaIndex (0,1,9),true,(380859/1000000)⟩, ⟨areaIndex (1,4,9),true,(699433/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(87437/125000)⟩, ⟨areaIndex (5,7,9),true,(93461/500000)⟩, ⟨areaIndex (0,1,7),true,(194859/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(91571/500000)⟩, ⟨areaIndex (1,5,8),true,(34463/200000)⟩, ⟨areaIndex (3,5,7),false,(264177/500000)⟩,
   ⟨areaIndex (2,7,9),true,(3139/31250)⟩, ⟨areaIndex (1,2,7),true,(132793/1000000)⟩, ⟨areaIndex (0,2,7),true,(120429/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 32,[240, 235, 13],⟨areaIndex (0,3,9),true,(163033/500000)⟩⟩, .regular ⟨.polynomial 33,[13, 238, 211],⟨areaIndex (0,5,7),true,(78863/250000)⟩⟩,
   .regular ⟨.polynomial 34,[14, 237, 8],⟨areaIndex (0,5,9),true,(202797/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 235, 226],⟨areaIndex (1,2,3),true,(318793/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[236, 230, 20],⟨areaIndex (1,3,9),true,(280381/1000000)⟩⟩, .regular ⟨.polynomial 36,[12, 35, 215],⟨areaIndex (1,5,7),true,(379181/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[226, 224, 20],⟨areaIndex (2,4,5),true,(302559/1000000)⟩⟩, .regular ⟨.polynomial 7,[10, 25, 43, 230, 167],⟨areaIndex (0,2,7),true,(241071/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 26, 25, 231, 168],⟨areaIndex (1,2,7),true,(66507/500000)⟩⟩, .regular ⟨.polynomial 38,[255, 226, 6, 26, 206],⟨areaIndex (0,2,5),true,(20391/100000)⟩⟩,
   .regular ⟨.polynomial 10,[3, 222, 227, 223, 170],⟨areaIndex (4,5,9),true,(3699/31250)⟩⟩, .regular ⟨.polynomial 39,[229, 15, 228, 221, 26],⟨areaIndex (5,8,9),true,(45791/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(45791/250000)⟩, ⟨areaIndex (4,5,9),true,(3699/31250)⟩, ⟨areaIndex (0,2,5),true,(20391/100000)⟩,
   ⟨areaIndex (1,2,7),true,(66507/500000)⟩, ⟨areaIndex (0,2,7),true,(241071/1000000)⟩, ⟨areaIndex (2,4,5),true,(302559/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(379181/1000000)⟩, ⟨areaIndex (1,3,9),true,(280381/1000000)⟩, ⟨areaIndex (1,2,3),true,(318793/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(202797/500000)⟩, ⟨areaIndex (0,5,7),true,(78863/250000)⟩, ⟨areaIndex (0,3,9),true,(163033/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 40,[11, 238, 248, 7, 218],⟨areaIndex (3,7,9),true,(94411/1000000)⟩⟩, .regular ⟨.polynomial 14,[230, 222, 22, 1, 164],⟨areaIndex (5,7,9),true,(186927/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[238, 251, 32, 254, 237, 26, 22],⟨areaIndex (0,2,8),true,(51019/250000)⟩⟩, .regular ⟨.polynomial 41,[9, 250, 225, 16, 22, 251, 215],⟨areaIndex (1,7,8),true,(114591/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[240, 252, 34, 15, 239, 13, 219],⟨areaIndex (3,5,7),true,(337283/1000000)⟩⟩, .regular ⟨.polynomial 43,[35, 252, 227, 17, 235, 253, 217],⟨areaIndex (2,7,8),true,(19983/200000)⟩⟩,
   .regular ⟨.polynomial 44,[244, 8, 254, 35, 19, 36, 212],⟨areaIndex (0,1,7),true,(195431/1000000)⟩⟩, .regular ⟨.polynomial 18,[22, 229, 242, 31, 41, 237, 178],⟨areaIndex (3,5,8),true,(8367/31250)⟩⟩,
   .regular ⟨.polynomial 19,[253, 229, 232, 4, 15, 230, 217],⟨areaIndex (3,7,8),true,(119571/1000000)⟩⟩, .regular ⟨.polynomial 20,[251, 230, 10, 5, 23, 231, 218],⟨areaIndex (4,7,8),true,(1558/15625)⟩⟩,
   .regular ⟨.polynomial 21,[3, 258, 248],⟨areaIndex (0,1,9),true,(381431/1000000)⟩⟩, .regular ⟨.polynomial 22,[263, 260, 2],⟨areaIndex (0,3,7),true,(305571/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(305571/1000000)⟩, ⟨areaIndex (0,1,9),true,(381431/1000000)⟩, ⟨areaIndex (4,7,8),true,(1558/15625)⟩,
   ⟨areaIndex (3,7,8),true,(119571/1000000)⟩, ⟨areaIndex (3,5,8),true,(8367/31250)⟩, ⟨areaIndex (0,1,7),true,(195431/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(19983/200000)⟩, ⟨areaIndex (3,5,7),true,(337283/1000000)⟩, ⟨areaIndex (1,7,8),true,(114591/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(51019/250000)⟩, ⟨areaIndex (5,7,9),true,(186927/1000000)⟩, ⟨areaIndex (3,7,9),true,(94411/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 26,[15, 256, 247],⟨areaIndex (1,2,3),true,(159507/500000)⟩⟩, .regular ⟨.polynomial 46,[257, 251, 12],⟨areaIndex (1,3,9),true,(280411/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[249, 8, 5],⟨areaIndex (2,3,8),true,(156243/500000)⟩⟩, .regular ⟨.polynomial 47,[245, 9, 237],⟨areaIndex (2,5,7),true,(57183/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(159507/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[235, 255, 265, 10, 28, 3],⟨areaIndex (3,7,9),true,(5901/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[235, 253, 6, 22, 20, 190],⟨areaIndex (2,5,7),false,(447003/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[236, 4, 271, 16, 269, 24, 244],⟨areaIndex (4,5,8),true,(58281/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[190, 242, 269, 44, 31, 244, 2],⟨areaIndex (3,8,9),true,(70059/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[190, 11, 17, 262, 279, 271, 31],⟨areaIndex (0,5,8),true,(129467/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[194, 17, 6, 257, 37, 24],⟨areaIndex (0,2,7),true,(241411/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[195, 18, 7, 258, 10, 6],⟨areaIndex (1,2,7),true,(133273/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(133273/1000000)⟩, ⟨areaIndex (0,2,7),true,(241411/1000000)⟩, ⟨areaIndex (0,5,8),true,(129467/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(70059/500000)⟩, ⟨areaIndex (4,5,8),true,(58281/500000)⟩, ⟨areaIndex (2,5,7),false,(447003/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(5901/62500)⟩, ⟨areaIndex (1,2,5),true,(159507/500000)⟩, ⟨areaIndex (2,5,7),true,(57183/200000)⟩,
   ⟨areaIndex (2,3,8),true,(156243/500000)⟩, ⟨areaIndex (1,3,9),true,(280411/1000000)⟩, ⟨areaIndex (1,2,3),true,(159507/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[196, 19, 8, 259, 258, 253],⟨areaIndex (2,7,9),true,(25119/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[197, 17, 255, 10, 8, 270],⟨areaIndex (1,5,8),true,(86341/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 248, 20, 256, 255, 24],⟨areaIndex (5,8,9),true,(91639/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[233, 25, 2, 11, 287, 285, 16],⟨areaIndex (0,1,7),true,(195433/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[191, 249, 3, 22, 257, 1],⟨areaIndex (5,7,9),true,(37393/200000)⟩⟩, .regular ⟨.polynomial 0,[278, 23],⟨areaIndex (0,2,3),true,(139953/200000)⟩⟩,
   .regular ⟨.polynomial 31,[20, 251],⟨areaIndex (1,4,9),true,(349781/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 279, 269],⟨areaIndex (0,1,9),true,(381433/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 280, 7],⟨areaIndex (0,2,9),true,(434887/1000000)⟩⟩, .regular ⟨.polynomial 32,[285, 280, 12],⟨areaIndex (0,3,9),true,(163059/500000)⟩⟩,
   .regular ⟨.polynomial 33,[12, 283, 256],⟨areaIndex (0,5,7),true,(315467/1000000)⟩⟩, .regular ⟨.polynomial 34,[13, 282, 8],⟨areaIndex (0,5,9),true,(81149/200000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(81149/200000)⟩, ⟨areaIndex (0,5,7),true,(315467/1000000)⟩, ⟨areaIndex (0,3,9),true,(163059/500000)⟩,
   ⟨areaIndex (0,2,9),true,(434887/1000000)⟩, ⟨areaIndex (0,1,9),true,(381433/1000000)⟩, ⟨areaIndex (1,4,9),true,(349781/500000)⟩,
   ⟨areaIndex (0,2,3),true,(139953/200000)⟩, ⟨areaIndex (5,7,9),true,(37393/200000)⟩, ⟨areaIndex (0,1,7),true,(195433/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(91639/500000)⟩, ⟨areaIndex (1,5,8),true,(86341/500000)⟩, ⟨areaIndex (2,7,9),true,(25119/250000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 35,[12, 280, 271],⟨areaIndex (1,2,3),true,(319273/1000000)⟩⟩, .regular ⟨.polynomial 48,[281, 275, 19],⟨areaIndex (1,3,9),true,(8763/31250)⟩⟩,
   .regular ⟨.polynomial 36,[12, 34, 260],⟨areaIndex (1,5,7),true,(380273/1000000)⟩⟩, .regular ⟨.polynomial 37,[271, 269, 19],⟨areaIndex (2,4,5),true,(151281/500000)⟩⟩,
   .regular ⟨.polynomial 7,[10, 24, 42, 275, 212],⟨areaIndex (0,2,7),true,(30187/125000)⟩⟩, .regular ⟨.polynomial 8,[4, 25, 24, 276, 213],⟨areaIndex (1,2,7),true,(26671/200000)⟩⟩,
   .regular ⟨.polynomial 38,[300, 271, 6, 25, 251],⟨areaIndex (0,2,5),true,(40871/200000)⟩⟩, .regular ⟨.polynomial 10,[3, 267, 272, 268, 215],⟨areaIndex (4,5,9),true,(118369/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[274, 15, 273, 266, 25],⟨areaIndex (5,8,9),true,(91643/500000)⟩⟩, .regular ⟨.polynomial 40,[11, 283, 293, 7, 263],⟨areaIndex (3,7,9),true,(3777/40000)⟩⟩,
   .regular ⟨.polynomial 14,[275, 267, 21, 1, 209],⟨areaIndex (5,7,9),true,(186967/1000000)⟩⟩, .regular ⟨.polynomial 41,[8, 294, 269, 15, 21, 295, 259],⟨areaIndex (1,7,8),true,(2871/25000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(2871/25000)⟩, ⟨areaIndex (5,7,9),true,(186967/1000000)⟩, ⟨areaIndex (3,7,9),true,(3777/40000)⟩,
   ⟨areaIndex (5,8,9),true,(91643/500000)⟩, ⟨areaIndex (4,5,9),true,(118369/1000000)⟩, ⟨areaIndex (0,2,5),true,(40871/200000)⟩,
   ⟨areaIndex (1,2,7),true,(26671/200000)⟩, ⟨areaIndex (0,2,7),true,(30187/125000)⟩, ⟨areaIndex (2,4,5),true,(151281/500000)⟩,
   ⟨areaIndex (1,5,7),true,(380273/1000000)⟩, ⟨areaIndex (1,3,9),true,(8763/31250)⟩, ⟨areaIndex (1,2,3),true,(319273/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 42,[284, 296, 32, 14, 283, 12, 263],⟨areaIndex (3,5,7),true,(8437/25000)⟩⟩, .regular ⟨.polynomial 43,[33, 296, 271, 16, 279, 297, 261],⟨areaIndex (2,7,8),true,(5001/50000)⟩⟩,
   .regular ⟨.polynomial 44,[288, 7, 298, 33, 18, 34, 256],⟨areaIndex (0,1,7),true,(2449/12500)⟩⟩, .regular ⟨.polynomial 18,[21, 273, 286, 29, 39, 281, 222],⟨areaIndex (3,5,8),true,(267839/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[297, 273, 276, 4, 14, 274, 261],⟨areaIndex (3,7,8),true,(29903/250000)⟩⟩, .regular ⟨.polynomial 20,[295, 274, 9, 5, 22, 275, 262],⟨areaIndex (4,7,8),true,(24939/250000)⟩⟩,
   .regular ⟨.polynomial 21,[3, 302, 292],⟨areaIndex (0,1,9),true,(2387/6250)⟩⟩, .regular ⟨.polynomial 22,[307, 304, 2],⟨areaIndex (0,3,7),true,(76403/250000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 300, 291],⟨areaIndex (1,2,3),true,(63871/200000)⟩⟩, .regular ⟨.polynomial 46,[301, 295, 11],⟨areaIndex (1,3,9),true,(11217/40000)⟩⟩,
   .regular ⟨.polynomial 27,[293, 8, 5],⟨areaIndex (2,3,8),true,(39079/125000)⟩⟩, .regular ⟨.polynomial 47,[289, 9, 281],⟨areaIndex (2,5,7),true,(14301/50000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(14301/50000)⟩, ⟨areaIndex (2,3,8),true,(39079/125000)⟩, ⟨areaIndex (1,3,9),true,(11217/40000)⟩,
   ⟨areaIndex (1,2,3),true,(63871/200000)⟩, ⟨areaIndex (0,3,7),true,(76403/250000)⟩, ⟨areaIndex (0,1,9),true,(2387/6250)⟩,
   ⟨areaIndex (4,7,8),true,(24939/250000)⟩, ⟨areaIndex (3,7,8),true,(29903/250000)⟩, ⟨areaIndex (3,5,8),true,(267839/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(2449/12500)⟩, ⟨areaIndex (2,7,8),true,(5001/50000)⟩, ⟨areaIndex (3,5,7),true,(8437/25000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(63871/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,9, true⟩,[279, 299, 309, 10, 27, 3],⟨areaIndex (3,7,9),true,(47213/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[279, 297, 6, 21, 19, 234],⟨areaIndex (2,5,7),false,(111727/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[233, 285, 312, 41, 29, 287, 1],⟨areaIndex (3,8,9),true,(70067/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[233, 10, 16, 305, 322, 314, 29],⟨areaIndex (0,5,8),true,(129469/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[237, 16, 5, 300, 35, 22],⟨areaIndex (0,2,7),true,(120811/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[238, 17, 6, 301, 9, 5],⟨areaIndex (1,2,7),true,(133453/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[239, 18, 7, 302, 301, 296],⟨areaIndex (2,7,9),true,(100487/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[240, 16, 298, 9, 7, 313],⟨areaIndex (1,5,8),true,(10801/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 291, 19, 299, 298, 22],⟨areaIndex (5,8,9),true,(91663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[233, 291, 2, 20, 299, 0],⟨areaIndex (5,7,9),true,(9349/50000)⟩⟩, .regular ⟨.polynomial 0,[320, 21],⟨areaIndex (0,2,3),true,(69987/100000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,2,3),true,(69987/100000)⟩, ⟨areaIndex (5,7,9),true,(9349/50000)⟩, ⟨areaIndex (5,8,9),true,(91663/500000)⟩,
   ⟨areaIndex (1,5,8),true,(10801/62500)⟩, ⟨areaIndex (2,7,9),true,(100487/1000000)⟩, ⟨areaIndex (1,2,7),true,(133453/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(120811/500000)⟩, ⟨areaIndex (0,5,8),true,(129469/1000000)⟩, ⟨areaIndex (3,8,9),true,(70067/500000)⟩,
   ⟨areaIndex (2,5,7),false,(111727/250000)⟩, ⟨areaIndex (3,7,9),true,(47213/500000)⟩, ⟨areaIndex (1,2,5),true,(63871/200000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 31,[18, 293],⟨areaIndex (1,4,9),true,(349803/500000)⟩⟩, .regular ⟨.polynomial 2,[7, 321, 5],⟨areaIndex (0,2,9),true,(435109/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[326, 321, 10],⟨areaIndex (0,3,9),true,(163067/500000)⟩⟩, .regular ⟨.polynomial 33,[10, 324, 297],⟨areaIndex (0,5,7),true,(315469/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[11, 323, 6],⟨areaIndex (0,5,9),true,(81159/200000)⟩⟩, .regular ⟨.polynomial 35,[10, 321, 312],⟨areaIndex (1,2,3),true,(319453/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[322, 316, 16],⟨areaIndex (1,3,9),true,(140213/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 31, 301],⟨areaIndex (1,5,7),true,(23791/62500)⟩⟩,
   .regular ⟨.polynomial 7,[8, 20, 37, 315, 252],⟨areaIndex (0,2,7),true,(48331/200000)⟩⟩, .regular ⟨.polynomial 8,[3, 21, 20, 316, 253],⟨areaIndex (1,2,7),true,(133483/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[340, 311, 5, 21, 291],⟨areaIndex (0,2,5),true,(102259/500000)⟩⟩, .regular ⟨.polynomial 39,[313, 12, 312, 305, 20],⟨areaIndex (5,8,9),true,(5729/31250)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(5729/31250)⟩, ⟨areaIndex (0,2,5),true,(102259/500000)⟩, ⟨areaIndex (1,2,7),true,(133483/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(48331/200000)⟩, ⟨areaIndex (1,5,7),true,(23791/62500)⟩, ⟨areaIndex (1,3,9),true,(140213/500000)⟩,
   ⟨areaIndex (1,2,3),true,(319453/1000000)⟩, ⟨areaIndex (0,5,9),true,(81159/200000)⟩, ⟨areaIndex (0,5,7),true,(315469/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(163067/500000)⟩, ⟨areaIndex (0,2,9),true,(435109/1000000)⟩, ⟨areaIndex (1,4,9),true,(349803/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 40,[9, 322, 332, 5, 302],⟨areaIndex (3,7,9),true,(94429/1000000)⟩⟩, .regular ⟨.polynomial 14,[314, 306, 17, 1, 248],⟨areaIndex (5,7,9),true,(186981/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[6, 333, 308, 31, 17, 334, 298],⟨areaIndex (1,7,8),true,(28741/250000)⟩⟩, .regular ⟨.polynomial 42,[323, 335, 27, 12, 322, 10, 302],⟨areaIndex (3,5,7),true,(337553/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[28, 335, 310, 14, 318, 336, 300],⟨areaIndex (2,7,8),true,(5003/50000)⟩⟩, .regular ⟨.polynomial 44,[327, 6, 337, 28, 34, 29, 295],⟨areaIndex (0,1,7),true,(196201/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[18, 312, 325, 25, 34, 320, 261],⟨areaIndex (3,5,8),true,(133937/500000)⟩⟩, .regular ⟨.polynomial 19,[336, 312, 315, 4, 12, 313, 300],⟨areaIndex (3,7,8),true,(119631/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[334, 313, 48, 5, 19, 314, 301],⟨areaIndex (4,7,8),true,(3991/40000)⟩⟩, .regular ⟨.polynomial 21,[3, 341, 331],⟨areaIndex (0,1,9),true,(382201/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[346, 343, 2],⟨areaIndex (0,3,7),true,(305631/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 339, 330],⟨areaIndex (1,2,3),true,(319483/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(319483/1000000)⟩, ⟨areaIndex (0,3,7),true,(305631/1000000)⟩, ⟨areaIndex (0,1,9),true,(382201/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(3991/40000)⟩, ⟨areaIndex (3,7,8),true,(119631/1000000)⟩, ⟨areaIndex (3,5,8),true,(133937/500000)⟩,
   ⟨areaIndex (0,1,7),true,(196201/1000000)⟩, ⟨areaIndex (2,7,8),true,(5003/50000)⟩, ⟨areaIndex (3,5,7),true,(337553/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(28741/250000)⟩, ⟨areaIndex (5,7,9),true,(186981/1000000)⟩, ⟨areaIndex (3,7,9),true,(94429/1000000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 46,[340, 334, 11],⟨areaIndex (1,3,9),true,(280429/1000000)⟩⟩, .regular ⟨.polynomial 27,[332, 8, 5],⟨areaIndex (2,3,8),true,(312691/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[328, 9, 320],⟨areaIndex (2,5,7),true,(14303/50000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(319483/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[317, 335, 5, 19, 17, 272],⟨areaIndex (2,5,7),false,(446869/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[271, 323, 350, 36, 26, 325, 16],⟨areaIndex (3,8,9),true,(70069/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[271, 9, 15, 343, 360, 352, 26],⟨areaIndex (0,5,8),true,(12947/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[275, 15, 4, 338, 31, 20],⟨areaIndex (0,2,7),true,(241703/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[276, 16, 5, 339, 8, 4],⟨areaIndex (1,2,7),true,(1669/12500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[277, 17, 6, 340, 339, 334],⟨areaIndex (2,7,9),true,(100491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[278, 15, 336, 8, 6, 351],⟨areaIndex (1,5,8),true,(86433/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 329, 18, 337, 336, 21],⟨areaIndex (5,8,9),true,(36669/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(36669/200000)⟩, ⟨areaIndex (1,5,8),true,(86433/500000)⟩, ⟨areaIndex (2,7,9),true,(100491/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(1669/12500)⟩, ⟨areaIndex (0,2,7),true,(241703/1000000)⟩, ⟨areaIndex (0,5,8),true,(12947/100000)⟩,
   ⟨areaIndex (3,8,9),true,(70069/500000)⟩, ⟨areaIndex (2,5,7),false,(446869/1000000)⟩, ⟨areaIndex (1,2,5),true,(319483/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(14303/50000)⟩, ⟨areaIndex (2,3,8),true,(312691/1000000)⟩, ⟨areaIndex (1,3,9),true,(280429/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[271, 329, 2, 19, 337, 0],⟨areaIndex (5,7,9),true,(93493/500000)⟩⟩, .regular ⟨.polynomial 0,[358, 20],⟨areaIndex (0,2,3),true,(69991/100000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 358, 4],⟨areaIndex (0,2,9),true,(217597/500000)⟩⟩, .regular ⟨.polynomial 32,[363, 358, 9],⟨areaIndex (0,3,9),true,(163069/500000)⟩⟩,
   .regular ⟨.polynomial 34,[9, 359, 4],⟨areaIndex (0,5,9),true,(81163/200000)⟩⟩, .regular ⟨.polynomial 35,[8, 357, 348],⟨areaIndex (1,2,3),true,(1997/6250)⟩⟩,
   .regular ⟨.polynomial 36,[7, 27, 336],⟨areaIndex (1,5,7),true,(38083/100000)⟩⟩, .regular ⟨.polynomial 7,[5, 16, 32, 350, 287],⟨areaIndex (0,2,7),true,(60429/250000)⟩⟩,
   .regular ⟨.polynomial 8,[2, 17, 16, 351, 288],⟨areaIndex (1,2,7),true,(33383/250000)⟩⟩, .regular ⟨.polynomial 38,[375, 346, 4, 17, 326],⟨areaIndex (0,2,5),true,(204579/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[6, 356, 366, 21, 336],⟨areaIndex (3,7,9),true,(9443/100000)⟩⟩, .regular ⟨.polynomial 41,[4, 366, 341, 25, 12, 367, 331],⟨areaIndex (1,7,8),true,(57513/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(57513/500000)⟩, ⟨areaIndex (3,7,9),true,(9443/100000)⟩, ⟨areaIndex (0,2,5),true,(204579/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(33383/250000)⟩, ⟨areaIndex (0,2,7),true,(60429/250000)⟩, ⟨areaIndex (1,5,7),true,(38083/100000)⟩,
   ⟨areaIndex (1,2,3),true,(1997/6250)⟩, ⟨areaIndex (0,5,9),true,(81163/200000)⟩, ⟨areaIndex (0,3,9),true,(163069/500000)⟩,
   ⟨areaIndex (0,2,9),true,(217597/500000)⟩, ⟨areaIndex (0,2,3),true,(69991/100000)⟩, ⟨areaIndex (5,7,9),true,(93493/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 42,[356, 368, 21, 8, 355, 7, 335],⟨areaIndex (3,5,7),true,(16879/50000)⟩⟩, .regular ⟨.polynomial 43,[22, 368, 343, 10, 351, 369, 333],⟨areaIndex (2,7,8),true,(4003/40000)⟩⟩,
   .regular ⟨.polynomial 44,[360, 4, 370, 22, 28, 23, 328],⟨areaIndex (0,1,7),true,(196341/1000000)⟩⟩, .regular ⟨.polynomial 18,[13, 345, 358, 20, 28, 353, 294],⟨areaIndex (3,5,8),true,(16743/62500)⟩⟩,
   .regular ⟨.polynomial 19,[369, 345, 348, 4, 27, 346, 333],⟨areaIndex (3,7,8),true,(119641/1000000)⟩⟩, .regular ⟨.polynomial 21,[2, 373, 363],⟨areaIndex (0,1,9),true,(382341/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[378, 375, 1],⟨areaIndex (0,3,7),true,(305641/1000000)⟩⟩, .regular ⟨.polynomial 26,[10, 371, 362],⟨areaIndex (1,2,3),true,(79883/250000)⟩⟩,
   .regular ⟨.polynomial 46,[372, 366, 9],⟨areaIndex (1,3,9),true,(28043/100000)⟩⟩, .regular ⟨.polynomial 27,[364, 7, 4],⟨areaIndex (2,3,8),true,(78179/250000)⟩⟩,
   .regular ⟨.polynomial 47,[360, 8, 352],⟨areaIndex (2,5,7),true,(11443/40000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(79883/250000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(79883/250000)⟩, ⟨areaIndex (2,5,7),true,(11443/40000)⟩, ⟨areaIndex (2,3,8),true,(78179/250000)⟩,
   ⟨areaIndex (1,3,9),true,(28043/100000)⟩, ⟨areaIndex (1,2,3),true,(79883/250000)⟩, ⟨areaIndex (0,3,7),true,(305641/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(382341/1000000)⟩, ⟨areaIndex (3,7,8),true,(119641/1000000)⟩, ⟨areaIndex (3,5,8),true,(16743/62500)⟩,
   ⟨areaIndex (0,1,7),true,(196341/1000000)⟩, ⟨areaIndex (2,7,8),true,(4003/40000)⟩, ⟨areaIndex (3,5,7),true,(16879/50000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[349, 367, 5, 16, 14, 304],⟨areaIndex (2,5,7),false,(446851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[303, 355, 382, 30, 21, 357, 14],⟨areaIndex (3,8,9),true,(7007/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[306, 13, 3, 369, 24, 16],⟨areaIndex (0,2,7),true,(241733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[307, 14, 4, 370, 7, 3],⟨areaIndex (1,2,7),true,(66773/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[308, 15, 5, 371, 370, 365],⟨areaIndex (2,7,9),true,(25123/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[309, 13, 367, 7, 5, 382],⟨areaIndex (1,5,8),true,(34577/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[5, 360, 16, 368, 367, 29],⟨areaIndex (5,8,9),true,(183353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[302, 360, 2, 17, 368, 0],⟨areaIndex (5,7,9),true,(46747/250000)⟩⟩,
   .regular ⟨.polynomial 0,[389, 18],⟨areaIndex (0,2,3),true,(27997/40000)⟩⟩, .regular ⟨.polynomial 2,[6, 389, 4],⟨areaIndex (0,2,9),true,(17409/40000)⟩⟩,
   .regular ⟨.polynomial 32,[394, 389, 8],⟨areaIndex (0,3,9),true,(16307/50000)⟩⟩, .regular ⟨.polynomial 34,[40, 390, 4],⟨areaIndex (0,5,9),true,(405823/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(405823/1000000)⟩, ⟨areaIndex (0,3,9),true,(16307/50000)⟩, ⟨areaIndex (0,2,9),true,(17409/40000)⟩,
   ⟨areaIndex (0,2,3),true,(27997/40000)⟩, ⟨areaIndex (5,7,9),true,(46747/250000)⟩, ⟨areaIndex (5,8,9),true,(183353/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(34577/200000)⟩, ⟨areaIndex (2,7,9),true,(25123/250000)⟩, ⟨areaIndex (1,2,7),true,(66773/500000)⟩,
   ⟨areaIndex (0,2,7),true,(241733/1000000)⟩, ⟨areaIndex (3,8,9),true,(7007/50000)⟩, ⟨areaIndex (2,5,7),false,(446851/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 35,[8, 388, 379],⟨areaIndex (1,2,3),true,(159773/500000)⟩⟩, .regular ⟨.polynomial 36,[7, 25, 367],⟨areaIndex (1,5,7),true,(380911/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 15, 28, 381, 318],⟨areaIndex (0,2,7),true,(120869/500000)⟩⟩, .regular ⟨.polynomial 8,[2, 16, 15, 382, 319],⟨areaIndex (1,2,7),true,(2671/20000)⟩⟩,
   .regular ⟨.polynomial 38,[406, 377, 4, 16, 357],⟨areaIndex (0,2,5),true,(204603/1000000)⟩⟩, .regular ⟨.polynomial 41,[3, 396, 371, 23, 11, 397, 361],⟨areaIndex (1,7,8),true,(23011/200000)⟩⟩,
   .regular ⟨.polynomial 42,[386, 398, 19, 7, 385, 6, 365],⟨areaIndex (3,5,7),true,(337591/1000000)⟩⟩, .regular ⟨.polynomial 43,[20, 398, 373, 9, 381, 399, 363],⟨areaIndex (2,7,8),true,(100081/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[397, 373, 376, 2, 23, 374, 361],⟨areaIndex (3,7,8),true,(23929/200000)⟩⟩, .regular ⟨.polynomial 22,[405, 402, 0],⟨areaIndex (0,3,7),true,(61129/200000)⟩⟩,
   .regular ⟨.polynomial 26,[6, 398, 389],⟨areaIndex (1,2,3),true,(6391/20000)⟩⟩, .regular ⟨.polynomial 47,[385, 3, 377],⟨areaIndex (2,5,7),true,(286081/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(286081/1000000)⟩, ⟨areaIndex (1,2,3),true,(6391/20000)⟩, ⟨areaIndex (0,3,7),true,(61129/200000)⟩,
   ⟨areaIndex (3,7,8),true,(23929/200000)⟩, ⟨areaIndex (2,7,8),true,(100081/1000000)⟩, ⟨areaIndex (3,5,7),true,(337591/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(23011/200000)⟩, ⟨areaIndex (0,2,5),true,(204603/1000000)⟩, ⟨areaIndex (1,2,7),true,(2671/20000)⟩,
   ⟨areaIndex (0,2,7),true,(120869/500000)⟩, ⟨areaIndex (1,5,7),true,(380911/1000000)⟩, ⟨areaIndex (1,2,3),true,(159773/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 29,[1],⟨areaIndex (1,2,5),true,(6391/20000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[374, 392, 3, 10, 8, 329],⟨areaIndex (2,5,7),false,(111711/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[330, 7, 2, 393, 17, 9],⟨areaIndex (0,2,7),true,(48349/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[331, 8, 3, 394, 393, 388],⟨areaIndex (2,7,9),true,(100493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[2, 382, 8, 390, 389, 20],⟨areaIndex (5,8,9),true,(45839/250000)⟩⟩, .regular ⟨.polynomial 0,[410, 9],⟨areaIndex (0,2,3),true,(699931/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 410, 2],⟨areaIndex (0,2,9),true,(217619/500000)⟩⟩, .regular ⟨.polynomial 34,[60, 410, 2],⟨areaIndex (0,5,9),true,(202913/500000)⟩⟩,
   .regular ⟨.polynomial 38,[422, 393, 0, 7, 373],⟨areaIndex (0,2,5),true,(51153/250000)⟩⟩, .regular ⟨.polynomial 42,[401, 413, 9, 22, 400, 1, 380],⟨areaIndex (3,5,7),true,(67519/200000)⟩⟩,
   .regular ⟨.polynomial 43,[10, 413, 388, 3, 396, 414, 378],⟨areaIndex (2,7,8),true,(100083/1000000)⟩⟩, .regular ⟨.polynomial 47,[397, 0, 389],⟨areaIndex (2,5,7),true,(286083/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(286083/1000000)⟩, ⟨areaIndex (2,7,8),true,(100083/1000000)⟩, ⟨areaIndex (3,5,7),true,(67519/200000)⟩,
   ⟨areaIndex (0,2,5),true,(51153/250000)⟩, ⟨areaIndex (0,5,9),true,(202913/500000)⟩, ⟨areaIndex (0,2,9),true,(217619/500000)⟩,
   ⟨areaIndex (0,2,3),true,(699931/1000000)⟩, ⟨areaIndex (5,8,9),true,(45839/250000)⟩, ⟨areaIndex (2,7,9),true,(100493/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(48349/200000)⟩, ⟨areaIndex (2,5,7),false,(111711/250000)⟩, ⟨areaIndex (1,2,5),true,(6391/20000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[340, 2, 0, 403, 6, 3],⟨areaIndex (0,2,7),true,(967/4000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(967/4000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(967/4000)⟩, ⟨areaIndex (0,3,5),false,(378341/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩]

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
  have hb30 := replay_sound hs hx hr hb29 steps29_checked
  have hb31 := replay_sound hs hx hr hb30 steps30_checked
  have hb32 := replay_sound hs hx hr hb31 steps31_checked
  have hsub : exported.all (state31.contains) = true := by decide +kernel
  intro e he
  exact hb32 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage2
