module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay


/-! The scalar stage CS_HA/rmmmpmpmm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((106947/500000),(489/800)), ((3697/31250),(49997/125000)), ((232983/500000),(186843/250000)), ((718967/1000000),(907/1000)), ((17861/100000),(332981/500000)), ((784251/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((506281/1000000),(99751/125000)), ((43163/200000),(253889/500000)), ((28933/125000),(146249/250000)), ((168423/500000),(691619/1000000)), ((442391/500000),(1)), ((343299/1000000),(118113/200000))]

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
  [⟨areaIndex (4,5,9),false,(31837892239/62500000000)⟩, ⟨areaIndex (2,8,9),false,(126959183669/250000000000)⟩, ⟨areaIndex (2,5,9),false,(80921721079/100000000000)⟩,
   ⟨areaIndex (2,3,9),false,(150517749917/500000000000)⟩, ⟨areaIndex (2,3,5),false,(478332581/500000000)⟩, ⟨areaIndex (1,5,9),false,(5947263761/6250000000)⟩,
   ⟨areaIndex (1,4,9),false,(430496505253/500000000000)⟩, ⟨areaIndex (1,2,9),false,(18575277171/50000000000)⟩, ⟨areaIndex (0,5,9),false,(393053/500000)⟩,
   ⟨areaIndex (0,3,9),false,(563701/1000000)⟩, ⟨areaIndex (0,3,5),false,(393053/500000)⟩, ⟨areaIndex (0,2,9),false,(60161149329/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(36497944473/50000000000)⟩, ⟨areaIndex (0,2,3),false,(832285269/1000000000)⟩, ⟨areaIndex (0,1,9),false,(3805018011/6250000000)⟩,
   ⟨areaIndex (0,1,5),false,(19651470841/62500000000)⟩, ⟨areaIndex (0,1,3),false,(364771451/500000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(64201/500000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(63655784459/500000000000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(45966222897/62500000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(82799520403/500000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(23691842713/31250000000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩,
   ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(173001/1000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩,
   ⟨areaIndex (0,1,7),true,(54258865099/500000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(32800772891/250000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (31837892239/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (126959183669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (80921721079/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (150517749917/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (478332581/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (5947263761/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (430496505253/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (18575277171/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (393053/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (563701/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (393053/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (60161149329/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (36497944473/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (832285269/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (3805018011/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,5) true false
      [((1),[1, 5]), ((-1),[0, 1])] (19651470841/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (364771451/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,5,9) true true
      [((1),[13]), ((1),[5, 12]), ((-1),[5]), ((-1),[3, 12])] (64201/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (3,4,7) true true
      [((-1),[4, 9]), ((1),[3, 4]), ((1),[9]), ((1),[8]), ((-1),[]), ((-1),[3, 8])] (63655784459/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (45966222897/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (82799520403/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (23691842713/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,5) true true
      [((-1),[5]), ((1),[0])] (173001/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (54258865099/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (32800772891/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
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

def relation3 : Relation := .fan (2,3,4) 7

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .fan (2,3,5) 7

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨0,2,3,8,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨1,0,2,3,5⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨2,1,3,5,7⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,5,7,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,3,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨8,2,5,7,9⟩

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .plucker ⟨9,1,2,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,2,5,7,8⟩

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 0 1 2 5 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 0 8 2 3 5 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 0 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 8 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 5 8 0 2 3 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 1 3 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 7 8 1 4 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (0,1,7,9)

def clause23 : Clause := [(relation23.index facts false).getD []]

def relation24 : Relation := .affine (0,3,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,3,8,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,5,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (0,5,8,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,3,7)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (2,3,7,8)

def clause29 : Clause := [(relation29.index facts false).getD []]

def terms30 : SignedPoly := [((1),[(0,5,7),(2,5,7)]), ((1023/1000),[(0,5,7)]), ((1023/1000),[(0,2,5)])]

def clause30 : Clause := [(terms30.index facts).getD []]

theorem clause30_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause30).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms30 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 0) (c := 1) (d := 2) (e := 7) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms30,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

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

def terms33 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((1),[(4,7,8)]), ((1),[(7,8,9)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 1 9 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,3,9) 8

def clause34 : Clause := [(relation34.index facts false).getD []]

def relation35 : Relation := .fan (0,5,7) 8

def clause35 : Clause := [(relation35.index facts false).getD []]

def relation36 : Relation := .fan (0,5,9) 8

def clause36 : Clause := [(relation36.index facts false).getD []]

def relation37 : Relation := .fan (1,2,3) 7

def clause37 : Clause := [(relation37.index facts true).getD []]

def relation38 : Relation := .fan (1,5,7) 8

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,4,5) 8

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .six 0 9 1 5 7 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .six 0 9 2 5 7 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .six 2 5 0 1 7 9

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .affine (2,5,7,8)

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨1,0,4,5,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46]

theorem clauses_hold (S : Setting a h b c e f X) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨clause0_holds S hs,
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 47],⟨areaIndex (2,7,8),false,(58109/250000)⟩⟩, .regular ⟨.polynomial 1,[58, 47, 37],⟨areaIndex (0,1,9),true,(294517/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[13, 48, 27],⟨areaIndex (0,2,7),false,(103903/250000)⟩⟩, .regular ⟨.polynomial 3,[37, 34, 25],⟨areaIndex (2,3,4),true,(313311/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[8, 38, 33],⟨areaIndex (3,5,7),false,(292333/500000)⟩⟩, .regular ⟨.polynomial 5,[65, 59, 63, 61, 21],⟨areaIndex (0,2,5),true,(55261/500000)⟩⟩,
   .regular ⟨.polynomial 6,[62, 51, 61, 58, 15],⟨areaIndex (0,2,8),true,(80263/500000)⟩⟩, .regular ⟨.polynomial 7,[67, 50, 65, 51, 23],⟨areaIndex (1,2,5),true,(132211/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 37, 2, 42, 12],⟨areaIndex (0,2,7),true,(10657/50000)⟩⟩, .regular ⟨.polynomial 8,[6, 13, 3, 43, 65],⟨areaIndex (2,5,7),false,(558103/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[54, 39, 2, 44, 14],⟨areaIndex (1,2,7),true,(94219/1000000)⟩⟩, .regular ⟨.polynomial 10,[45, 38, 44, 40, 15],⟨areaIndex (2,7,9),true,(94587/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(94587/1000000)⟩, ⟨areaIndex (1,2,7),true,(94219/1000000)⟩, ⟨areaIndex (2,5,7),false,(558103/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(10657/50000)⟩, ⟨areaIndex (1,2,5),true,(132211/1000000)⟩, ⟨areaIndex (0,2,8),true,(80263/500000)⟩,
   ⟨areaIndex (0,2,5),true,(55261/500000)⟩, ⟨areaIndex (3,5,7),false,(292333/500000)⟩, ⟨areaIndex (2,3,4),true,(313311/1000000)⟩,
   ⟨areaIndex (0,2,7),false,(103903/250000)⟩, ⟨areaIndex (0,1,9),true,(294517/1000000)⟩, ⟨areaIndex (2,7,8),false,(58109/250000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 11,[44, 32, 39, 35, 16],⟨areaIndex (4,5,9),true,(6557/62500)⟩⟩, .regular ⟨.polynomial 12,[6, 31, 60, 41, 12],⟨areaIndex (0,5,8),true,(50719/500000)⟩⟩,
   .regular ⟨.polynomial 13,[42, 31, 38, 32, 13],⟨areaIndex (5,8,9),true,(3721/25000)⟩⟩, .regular ⟨.polynomial 14,[53, 42, 22, 15, 20],⟨areaIndex (2,4,9),true,(38409/125000)⟩⟩,
   .regular ⟨.polynomial 15,[43, 33, 4, 1, 17],⟨areaIndex (5,7,9),true,(77407/500000)⟩⟩, .regular ⟨.polynomial 16,[46, 15, 0, 77, 5, 75, 19],⟨areaIndex (0,1,7),true,(26041/200000)⟩⟩,
   .regular ⟨.polynomial 17,[53, 65, 47, 70, 52, 4, 13],⟨areaIndex (0,2,8),true,(71/400)⟩⟩, .regular ⟨.polynomial 18,[54, 65, 48, 70, 53, 67, 30],⟨areaIndex (3,5,7),true,(286207/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[72, 4, 65, 16, 71, 50, 32],⟨areaIndex (3,8,9),true,(11461/100000)⟩⟩, .regular ⟨.polynomial 20,[77, 39, 55, 7, 74, 49, 18],⟨areaIndex (3,5,8),true,(240423/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[65, 39, 42, 59, 63, 40, 27],⟨areaIndex (3,7,8),true,(113913/1000000)⟩⟩, .regular ⟨.polynomial 22,[63, 40, 10, 60, 61, 41, 28],⟨areaIndex (4,7,8),true,(18853/200000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(18853/200000)⟩, ⟨areaIndex (3,7,8),true,(113913/1000000)⟩, ⟨areaIndex (3,5,8),true,(240423/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(11461/100000)⟩, ⟨areaIndex (3,5,7),true,(286207/1000000)⟩, ⟨areaIndex (0,2,8),true,(71/400)⟩,
   ⟨areaIndex (0,1,7),true,(26041/200000)⟩, ⟨areaIndex (5,7,9),true,(77407/500000)⟩, ⟨areaIndex (2,4,9),true,(38409/125000)⟩,
   ⟨areaIndex (5,8,9),true,(3721/25000)⟩, ⟨areaIndex (0,5,8),true,(50719/500000)⟩, ⟨areaIndex (4,5,9),true,(6557/62500)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 23,[6, 70, 60],⟨areaIndex (0,1,9),true,(63241/200000)⟩⟩, .regular ⟨.polynomial 24,[77, 72, 2],⟨areaIndex (0,3,7),true,(299913/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[78, 71, 5],⟨areaIndex (0,3,9),true,(30061/100000)⟩⟩, .regular ⟨.polynomial 26,[13, 74, 45],⟨areaIndex (0,5,7),true,(143719/500000)⟩⟩,
   .regular ⟨.polynomial 27,[14, 73, 13],⟨areaIndex (0,5,9),true,(171639/500000)⟩⟩, .regular ⟨.polynomial 28,[18, 71, 63],⟨areaIndex (1,2,3),true,(280219/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[64, 56, 7],⟨areaIndex (2,3,8),true,(299913/1000000)⟩⟩, .support 30 ⟨areaIndex (0,5,7), areaIndex (2,5,7), areaIndex (0,2,5), (1023/1000)⟩ [3, 21] ⟨areaIndex (0,2,5),true,(2041/15625)⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(280219/1000000)⟩⟩, .regular ⟨.polynomial 32,[56],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,0,2, true⟩,[48, 70, 80, 16, 94, 45],⟨areaIndex (0,2,7),false,(403603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,0,5, false⟩,[49, 71, 81, 17, 50, 43],⟨areaIndex (0,5,7),false,(37123/62500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (0,5,7),false,(37123/62500)⟩, ⟨areaIndex (0,2,7),false,(403603/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(280219/1000000)⟩, ⟨areaIndex (0,2,5),true,(2041/15625)⟩, ⟨areaIndex (2,3,8),true,(299913/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(280219/1000000)⟩, ⟨areaIndex (0,5,9),true,(171639/500000)⟩, ⟨areaIndex (0,5,7),true,(143719/500000)⟩,
   ⟨areaIndex (0,3,9),true,(30061/100000)⟩, ⟨areaIndex (0,3,7),true,(299913/1000000)⟩, ⟨areaIndex (0,1,9),true,(63241/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[50, 72, 82, 18, 95, 42],⟨areaIndex (1,4,7),false,(577903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[50, 71, 11, 28, 5, 3],⟨areaIndex (2,5,7),false,(464219/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[51, 7, 90, 19, 88, 70, 61],⟨areaIndex (4,5,8),true,(113783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,3,9, true⟩,[51, 69, 88, 20, 12, 72, 60],⟨areaIndex (3,8,9),true,(2389/20000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,9), 7,5,9, true⟩,[51, 28, 86, 31, 11, 67],⟨areaIndex (5,7,9),true,(40313/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,3), 8,2,9, true⟩,[50, 1, 86, 93, 52, 44],⟨areaIndex (2,8,9),false,(14149/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[6, 60, 89, 28, 15, 62, 61],⟨areaIndex (3,8,9),true,(131049/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[6, 19, 80, 82, 101, 93, 15],⟨areaIndex (0,5,8),true,(12429/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[10, 24, 73, 78, 100, 12],⟨areaIndex (0,2,7),true,(226873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[11, 25, 74, 79, 15, 12],⟨areaIndex (1,2,7),true,(114929/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[12, 26, 75, 80, 79, 73],⟨areaIndex (2,7,9),true,(99767/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[13, 27, 76, 81, 13],⟨areaIndex (3,5,7),false,(107/200)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(107/200)⟩, ⟨areaIndex (2,7,9),true,(99767/1000000)⟩, ⟨areaIndex (1,2,7),true,(114929/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(226873/1000000)⟩, ⟨areaIndex (0,5,8),true,(12429/100000)⟩, ⟨areaIndex (3,8,9),true,(131049/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(14149/31250)⟩, ⟨areaIndex (5,7,9),true,(40313/250000)⟩, ⟨areaIndex (3,8,9),true,(2389/20000)⟩,
   ⟨areaIndex (4,5,8),true,(113783/1000000)⟩, ⟨areaIndex (2,5,7),false,(464219/1000000)⟩, ⟨areaIndex (1,4,7),false,(577903/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[14, 26, 76, 17, 15, 91],⟨areaIndex (1,5,8),true,(30403/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[11, 67, 75, 77, 76, 8],⟨areaIndex (5,8,9),true,(85669/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[52, 9, 3, 79, 110, 108, 25],⟨areaIndex (0,1,7),true,(42489/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[9, 68, 4, 77, 78, 1],⟨areaIndex (5,7,9),true,(180303/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[28, 69],⟨areaIndex (1,4,9),true,(138823/200000)⟩⟩, .regular ⟨.polynomial 1,[2, 99, 89],⟨areaIndex (0,1,9),true,(88989/250000)⟩⟩,
   .regular ⟨.polynomial 2,[9, 100, 7],⟨areaIndex (0,2,9),true,(10491/25000)⟩⟩, .regular ⟨.polynomial 34,[107, 100, 12],⟨areaIndex (0,3,9),true,(317049/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[12, 103, 74],⟨areaIndex (0,5,7),true,(31029/100000)⟩⟩, .regular ⟨.polynomial 36,[13, 102, 7],⟨areaIndex (0,5,9),true,(97157/250000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 100, 92],⟨areaIndex (1,2,3),true,(300929/1000000)⟩⟩, .regular ⟨.polynomial 38,[10, 96, 77],⟨areaIndex (1,5,7),true,(67603/200000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(67603/200000)⟩, ⟨areaIndex (1,2,3),true,(300929/1000000)⟩, ⟨areaIndex (0,5,9),true,(97157/250000)⟩,
   ⟨areaIndex (0,5,7),true,(31029/100000)⟩, ⟨areaIndex (0,3,9),true,(317049/1000000)⟩, ⟨areaIndex (0,2,9),true,(10491/25000)⟩,
   ⟨areaIndex (0,1,9),true,(88989/250000)⟩, ⟨areaIndex (1,4,9),true,(138823/200000)⟩, ⟨areaIndex (5,7,9),true,(180303/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(42489/250000)⟩, ⟨areaIndex (5,8,9),true,(85669/500000)⟩, ⟨areaIndex (1,5,8),true,(30403/200000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[90, 88, 21],⟨areaIndex (2,4,5),true,(299783/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 90, 28, 95, 27],⟨areaIndex (1,2,7),true,(1213/10000)⟩⟩,
   .regular ⟨.polynomial 40,[120, 89, 4, 29, 67],⟨areaIndex (0,2,5),true,(182271/1000000)⟩⟩, .regular ⟨.polynomial 11,[2, 83, 90, 86, 29],⟨areaIndex (4,5,9),true,(113599/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[92, 12, 91, 82, 26],⟨areaIndex (5,8,9),true,(87577/500000)⟩⟩, .regular ⟨.polynomial 15,[92, 82, 18, 0, 23],⟨areaIndex (5,7,9),true,(22643/125000)⟩⟩,
   .regular ⟨.polynomial 17,[101, 113, 95, 118, 100, 22, 18],⟨areaIndex (0,2,8),true,(3959/20000)⟩⟩, .regular ⟨.polynomial 42,[7, 112, 85, 13, 18, 113, 75],⟨areaIndex (1,7,8),true,(25021/250000)⟩⟩,
   .regular ⟨.polynomial 18,[103, 114, 97, 12, 102, 10, 79],⟨areaIndex (3,5,7),true,(320799/1000000)⟩⟩, .regular ⟨.polynomial 43,[98, 114, 87, 14, 97, 115, 77],⟨areaIndex (2,7,8),true,(46827/500000)⟩⟩,
   .regular ⟨.polynomial 44,[106, 7, 116, 37, 16, 99, 72],⟨areaIndex (0,1,7),true,(175877/1000000)⟩⟩, .regular ⟨.polynomial 20,[127, 89, 105, 27, 45, 99, 36],⟨areaIndex (3,5,8),true,(257661/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(257661/1000000)⟩, ⟨areaIndex (0,1,7),true,(175877/1000000)⟩, ⟨areaIndex (2,7,8),true,(46827/500000)⟩,
   ⟨areaIndex (3,5,7),true,(320799/1000000)⟩, ⟨areaIndex (1,7,8),true,(25021/250000)⟩, ⟨areaIndex (0,2,8),true,(3959/20000)⟩,
   ⟨areaIndex (5,7,9),true,(22643/125000)⟩, ⟨areaIndex (5,8,9),true,(87577/500000)⟩, ⟨areaIndex (4,5,9),true,(113599/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(182271/1000000)⟩, ⟨areaIndex (1,2,7),true,(1213/10000)⟩, ⟨areaIndex (2,4,5),true,(299783/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 21,[115, 89, 92, 4, 113, 90, 77],⟨areaIndex (3,7,8),true,(28717/250000)⟩⟩, .regular ⟨.polynomial 22,[113, 90, 9, 5, 20, 91, 78],⟨areaIndex (4,7,8),true,(95971/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[3, 120, 110],⟨areaIndex (0,1,9),true,(361877/1000000)⟩⟩, .regular ⟨.polynomial 24,[127, 122, 2],⟨areaIndex (0,3,7),true,(75217/250000)⟩⟩,
   .regular ⟨.polynomial 28,[14, 118, 110],⟨areaIndex (1,2,3),true,(3073/10000)⟩⟩, .regular ⟨.polynomial 29,[111, 7, 4],⟨areaIndex (2,3,8),true,(150761/500000)⟩⟩,
   .regular ⟨.polynomial 45,[106, 8, 96],⟨areaIndex (2,5,7),true,(139827/500000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(3073/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[93, 114, 4, 35, 17, 46],⟨areaIndex (2,5,7),false,(7147/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[94, 3, 133, 14, 131, 20, 104],⟨areaIndex (4,5,8),true,(58053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[46, 100, 129, 38, 26, 102, 101],⟨areaIndex (3,8,9),true,(133623/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[46, 9, 15, 122, 141, 133, 26],⟨areaIndex (0,5,8),true,(127967/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(127967/1000000)⟩, ⟨areaIndex (3,8,9),true,(133623/1000000)⟩, ⟨areaIndex (4,5,8),true,(58053/500000)⟩,
   ⟨areaIndex (2,5,7),false,(7147/15625)⟩, ⟨areaIndex (1,2,5),true,(3073/10000)⟩, ⟨areaIndex (2,5,7),true,(139827/500000)⟩,
   ⟨areaIndex (2,3,8),true,(150761/500000)⟩, ⟨areaIndex (1,2,3),true,(3073/10000)⟩, ⟨areaIndex (0,3,7),true,(75217/250000)⟩,
   ⟨areaIndex (0,1,9),true,(361877/1000000)⟩, ⟨areaIndex (4,7,8),true,(95971/1000000)⟩, ⟨areaIndex (3,7,8),true,(28717/250000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[50, 15, 5, 118, 140, 21],⟨areaIndex (0,2,7),true,(232669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[51, 16, 6, 119, 8, 5],⟨areaIndex (1,2,7),true,(63129/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[52, 17, 7, 120, 119, 113],⟨areaIndex (2,7,9),true,(49917/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[53, 18, 8, 121, 53],⟨areaIndex (3,5,7),false,(267173/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[54, 16, 116, 10, 8, 131],⟨areaIndex (1,5,8),true,(82517/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 107, 19, 117, 116, 23],⟨areaIndex (5,8,9),true,(177933/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[92, 24, 3, 11, 150, 148, 15],⟨areaIndex (0,1,7),true,(581/3125)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[49, 108, 4, 21, 118, 1],⟨areaIndex (5,7,9),true,(181783/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[18, 109],⟨areaIndex (1,4,9),true,(695821/1000000)⟩⟩, .regular ⟨.polynomial 1,[2, 139, 129],⟨areaIndex (0,1,9),true,(4649/12500)⟩⟩,
   .regular ⟨.polynomial 2,[9, 140, 7],⟨areaIndex (0,2,9),true,(425503/1000000)⟩⟩, .regular ⟨.polynomial 34,[147, 140, 12],⟨areaIndex (0,3,9),true,(319623/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(319623/1000000)⟩, ⟨areaIndex (0,2,9),true,(425503/1000000)⟩, ⟨areaIndex (0,1,9),true,(4649/12500)⟩,
   ⟨areaIndex (1,4,9),true,(695821/1000000)⟩, ⟨areaIndex (5,7,9),true,(181783/1000000)⟩, ⟨areaIndex (0,1,7),true,(581/3125)⟩,
   ⟨areaIndex (5,8,9),true,(177933/1000000)⟩, ⟨areaIndex (1,5,8),true,(82517/500000)⟩, ⟨areaIndex (3,5,7),false,(267173/500000)⟩,
   ⟨areaIndex (2,7,9),true,(49917/500000)⟩, ⟨areaIndex (1,2,7),true,(63129/500000)⟩, ⟨areaIndex (0,2,7),true,(232669/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 35,[12, 143, 114],⟨areaIndex (0,5,7),true,(313967/1000000)⟩⟩, .regular ⟨.polynomial 36,[13, 142, 7],⟨areaIndex (0,5,9),true,(3989/10000)⟩⟩,
   .regular ⟨.polynomial 37,[12, 140, 132],⟨areaIndex (1,2,3),true,(156129/500000)⟩⟩, .regular ⟨.polynomial 38,[10, 31, 117],⟨areaIndex (1,5,7),true,(179059/500000)⟩⟩,
   .regular ⟨.polynomial 39,[130, 128, 18],⟨areaIndex (2,4,5),true,(151053/500000)⟩⟩, .regular ⟨.polynomial 46,[159, 8, 7, 141, 106],⟨areaIndex (0,1,4),true,(13273/100000)⟩⟩,
   .regular ⟨.polynomial 9,[3, 23, 22, 136, 68],⟨areaIndex (1,2,7),true,(127787/1000000)⟩⟩, .regular ⟨.polynomial 40,[161, 130, 5, 23, 108],⟨areaIndex (0,2,5),true,(196649/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[3, 124, 131, 127, 70],⟨areaIndex (4,5,9),true,(14241/125000)⟩⟩, .regular ⟨.polynomial 41,[133, 13, 132, 123, 24],⟨areaIndex (5,8,9),true,(178063/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[133, 123, 19, 0, 64],⟨areaIndex (5,7,9),true,(45453/250000)⟩⟩, .regular ⟨.polynomial 17,[142, 154, 28, 159, 141, 23, 19],⟨areaIndex (0,2,8),true,(99473/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(99473/500000)⟩, ⟨areaIndex (5,7,9),true,(45453/250000)⟩, ⟨areaIndex (5,8,9),true,(178063/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(14241/125000)⟩, ⟨areaIndex (0,2,5),true,(196649/1000000)⟩, ⟨areaIndex (1,2,7),true,(127787/1000000)⟩,
   ⟨areaIndex (0,1,4),true,(13273/100000)⟩, ⟨areaIndex (2,4,5),true,(151053/500000)⟩, ⟨areaIndex (1,5,7),true,(179059/500000)⟩,
   ⟨areaIndex (1,2,3),true,(156129/500000)⟩, ⟨areaIndex (0,5,9),true,(3989/10000)⟩, ⟨areaIndex (0,5,7),true,(313967/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[8, 153, 126, 14, 19, 154, 116],⟨areaIndex (1,7,8),true,(105891/1000000)⟩⟩, .regular ⟨.polynomial 18,[144, 155, 30, 13, 143, 11, 120],⟨areaIndex (3,5,7),true,(40491/125000)⟩⟩,
   .regular ⟨.polynomial 43,[31, 155, 128, 15, 138, 156, 118],⟨areaIndex (2,7,8),true,(3777/40000)⟩⟩, .regular ⟨.polynomial 44,[147, 7, 157, 31, 17, 32, 113],⟨areaIndex (0,1,7),true,(186447/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[168, 130, 146, 28, 36, 140, 77],⟨areaIndex (3,5,8),true,(32341/125000)⟩⟩, .regular ⟨.polynomial 21,[156, 130, 133, 4, 154, 131, 118],⟨areaIndex (3,7,8),true,(28913/250000)⟩⟩,
   .regular ⟨.polynomial 22,[154, 131, 9, 5, 21, 132, 119],⟨areaIndex (4,7,8),true,(24217/250000)⟩⟩, .regular ⟨.polynomial 23,[3, 161, 151],⟨areaIndex (0,1,9),true,(372447/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[168, 163, 2],⟨areaIndex (0,3,7),true,(75413/250000)⟩⟩, .regular ⟨.polynomial 28,[14, 159, 151],⟨areaIndex (1,2,3),true,(313787/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[152, 7, 4],⟨areaIndex (2,3,8),true,(303077/1000000)⟩⟩, .regular ⟨.polynomial 45,[147, 8, 137],⟨areaIndex (2,5,7),true,(11217/40000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(11217/40000)⟩, ⟨areaIndex (2,3,8),true,(303077/1000000)⟩, ⟨areaIndex (1,2,3),true,(313787/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(75413/250000)⟩, ⟨areaIndex (0,1,9),true,(372447/1000000)⟩, ⟨areaIndex (4,7,8),true,(24217/250000)⟩,
   ⟨areaIndex (3,7,8),true,(28913/250000)⟩, ⟨areaIndex (3,5,8),true,(32341/125000)⟩, ⟨areaIndex (0,1,7),true,(186447/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(3777/40000)⟩, ⟨areaIndex (3,5,7),true,(40491/125000)⟩, ⟨areaIndex (1,7,8),true,(105891/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(313787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[135, 157, 167, 9, 19, 127],⟨areaIndex (1,4,7),false,(577669/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[135, 156, 5, 37, 18, 88],⟨areaIndex (2,5,7),false,(454947/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[136, 4, 175, 15, 173, 22, 146],⟨areaIndex (4,5,8),true,(23273/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[88, 142, 171, 40, 28, 144, 143],⟨areaIndex (3,8,9),true,(67013/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 10, 16, 164, 183, 175, 28],⟨areaIndex (0,5,8),true,(128573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[92, 16, 6, 160, 182, 22],⟨areaIndex (0,2,7),true,(234733/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[93, 17, 7, 161, 9, 6],⟨areaIndex (1,2,7),true,(12919/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[94, 18, 8, 162, 161, 155],⟨areaIndex (2,7,9),true,(99913/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[95, 19, 9, 163, 95],⟨areaIndex (3,5,7),false,(21343/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[96, 17, 158, 11, 9, 173],⟨areaIndex (1,5,8),true,(83623/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 149, 20, 159, 158, 24],⟨areaIndex (5,8,9),true,(22379/125000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(22379/125000)⟩, ⟨areaIndex (1,5,8),true,(83623/500000)⟩, ⟨areaIndex (3,5,7),false,(21343/40000)⟩,
   ⟨areaIndex (2,7,9),true,(99913/1000000)⟩, ⟨areaIndex (1,2,7),true,(12919/100000)⟩, ⟨areaIndex (0,2,7),true,(234733/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(128573/1000000)⟩, ⟨areaIndex (3,8,9),true,(67013/500000)⟩, ⟨areaIndex (4,5,8),true,(23273/200000)⟩,
   ⟨areaIndex (2,5,7),false,(454947/1000000)⟩, ⟨areaIndex (1,4,7),false,(577669/1000000)⟩, ⟨areaIndex (1,2,5),true,(313787/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[134, 25, 3, 12, 192, 190, 16],⟨areaIndex (0,1,7),true,(189839/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[91, 150, 4, 22, 160, 1],⟨areaIndex (5,7,9),true,(182057/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[181, 23],⟨areaIndex (0,2,3),true,(27771/40000)⟩⟩, .regular ⟨.polynomial 33,[20, 152],⟨areaIndex (1,4,9),true,(348359/500000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 182, 172],⟨areaIndex (0,1,9),true,(375839/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 183, 8],⟨areaIndex (0,2,9),true,(213823/500000)⟩⟩,
   .regular ⟨.polynomial 34,[190, 183, 13],⟨areaIndex (0,3,9),true,(160013/500000)⟩⟩, .regular ⟨.polynomial 35,[13, 186, 157],⟨areaIndex (0,5,7),true,(314573/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 185, 8],⟨areaIndex (0,5,9),true,(80121/200000)⟩⟩, .regular ⟨.polynomial 37,[13, 183, 175],⟨areaIndex (1,2,3),true,(31519/100000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 33, 160],⟨areaIndex (1,5,7),true,(366137/1000000)⟩⟩, .regular ⟨.polynomial 39,[173, 171, 19],⟨areaIndex (2,4,5),true,(60473/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(60473/200000)⟩, ⟨areaIndex (1,5,7),true,(366137/1000000)⟩, ⟨areaIndex (1,2,3),true,(31519/100000)⟩,
   ⟨areaIndex (0,5,9),true,(80121/200000)⟩, ⟨areaIndex (0,5,7),true,(314573/1000000)⟩, ⟨areaIndex (0,3,9),true,(160013/500000)⟩,
   ⟨areaIndex (0,2,9),true,(213823/500000)⟩, ⟨areaIndex (0,1,9),true,(375839/1000000)⟩, ⟨areaIndex (1,4,9),true,(348359/500000)⟩,
   ⟨areaIndex (0,2,3),true,(27771/40000)⟩, ⟨areaIndex (5,7,9),true,(182057/1000000)⟩, ⟨areaIndex (0,1,7),true,(189839/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 46,[202, 8, 7, 184, 149],⟨areaIndex (0,1,4),true,(133499/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 25, 41, 179, 111],⟨areaIndex (0,2,7),true,(117409/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 26, 25, 180, 112],⟨areaIndex (1,2,7),true,(16203/125000)⟩⟩, .regular ⟨.polynomial 40,[205, 174, 6, 26, 152],⟨areaIndex (0,2,5),true,(19993/100000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 168, 175, 171, 114],⟨areaIndex (4,5,9),true,(22793/200000)⟩⟩, .regular ⟨.polynomial 41,[177, 15, 176, 167, 26],⟨areaIndex (5,8,9),true,(179083/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[177, 167, 21, 0, 108],⟨areaIndex (5,7,9),true,(45517/250000)⟩⟩, .regular ⟨.polynomial 17,[186, 198, 31, 203, 185, 25, 21],⟨areaIndex (0,2,8),true,(99737/500000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 197, 170, 15, 21, 198, 160],⟨areaIndex (1,7,8),true,(21513/200000)⟩⟩, .regular ⟨.polynomial 18,[188, 199, 33, 14, 187, 12, 164],⟨areaIndex (3,5,7),true,(324789/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 199, 172, 16, 182, 200, 162],⟨areaIndex (2,7,8),true,(9477/100000)⟩⟩, .regular ⟨.polynomial 20,[20, 173, 189, 29, 38, 183, 120],⟨areaIndex (3,5,8),true,(32389/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(32389/125000)⟩, ⟨areaIndex (2,7,8),true,(9477/100000)⟩, ⟨areaIndex (3,5,7),true,(324789/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(21513/200000)⟩, ⟨areaIndex (0,2,8),true,(99737/500000)⟩, ⟨areaIndex (5,7,9),true,(45517/250000)⟩,
   ⟨areaIndex (5,8,9),true,(179083/1000000)⟩, ⟨areaIndex (4,5,9),true,(22793/200000)⟩, ⟨areaIndex (0,2,5),true,(19993/100000)⟩,
   ⟨areaIndex (1,2,7),true,(16203/125000)⟩, ⟨areaIndex (0,2,7),true,(117409/500000)⟩, ⟨areaIndex (0,1,4),true,(133499/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 21,[199, 173, 176, 3, 197, 174, 161],⟨areaIndex (3,7,8),true,(57939/500000)⟩⟩, .regular ⟨.polynomial 22,[197, 174, 8, 4, 21, 175, 162],⟨areaIndex (4,7,8),true,(2429/25000)⟩⟩,
   .regular ⟨.polynomial 24,[210, 205, 1],⟨areaIndex (0,3,7),true,(150939/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 201, 193],⟨areaIndex (1,2,3),true,(39453/125000)⟩⟩,
   .regular ⟨.polynomial 29,[194, 5, 3],⟨areaIndex (2,3,8),true,(9489/31250)⟩⟩, .regular ⟨.polynomial 45,[189, 6, 179],⟨areaIndex (2,5,7),true,(28077/100000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(39453/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[177, 199, 209, 30, 18, 169],⟨areaIndex (1,4,7),false,(36097/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[177, 198, 5, 18, 16, 130],⟨areaIndex (2,5,7),false,(227167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[178, 4, 217, 13, 215, 21, 188],⟨areaIndex (4,5,8),true,(58197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[130, 184, 213, 40, 27, 186, 185],⟨areaIndex (3,8,9),true,(134089/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 9, 14, 206, 225, 217, 27],⟨areaIndex (0,5,8),true,(64339/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(64339/500000)⟩, ⟨areaIndex (3,8,9),true,(134089/1000000)⟩, ⟨areaIndex (4,5,8),true,(58197/500000)⟩,
   ⟨areaIndex (2,5,7),false,(227167/500000)⟩, ⟨areaIndex (1,4,7),false,(36097/62500)⟩, ⟨areaIndex (1,2,5),true,(39453/125000)⟩,
   ⟨areaIndex (2,5,7),true,(28077/100000)⟩, ⟨areaIndex (2,3,8),true,(9489/31250)⟩, ⟨areaIndex (1,2,3),true,(39453/125000)⟩,
   ⟨areaIndex (0,3,7),true,(150939/500000)⟩, ⟨areaIndex (4,7,8),true,(2429/25000)⟩, ⟨areaIndex (3,7,8),true,(57939/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[134, 14, 6, 202, 33, 20],⟨areaIndex (0,2,7),true,(235419/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[135, 15, 7, 203, 9, 6],⟨areaIndex (1,2,7),true,(130067/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[136, 16, 8, 204, 203, 197],⟨areaIndex (2,7,9),true,(24987/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[137, 17, 9, 205, 137],⟨areaIndex (3,5,7),false,(53323/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[138, 16, 200, 11, 9, 215],⟨areaIndex (1,5,8),true,(167903/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 191, 18, 201, 200, 22],⟨areaIndex (5,8,9),true,(89663/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[176, 23, 3, 12, 234, 232, 37],⟨areaIndex (0,1,7),true,(38227/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[133, 192, 4, 20, 202, 1],⟨areaIndex (5,7,9),true,(36427/200000)⟩⟩,
   .regular ⟨.polynomial 0,[223, 21],⟨areaIndex (0,2,3),true,(34731/50000)⟩⟩, .regular ⟨.polynomial 33,[19, 194],⟨areaIndex (1,4,9),true,(69701/100000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 224, 214],⟨areaIndex (0,1,9),true,(75427/200000)⟩⟩, .regular ⟨.polynomial 2,[10, 225, 8],⟨areaIndex (0,2,9),true,(428367/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(428367/1000000)⟩, ⟨areaIndex (0,1,9),true,(75427/200000)⟩, ⟨areaIndex (1,4,9),true,(69701/100000)⟩,
   ⟨areaIndex (0,2,3),true,(34731/50000)⟩, ⟨areaIndex (5,7,9),true,(36427/200000)⟩, ⟨areaIndex (0,1,7),true,(38227/200000)⟩,
   ⟨areaIndex (5,8,9),true,(89663/500000)⟩, ⟨areaIndex (1,5,8),true,(167903/1000000)⟩, ⟨areaIndex (3,5,7),false,(53323/100000)⟩,
   ⟨areaIndex (2,7,9),true,(24987/250000)⟩, ⟨areaIndex (1,2,7),true,(130067/1000000)⟩, ⟨areaIndex (0,2,7),true,(235419/1000000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 34,[232, 225, 13],⟨areaIndex (0,3,9),true,(320089/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 228, 199],⟨areaIndex (0,5,7),true,(157339/500000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 227, 8],⟨areaIndex (0,5,9),true,(100251/250000)⟩⟩, .regular ⟨.polynomial 37,[13, 225, 217],⟨areaIndex (1,2,3),true,(316067/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 31, 202],⟨areaIndex (1,5,7),true,(92117/250000)⟩⟩, .regular ⟨.polynomial 39,[215, 213, 19],⟨areaIndex (2,4,5),true,(151197/500000)⟩⟩,
   .regular ⟨.polynomial 46,[244, 8, 7, 226, 191],⟨areaIndex (0,1,4),true,(133753/1000000)⟩⟩, .regular ⟨.polynomial 8,[10, 25, 39, 221, 153],⟨areaIndex (0,2,7),true,(9421/40000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 26, 25, 222, 154],⟨areaIndex (1,2,7),true,(32551/250000)⟩⟩, .regular ⟨.polynomial 40,[247, 216, 6, 26, 194],⟨areaIndex (0,2,5),true,(50209/250000)⟩⟩,
   .regular ⟨.polynomial 11,[4, 210, 217, 213, 156],⟨areaIndex (4,5,9),true,(113969/1000000)⟩⟩, .regular ⟨.polynomial 41,[219, 15, 218, 209, 26],⟨areaIndex (5,8,9),true,(8967/50000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(8967/50000)⟩, ⟨areaIndex (4,5,9),true,(113969/1000000)⟩, ⟨areaIndex (0,2,5),true,(50209/250000)⟩,
   ⟨areaIndex (1,2,7),true,(32551/250000)⟩, ⟨areaIndex (0,2,7),true,(9421/40000)⟩, ⟨areaIndex (0,1,4),true,(133753/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(151197/500000)⟩, ⟨areaIndex (1,5,7),true,(92117/250000)⟩, ⟨areaIndex (1,2,3),true,(316067/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100251/250000)⟩, ⟨areaIndex (0,5,7),true,(157339/500000)⟩, ⟨areaIndex (0,3,9),true,(320089/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 15,[219, 209, 21, 0, 150],⟨areaIndex (5,7,9),true,(91069/500000)⟩⟩, .regular ⟨.polynomial 17,[228, 240, 31, 245, 227, 25, 21],⟨areaIndex (0,2,8),true,(199681/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[9, 239, 212, 15, 21, 240, 202],⟨areaIndex (1,7,8),true,(13509/125000)⟩⟩, .regular ⟨.polynomial 18,[230, 241, 33, 14, 229, 12, 206],⟨areaIndex (3,5,7),true,(40633/125000)⟩⟩,
   .regular ⟨.polynomial 43,[34, 241, 214, 16, 224, 242, 204],⟨areaIndex (2,7,8),true,(5931/62500)⟩⟩, .regular ⟨.polynomial 20,[20, 215, 231, 29, 38, 225, 162],⟨areaIndex (3,5,8),true,(64817/250000)⟩⟩,
   .regular ⟨.polynomial 21,[241, 215, 218, 3, 239, 216, 203],⟨areaIndex (3,7,8),true,(57973/500000)⟩⟩, .regular ⟨.polynomial 22,[239, 216, 8, 4, 21, 217, 204],⟨areaIndex (4,7,8),true,(389/4000)⟩⟩,
   .regular ⟨.polynomial 24,[252, 247, 1],⟨areaIndex (0,3,7),true,(150973/500000)⟩⟩, .regular ⟨.polynomial 28,[12, 243, 235],⟨areaIndex (1,2,3),true,(79051/250000)⟩⟩,
   .regular ⟨.polynomial 29,[236, 5, 3],⟨areaIndex (2,3,8),true,(151921/500000)⟩⟩, .regular ⟨.polynomial 45,[231, 6, 221],⟨areaIndex (2,5,7),true,(4389/15625)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(4389/15625)⟩, ⟨areaIndex (2,3,8),true,(151921/500000)⟩, ⟨areaIndex (1,2,3),true,(79051/250000)⟩,
   ⟨areaIndex (0,3,7),true,(150973/500000)⟩, ⟨areaIndex (4,7,8),true,(389/4000)⟩, ⟨areaIndex (3,7,8),true,(57973/500000)⟩,
   ⟨areaIndex (3,5,8),true,(64817/250000)⟩, ⟨areaIndex (2,7,8),true,(5931/62500)⟩, ⟨areaIndex (3,5,7),true,(40633/125000)⟩,
   ⟨areaIndex (1,7,8),true,(13509/125000)⟩, ⟨areaIndex (0,2,8),true,(199681/1000000)⟩, ⟨areaIndex (5,7,9),true,(91069/500000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(79051/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[219, 241, 251, 30, 18, 211],⟨areaIndex (1,4,7),false,(577513/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[219, 240, 5, 18, 16, 172],⟨areaIndex (2,5,7),false,(227079/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[220, 4, 259, 13, 257, 21, 230],⟨areaIndex (4,5,8),true,(116397/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[172, 226, 255, 40, 27, 228, 227],⟨areaIndex (3,8,9),true,(134099/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 9, 14, 248, 267, 259, 27],⟨areaIndex (0,5,8),true,(128697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[176, 14, 6, 244, 33, 20],⟨areaIndex (0,2,7),true,(47143/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[177, 15, 7, 245, 9, 6],⟨areaIndex (1,2,7),true,(130349/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[178, 16, 8, 246, 245, 239],⟨areaIndex (2,7,9),true,(99961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[179, 17, 9, 247, 179],⟨areaIndex (3,5,7),false,(33319/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[180, 16, 242, 11, 9, 257],⟨areaIndex (1,5,8),true,(42031/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[8, 233, 18, 243, 242, 22],⟨areaIndex (5,8,9),true,(17941/100000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (5,8,9),true,(17941/100000)⟩, ⟨areaIndex (1,5,8),true,(42031/250000)⟩, ⟨areaIndex (3,5,7),false,(33319/62500)⟩,
   ⟨areaIndex (2,7,9),true,(99961/1000000)⟩, ⟨areaIndex (1,2,7),true,(130349/1000000)⟩, ⟨areaIndex (0,2,7),true,(47143/200000)⟩,
   ⟨areaIndex (0,5,8),true,(128697/1000000)⟩, ⟨areaIndex (3,8,9),true,(134099/1000000)⟩, ⟨areaIndex (4,5,8),true,(116397/1000000)⟩,
   ⟨areaIndex (2,5,7),false,(227079/500000)⟩, ⟨areaIndex (1,4,7),false,(577513/1000000)⟩, ⟨areaIndex (1,2,5),true,(79051/250000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[218, 23, 3, 12, 276, 274, 37],⟨areaIndex (0,1,7),true,(191629/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[175, 234, 4, 20, 244, 1],⟨areaIndex (5,7,9),true,(182159/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[265, 21],⟨areaIndex (0,2,3),true,(347373/500000)⟩⟩, .regular ⟨.polynomial 33,[19, 236],⟨areaIndex (1,4,9),true,(6971/10000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 266, 256],⟨areaIndex (0,1,9),true,(377629/1000000)⟩⟩, .regular ⟨.polynomial 2,[10, 267, 8],⟨areaIndex (0,2,9),true,(107169/250000)⟩⟩,
   .regular ⟨.polynomial 34,[274, 267, 13],⟨areaIndex (0,3,9),true,(320099/1000000)⟩⟩, .regular ⟨.polynomial 35,[13, 270, 241],⟨areaIndex (0,5,7),true,(314697/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[14, 269, 8],⟨areaIndex (0,5,9),true,(401107/1000000)⟩⟩, .regular ⟨.polynomial 37,[13, 267, 259],⟨areaIndex (1,2,3),true,(316349/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 31, 244],⟨areaIndex (1,5,7),true,(92299/250000)⟩⟩, .regular ⟨.polynomial 39,[257, 255, 19],⟨areaIndex (2,4,5),true,(302397/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(302397/1000000)⟩, ⟨areaIndex (1,5,7),true,(92299/250000)⟩, ⟨areaIndex (1,2,3),true,(316349/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(401107/1000000)⟩, ⟨areaIndex (0,5,7),true,(314697/1000000)⟩, ⟨areaIndex (0,3,9),true,(320099/1000000)⟩,
   ⟨areaIndex (0,2,9),true,(107169/250000)⟩, ⟨areaIndex (0,1,9),true,(377629/1000000)⟩, ⟨areaIndex (1,4,9),true,(6971/10000)⟩,
   ⟨areaIndex (0,2,3),true,(347373/500000)⟩, ⟨areaIndex (5,7,9),true,(182159/1000000)⟩, ⟨areaIndex (0,1,7),true,(191629/1000000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 46,[286, 8, 7, 268, 233],⟨areaIndex (0,1,4),true,(16731/125000)⟩⟩, .regular ⟨.polynomial 8,[10, 25, 39, 263, 195],⟨areaIndex (0,2,7),true,(117877/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 26, 25, 264, 196],⟨areaIndex (1,2,7),true,(65197/500000)⟩⟩, .regular ⟨.polynomial 40,[289, 258, 6, 26, 236],⟨areaIndex (0,2,5),true,(40223/200000)⟩⟩,
   .regular ⟨.polynomial 41,[260, 14, 259, 250, 25],⟨areaIndex (5,8,9),true,(35883/200000)⟩⟩, .regular ⟨.polynomial 15,[260, 250, 20, 0, 191],⟨areaIndex (5,7,9),true,(2277/12500)⟩⟩,
   .regular ⟨.polynomial 17,[269, 281, 30, 286, 268, 24, 20],⟨areaIndex (0,2,8),true,(99877/500000)⟩⟩, .regular ⟨.polynomial 42,[8, 280, 253, 14, 20, 281, 243],⟨areaIndex (1,7,8),true,(54121/500000)⟩⟩,
   .regular ⟨.polynomial 18,[271, 282, 32, 13, 270, 11, 247],⟨areaIndex (3,5,7),true,(10161/31250)⟩⟩, .regular ⟨.polynomial 43,[33, 282, 255, 15, 265, 283, 245],⟨areaIndex (2,7,8),true,(23737/250000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 256, 272, 28, 37, 266, 203],⟨areaIndex (3,5,8),true,(259317/1000000)⟩⟩, .regular ⟨.polynomial 21,[282, 256, 259, 3, 280, 257, 244],⟨areaIndex (3,7,8),true,(115969/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(115969/1000000)⟩, ⟨areaIndex (3,5,8),true,(259317/1000000)⟩, ⟨areaIndex (2,7,8),true,(23737/250000)⟩,
   ⟨areaIndex (3,5,7),true,(10161/31250)⟩, ⟨areaIndex (1,7,8),true,(54121/500000)⟩, ⟨areaIndex (0,2,8),true,(99877/500000)⟩,
   ⟨areaIndex (5,7,9),true,(2277/12500)⟩, ⟨areaIndex (5,8,9),true,(35883/200000)⟩, ⟨areaIndex (0,2,5),true,(40223/200000)⟩,
   ⟨areaIndex (1,2,7),true,(65197/500000)⟩, ⟨areaIndex (0,2,7),true,(117877/500000)⟩, ⟨areaIndex (0,1,4),true,(16731/125000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 22,[280, 257, 49, 4, 20, 258, 245],⟨areaIndex (4,7,8),true,(97279/1000000)⟩⟩, .regular ⟨.polynomial 24,[293, 288, 1],⟨areaIndex (0,3,7),true,(301969/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[11, 284, 276],⟨areaIndex (1,2,3),true,(158197/500000)⟩⟩, .regular ⟨.polynomial 29,[277, 5, 3],⟨areaIndex (2,3,8),true,(303917/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[272, 6, 262],⟨areaIndex (2,5,7),true,(70237/250000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(158197/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[260, 282, 292, 29, 17, 252],⟨areaIndex (1,4,7),false,(577499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[260, 281, 5, 17, 15, 213],⟨areaIndex (2,5,7),false,(227051/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[261, 4, 300, 13, 298, 20, 271],⟨areaIndex (4,5,8),true,(58199/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[213, 267, 296, 39, 26, 269, 268],⟨areaIndex (3,8,9),true,(1341/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 9, 14, 289, 308, 300, 26],⟨areaIndex (0,5,8),true,(128701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[217, 14, 6, 285, 32, 19],⟨areaIndex (0,2,7),true,(117911/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(117911/500000)⟩, ⟨areaIndex (0,5,8),true,(128701/1000000)⟩, ⟨areaIndex (3,8,9),true,(1341/10000)⟩,
   ⟨areaIndex (4,5,8),true,(58199/500000)⟩, ⟨areaIndex (2,5,7),false,(227051/500000)⟩, ⟨areaIndex (1,4,7),false,(577499/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(158197/500000)⟩, ⟨areaIndex (2,5,7),true,(70237/250000)⟩, ⟨areaIndex (2,3,8),true,(303917/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(158197/500000)⟩, ⟨areaIndex (0,3,7),true,(301969/1000000)⟩, ⟨areaIndex (4,7,8),true,(97279/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[218, 15, 7, 286, 9, 6],⟨areaIndex (1,2,7),true,(65223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[219, 16, 8, 287, 286, 280],⟨areaIndex (2,7,9),true,(99967/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[220, 15, 282, 10, 8, 297],⟨areaIndex (1,5,8),true,(33639/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[7, 273, 17, 283, 282, 21],⟨areaIndex (5,8,9),true,(179437/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[258, 22, 2, 11, 316, 314, 35],⟨areaIndex (0,1,7),true,(95909/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[215, 274, 3, 19, 284, 1],⟨areaIndex (5,7,9),true,(182167/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[305, 20],⟨areaIndex (0,2,3),true,(347399/500000)⟩⟩, .regular ⟨.polynomial 33,[18, 276],⟨areaIndex (1,4,9),true,(697129/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 306, 296],⟨areaIndex (0,1,9),true,(188909/500000)⟩⟩, .regular ⟨.polynomial 2,[9, 307, 7],⟨areaIndex (0,2,9),true,(428789/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[314, 307, 12],⟨areaIndex (0,3,9),true,(3201/10000)⟩⟩, .regular ⟨.polynomial 35,[12, 310, 281],⟨areaIndex (0,5,7),true,(314701/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(314701/1000000)⟩, ⟨areaIndex (0,3,9),true,(3201/10000)⟩, ⟨areaIndex (0,2,9),true,(428789/1000000)⟩,
   ⟨areaIndex (0,1,9),true,(188909/500000)⟩, ⟨areaIndex (1,4,9),true,(697129/1000000)⟩, ⟨areaIndex (0,2,3),true,(347399/500000)⟩,
   ⟨areaIndex (5,7,9),true,(182167/1000000)⟩, ⟨areaIndex (0,1,7),true,(95909/500000)⟩, ⟨areaIndex (5,8,9),true,(179437/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(33639/200000)⟩, ⟨areaIndex (2,7,9),true,(99967/1000000)⟩, ⟨areaIndex (1,2,7),true,(65223/500000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 36,[13, 309, 8],⟨areaIndex (0,5,9),true,(200569/500000)⟩⟩, .regular ⟨.polynomial 37,[12, 307, 299],⟨areaIndex (1,2,3),true,(158223/500000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 30, 284],⟨areaIndex (1,5,7),true,(369437/1000000)⟩⟩, .regular ⟨.polynomial 39,[297, 295, 18],⟨areaIndex (2,4,5),true,(151199/500000)⟩⟩,
   .regular ⟨.polynomial 46,[326, 8, 7, 308, 273],⟨areaIndex (0,1,4),true,(33471/250000)⟩⟩, .regular ⟨.polynomial 8,[10, 24, 37, 303, 235],⟨areaIndex (0,2,7),true,(117919/500000)⟩⟩,
   .regular ⟨.polynomial 9,[4, 25, 24, 304, 236],⟨areaIndex (1,2,7),true,(65231/500000)⟩⟩, .regular ⟨.polynomial 40,[329, 298, 6, 25, 276],⟨areaIndex (0,2,5),true,(40241/200000)⟩⟩,
   .regular ⟨.polynomial 41,[300, 14, 299, 290, 24],⟨areaIndex (5,8,9),true,(89719/500000)⟩⟩, .regular ⟨.polynomial 15,[300, 290, 19, 0, 231],⟨areaIndex (5,7,9),true,(22771/125000)⟩⟩,
   .regular ⟨.polynomial 42,[7, 319, 292, 13, 19, 320, 282],⟨areaIndex (1,7,8),true,(108301/1000000)⟩⟩, .regular ⟨.polynomial 18,[310, 321, 30, 12, 309, 10, 286],⟨areaIndex (3,5,7),true,(5081/15625)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(5081/15625)⟩, ⟨areaIndex (1,7,8),true,(108301/1000000)⟩, ⟨areaIndex (5,7,9),true,(22771/125000)⟩,
   ⟨areaIndex (5,8,9),true,(89719/500000)⟩, ⟨areaIndex (0,2,5),true,(40241/200000)⟩, ⟨areaIndex (1,2,7),true,(65231/500000)⟩,
   ⟨areaIndex (0,2,7),true,(117919/500000)⟩, ⟨areaIndex (0,1,4),true,(33471/250000)⟩, ⟨areaIndex (2,4,5),true,(151199/500000)⟩,
   ⟨areaIndex (1,5,7),true,(369437/1000000)⟩, ⟨areaIndex (1,2,3),true,(158223/500000)⟩, ⟨areaIndex (0,5,9),true,(200569/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 43,[31, 321, 294, 14, 304, 322, 284],⟨areaIndex (2,7,8),true,(94967/1000000)⟩⟩, .regular ⟨.polynomial 20,[18, 295, 311, 26, 35, 305, 242],⟨areaIndex (3,5,8),true,(51867/200000)⟩⟩,
   .regular ⟨.polynomial 21,[321, 295, 298, 3, 319, 296, 283],⟨areaIndex (3,7,8),true,(115977/1000000)⟩⟩, .regular ⟨.polynomial 22,[319, 296, 88, 4, 19, 297, 284],⟨areaIndex (4,7,8),true,(97289/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[332, 327, 1],⟨areaIndex (0,3,7),true,(301977/1000000)⟩⟩, .regular ⟨.polynomial 28,[10, 323, 315],⟨areaIndex (1,2,3),true,(158231/500000)⟩⟩,
   .regular ⟨.polynomial 29,[316, 5, 3],⟨areaIndex (2,3,8),true,(37993/125000)⟩⟩, .regular ⟨.polynomial 45,[311, 6, 301],⟨areaIndex (2,5,7),true,(280967/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(158231/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[299, 321, 331, 28, 16, 291],⟨areaIndex (1,4,7),false,(577493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[299, 320, 5, 16, 14, 252],⟨areaIndex (2,5,7),false,(454083/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[251, 305, 334, 36, 24, 307, 306],⟨areaIndex (3,8,9),true,(134101/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(134101/1000000)⟩, ⟨areaIndex (2,5,7),false,(454083/1000000)⟩, ⟨areaIndex (1,4,7),false,(577493/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(158231/500000)⟩, ⟨areaIndex (2,5,7),true,(280967/1000000)⟩, ⟨areaIndex (2,3,8),true,(37993/125000)⟩,
   ⟨areaIndex (1,2,3),true,(158231/500000)⟩, ⟨areaIndex (0,3,7),true,(301977/1000000)⟩, ⟨areaIndex (4,7,8),true,(97289/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(115977/1000000)⟩, ⟨areaIndex (3,5,8),true,(51867/200000)⟩, ⟨areaIndex (2,7,8),true,(94967/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 8, 13, 327, 346, 338, 24],⟨areaIndex (0,5,8),true,(64351/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[255, 13, 5, 323, 30, 17],⟨areaIndex (0,2,7),true,(117931/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[256, 14, 6, 324, 8, 5],⟨areaIndex (1,2,7),true,(130481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[257, 15, 7, 325, 324, 318],⟨areaIndex (2,7,9),true,(99969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[258, 14, 320, 9, 7, 335],⟨areaIndex (1,5,8),true,(168221/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[6, 311, 16, 321, 320, 19],⟨areaIndex (5,8,9),true,(89723/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[296, 20, 2, 10, 354, 352, 33],⟨areaIndex (0,1,7),true,(191891/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[253, 312, 3, 18, 322, 1],⟨areaIndex (5,7,9),true,(18217/100000)⟩⟩,
   .regular ⟨.polynomial 0,[343, 19],⟨areaIndex (0,2,3),true,(694817/1000000)⟩⟩, .regular ⟨.polynomial 33,[17, 314],⟨areaIndex (1,4,9),true,(697139/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[3, 344, 334],⟨areaIndex (0,1,9),true,(377891/1000000)⟩⟩, .regular ⟨.polynomial 2,[9, 345, 7],⟨areaIndex (0,2,9),true,(428831/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,9),true,(428831/1000000)⟩, ⟨areaIndex (0,1,9),true,(377891/1000000)⟩, ⟨areaIndex (1,4,9),true,(697139/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(694817/1000000)⟩, ⟨areaIndex (5,7,9),true,(18217/100000)⟩, ⟨areaIndex (0,1,7),true,(191891/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(89723/500000)⟩, ⟨areaIndex (1,5,8),true,(168221/1000000)⟩, ⟨areaIndex (2,7,9),true,(99969/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(130481/1000000)⟩, ⟨areaIndex (0,2,7),true,(117931/500000)⟩, ⟨areaIndex (0,5,8),true,(64351/500000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 34,[352, 345, 12],⟨areaIndex (0,3,9),true,(320101/1000000)⟩⟩, .regular ⟨.polynomial 35,[12, 348, 319],⟨areaIndex (0,5,7),true,(157351/500000)⟩⟩,
   .regular ⟨.polynomial 36,[13, 347, 8],⟨areaIndex (0,5,9),true,(100287/250000)⟩⟩, .regular ⟨.polynomial 37,[12, 345, 337],⟨areaIndex (1,2,3),true,(316481/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[11, 29, 322],⟨areaIndex (1,5,7),true,(184761/500000)⟩⟩, .regular ⟨.polynomial 46,[363, 7, 6, 345, 310],⟨areaIndex (0,1,4),true,(66949/500000)⟩⟩,
   .regular ⟨.polynomial 8,[9, 22, 34, 340, 272],⟨areaIndex (0,2,7),true,(58967/250000)⟩⟩, .regular ⟨.polynomial 9,[3, 23, 22, 341, 273],⟨areaIndex (1,2,7),true,(65243/500000)⟩⟩,
   .regular ⟨.polynomial 40,[366, 335, 5, 23, 313],⟨areaIndex (0,2,5),true,(201237/1000000)⟩⟩, .regular ⟨.polynomial 42,[4, 354, 327, 10, 16, 355, 317],⟨areaIndex (1,7,8),true,(108323/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[345, 356, 26, 9, 344, 7, 321],⟨areaIndex (3,5,7),true,(325197/1000000)⟩⟩, .regular ⟨.polynomial 43,[27, 356, 329, 11, 339, 357, 319],⟨areaIndex (2,7,8),true,(47487/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(47487/500000)⟩, ⟨areaIndex (3,5,7),true,(325197/1000000)⟩, ⟨areaIndex (1,7,8),true,(108323/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(201237/1000000)⟩, ⟨areaIndex (1,2,7),true,(65243/500000)⟩, ⟨areaIndex (0,2,7),true,(58967/250000)⟩,
   ⟨areaIndex (0,1,4),true,(66949/500000)⟩, ⟨areaIndex (1,5,7),true,(184761/500000)⟩, ⟨areaIndex (1,2,3),true,(316481/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(100287/250000)⟩, ⟨areaIndex (0,5,7),true,(157351/500000)⟩, ⟨areaIndex (0,3,9),true,(320101/1000000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 20,[15, 330, 346, 23, 31, 340, 277],⟨areaIndex (3,5,8),true,(259341/1000000)⟩⟩, .regular ⟨.polynomial 21,[356, 330, 333, 3, 354, 331, 318],⟨areaIndex (3,7,8),true,(5799/50000)⟩⟩,
   .regular ⟨.polynomial 22,[354, 331, 123, 4, 16, 332, 319],⟨areaIndex (4,7,8),true,(24323/250000)⟩⟩, .regular ⟨.polynomial 24,[367, 362, 1],⟨areaIndex (0,3,7),true,(15099/50000)⟩⟩,
   .regular ⟨.polynomial 28,[8, 358, 350],⟨areaIndex (1,2,3),true,(158243/500000)⟩⟩, .regular ⟨.polynomial 29,[351, 5, 3],⟨areaIndex (2,3,8),true,(151977/500000)⟩⟩,
   .regular ⟨.polynomial 45,[346, 6, 336],⟨areaIndex (2,5,7),true,(140487/500000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (1,2,5),true,(158243/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,1,4, false⟩,[334, 356, 366, 25, 14, 326],⟨areaIndex (1,4,7),false,(577491/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[334, 355, 5, 14, 12, 287],⟨areaIndex (2,5,7),false,(454077/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[1, 7, 12, 361, 380, 372, 20],⟨areaIndex (0,5,8),true,(128703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[289, 12, 4, 357, 26, 14],⟨areaIndex (0,2,7),true,(235877/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(235877/1000000)⟩, ⟨areaIndex (0,5,8),true,(128703/1000000)⟩, ⟨areaIndex (2,5,7),false,(454077/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(577491/1000000)⟩, ⟨areaIndex (1,2,5),true,(158243/500000)⟩, ⟨areaIndex (2,5,7),true,(140487/500000)⟩,
   ⟨areaIndex (2,3,8),true,(151977/500000)⟩, ⟨areaIndex (1,2,3),true,(158243/500000)⟩, ⟨areaIndex (0,3,7),true,(15099/50000)⟩,
   ⟨areaIndex (4,7,8),true,(24323/250000)⟩, ⟨areaIndex (3,7,8),true,(5799/50000)⟩, ⟨areaIndex (3,5,8),true,(259341/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[290, 13, 5, 358, 7, 4],⟨areaIndex (1,2,7),true,(130493/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[291, 12, 353, 7, 5, 368],⟨areaIndex (1,5,8),true,(16823/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[4, 344, 14, 354, 353, 30],⟨areaIndex (5,8,9),true,(179449/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[329, 31, 35, 8, 387, 385, 28],⟨areaIndex (0,1,7),true,(191919/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,5,9, true⟩,[286, 345, 36, 16, 355, 1],⟨areaIndex (5,7,9),true,(182171/1000000)⟩⟩, .regular ⟨.polynomial 0,[376, 17],⟨areaIndex (0,2,3),true,(86853/125000)⟩⟩,
   .regular ⟨.polynomial 33,[15, 347],⟨areaIndex (1,4,9),true,(348571/500000)⟩⟩, .regular ⟨.polynomial 1,[3, 377, 367],⟨areaIndex (0,1,9),true,(377919/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[8, 378, 40],⟨areaIndex (0,2,9),true,(214423/500000)⟩⟩, .regular ⟨.polynomial 36,[10, 378, 6],⟨areaIndex (0,5,9),true,(6268/15625)⟩⟩,
   .regular ⟨.polynomial 37,[9, 376, 368],⟨areaIndex (1,2,3),true,(316493/1000000)⟩⟩, .regular ⟨.polynomial 38,[9, 25, 353],⟨areaIndex (1,5,7),true,(369553/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(369553/1000000)⟩, ⟨areaIndex (1,2,3),true,(316493/1000000)⟩, ⟨areaIndex (0,5,9),true,(6268/15625)⟩,
   ⟨areaIndex (0,2,9),true,(214423/500000)⟩, ⟨areaIndex (0,1,9),true,(377919/1000000)⟩, ⟨areaIndex (1,4,9),true,(348571/500000)⟩,
   ⟨areaIndex (0,2,3),true,(86853/125000)⟩, ⟨areaIndex (5,7,9),true,(182171/1000000)⟩, ⟨areaIndex (0,1,7),true,(191919/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(179449/1000000)⟩, ⟨areaIndex (1,5,8),true,(16823/100000)⟩, ⟨areaIndex (1,2,7),true,(130493/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 8,[6, 17, 27, 370, 302],⟨areaIndex (0,2,7),true,(235879/1000000)⟩⟩, .regular ⟨.polynomial 9,[2, 18, 17, 371, 303],⟨areaIndex (1,2,7),true,(26099/200000)⟩⟩,
   .regular ⟨.polynomial 40,[396, 365, 4, 18, 343],⟨areaIndex (0,2,5),true,(201249/1000000)⟩⟩, .regular ⟨.polynomial 42,[3, 384, 357, 7, 13, 385, 347],⟨areaIndex (1,7,8),true,(108331/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[375, 386, 21, 39, 374, 6, 351],⟨areaIndex (3,5,7),true,(325201/1000000)⟩⟩, .regular ⟨.polynomial 43,[22, 386, 359, 8, 369, 387, 349],⟨areaIndex (2,7,8),true,(94977/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[385, 359, 362, 2, 383, 360, 347],⟨areaIndex (3,7,8),true,(115981/1000000)⟩⟩, .regular ⟨.polynomial 22,[383, 360, 152, 3, 12, 361, 348],⟨areaIndex (4,7,8),true,(97293/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[396, 391, 1],⟨areaIndex (0,3,7),true,(301981/1000000)⟩⟩, .regular ⟨.polynomial 28,[7, 387, 379],⟨areaIndex (1,2,3),true,(63299/200000)⟩⟩,
   .regular ⟨.polynomial 45,[374, 4, 364],⟨areaIndex (2,5,7),true,(280977/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (1,2,5),true,(63299/200000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(63299/200000)⟩, ⟨areaIndex (2,5,7),true,(280977/1000000)⟩, ⟨areaIndex (1,2,3),true,(63299/200000)⟩,
   ⟨areaIndex (0,3,7),true,(301981/1000000)⟩, ⟨areaIndex (4,7,8),true,(97293/1000000)⟩, ⟨areaIndex (3,7,8),true,(115981/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(94977/1000000)⟩, ⟨areaIndex (3,5,7),true,(325201/1000000)⟩, ⟨areaIndex (1,7,8),true,(108331/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(201249/1000000)⟩, ⟨areaIndex (1,2,7),true,(26099/200000)⟩, ⟨areaIndex (0,2,7),true,(235879/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,3), 7,2,5, false⟩,[361, 382, 3, 11, 9, 314],⟨areaIndex (2,5,7),false,(227037/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[315, 8, 2, 383, 19, 10],⟨areaIndex (0,2,7),true,(117941/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,1,2, false⟩,[316, 9, 3, 384, 4, 2],⟨areaIndex (1,2,7),true,(65249/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,2,9, false⟩,[317, 10, 4, 385, 384, 378],⟨areaIndex (2,7,9),true,(9997/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,5,9, true⟩,[3, 370, 10, 380, 379, 23],⟨areaIndex (5,8,9),true,(3589/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[355, 24, 1, 6, 413, 411, 21],⟨areaIndex (0,1,7),true,(191929/1000000)⟩⟩,
   .regular ⟨.polynomial 0,[401, 12],⟨areaIndex (0,2,3),true,(694827/1000000)⟩⟩, .regular ⟨.polynomial 33,[11, 372],⟨areaIndex (1,4,9),true,(697143/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[2, 402, 392],⟨areaIndex (0,1,9),true,(377929/1000000)⟩⟩, .regular ⟨.polynomial 2,[7, 403, 5],⟨areaIndex (0,2,9),true,(107213/250000)⟩⟩,
   .regular ⟨.polynomial 36,[35, 403, 5],⟨areaIndex (0,5,9),true,(401153/1000000)⟩⟩, .regular ⟨.polynomial 37,[8, 401, 393],⟨areaIndex (1,2,3),true,(158249/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(158249/500000)⟩, ⟨areaIndex (0,5,9),true,(401153/1000000)⟩, ⟨areaIndex (0,2,9),true,(107213/250000)⟩,
   ⟨areaIndex (0,1,9),true,(377929/1000000)⟩, ⟨areaIndex (1,4,9),true,(697143/1000000)⟩, ⟨areaIndex (0,2,3),true,(694827/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(191929/1000000)⟩, ⟨areaIndex (5,8,9),true,(3589/20000)⟩, ⟨areaIndex (2,7,9),true,(9997/100000)⟩,
   ⟨areaIndex (1,2,7),true,(65249/500000)⟩, ⟨areaIndex (0,2,7),true,(117941/500000)⟩, ⟨areaIndex (2,5,7),false,(227037/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 9,[0, 13, 12, 394, 326],⟨areaIndex (1,2,7),true,(130499/1000000)⟩⟩, .regular ⟨.polynomial 18,[396, 407, 14, 60, 395, 2, 372],⟨areaIndex (3,5,7),true,(325203/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[15, 407, 380, 4, 390, 408, 370],⟨areaIndex (2,7,8),true,(47489/500000)⟩⟩, .regular ⟨.polynomial 28,[2, 405, 397],⟨areaIndex (1,2,3),true,(316499/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[392, 1, 382],⟨areaIndex (2,5,7),true,(140489/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,3,5, true⟩,[331, 3, 0, 399, 331],⟨areaIndex (3,5,7),false,(266511/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,0,1, false⟩,[368, 37, 14, 1, 426, 424, 9],⟨areaIndex (0,1,7),true,(191933/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(191933/1000000)⟩, ⟨areaIndex (3,5,7),false,(266511/500000)⟩, ⟨areaIndex (2,5,7),true,(140489/500000)⟩,
   ⟨areaIndex (1,2,3),true,(316499/1000000)⟩, ⟨areaIndex (2,7,8),true,(47489/500000)⟩, ⟨areaIndex (3,5,7),true,(325203/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(130499/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,7),true,(191933/1000000)⟩, ⟨areaIndex (0,1,9),true,(377929/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(694827/1000000)⟩, ⟨areaIndex (0,3,5),false,(393053/500000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,9),true,(320101/1000000)⟩, ⟨areaIndex (0,5,9),true,(401153/1000000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(316499/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,9),true,(697143/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(151199/500000)⟩,
   ⟨areaIndex (2,5,7),true,(140489/500000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (3,5,7),false,(266511/500000)⟩,
   ⟨areaIndex (5,7,8),true,(93/1000)⟩]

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
  have hsub : exported.all (state30.contains) = true := by decide +kernel
  intro e he
  exact hb31 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSHA.RmmmpmpmmStage1
