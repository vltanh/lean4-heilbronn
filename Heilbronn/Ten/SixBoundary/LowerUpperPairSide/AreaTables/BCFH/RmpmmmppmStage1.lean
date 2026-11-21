module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmpmmmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((330623/1000000),(139267/200000)), ((27787/200000),(60229/200000)), ((613801/1000000),(10717/12500)), ((629457/1000000),(775559/1000000)), ((613801/1000000),(10717/12500)), ((39643/62500),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((225739/500000),(178589/250000)), ((173501/1000000),(16411/40000)), ((354109/1000000),(702923/1000000)), ((180853/250000),(450957/500000)), ((49647/62500),(1)), ((64643/500000),(403739/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) false, Bracket.fact (7,8,9) false,
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) true,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) true, Bracket.fact (1,5,7) false,
   Bracket.fact (1,5,8) false, Bracket.fact (4,7,9) true, Bracket.fact (4,8,9) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,3,7) false,
   Bracket.fact (0,3,8) true, Bracket.fact (0,4,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (3,5,8) false, Bracket.fact (0,7,9) true, Bracket.fact (1,4,8) true,
   Bracket.fact (1,7,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,8,9) false, Bracket.fact (5,8,9) false, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,4,5),false,(4623173827/12500000000)⟩, ⟨areaIndex (2,4,5),false,(10717/12500)⟩, ⟨areaIndex (1,4,5),false,(10717/12500)⟩,
   ⟨areaIndex (1,3,9),false,(111296612149/200000000000)⟩, ⟨areaIndex (1,3,4),false,(281078636119/500000000000)⟩, ⟨areaIndex (1,2,4),false,(28737/40000)⟩,
   ⟨areaIndex (1,2,3),false,(22287238983/40000000000)⟩, ⟨areaIndex (0,3,4),false,(242976195983/500000000000)⟩, ⟨areaIndex (0,2,9),false,(129184820651/250000000000)⟩,
   ⟨areaIndex (0,2,4),false,(10717/12500)⟩, ⟨areaIndex (0,2,3),false,(2388307777/3125000000)⟩, ⟨areaIndex (0,1,9),false,(32784158737/50000000000)⟩,
   ⟨areaIndex (0,1,4),false,(27538278881/40000000000)⟩, ⟨areaIndex (0,1,3),false,(18004822787/25000000000)⟩, ⟨areaIndex (0,1,2),false,(4002115779/8000000000)⟩,
   ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(200398938389/1000000000000)⟩, ⟨areaIndex (2,3,5),true,(7876826173/12500000000)⟩,
   ⟨areaIndex (2,3,4),true,(1783/12500)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(175884557043/500000000000)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(13754275169/31250000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(126566633701/200000000000)⟩, ⟨areaIndex (1,3,4),true,(53495490163/200000000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,8),true,(56760545173/500000000000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(347/500)⟩, ⟨areaIndex (0,2,3),true,(257023804017/500000000000)⟩, ⟨areaIndex (0,1,8),true,(85824359811/500000000000)⟩,
   ⟨areaIndex (0,1,7),true,(12744063263/125000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(37214150179/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(6460704043/62500000000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (4623173827/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (10717/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (10717/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (111296612149/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (281078636119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (28737/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (22287238983/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (242976195983/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (129184820651/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (10717/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2388307777/3125000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true false
      [((1),[1, 13]), ((-1),[0, 1]), ((1),[0, 12])] (32784158737/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (27538278881/40000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (18004822787/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true false
      [((-1),[0, 1]), ((1),[0, 2])] (4002115779/8000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (200398938389/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (7876826173/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (1783/12500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,9) false true
      [((-1),[1, 13]), ((-1),[5, 12]), ((1),[1, 5])] (175884557043/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,4,5) true true
      [((-1),[4, 5]), ((1),[1, 5]), ((-1),[1])] (13754275169/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (126566633701/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (53495490163/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,7,8) true true
      [((-1),[8, 11]), ((1),[0, 8]), ((1),[9, 10]), ((-1),[0, 10])] (56760545173/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (257023804017/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (85824359811/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (12744063263/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (37214150179/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,2) true true
      [((1),[0, 1]), ((-1),[0, 2])] (6460704043/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,1,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,1,9) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (0,2,4) 8

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (0,4,7) 8

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .fan (2,4,5) 8

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .fan (3,4,5) 8

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨1,0,3,7,9⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨2,0,4,7,8⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨3,0,1,4,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨3,1,2,5,7⟩

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .plucker ⟨3,1,4,5,8⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨5,0,2,3,4⟩

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .plucker ⟨5,1,3,4,8⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨5,2,3,4,8⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 1 7 0 2 3 4

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 1 7 3 4 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 5 0 1 4 8

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 3 5 0 4 7 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 3 8 0 2 4 5

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .six 7 9 0 1 3 5

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,1,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,4,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (1,2,3,7)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (1,2,7,8)

def clause28 : Clause := [(relation28.index facts false).getD []]

def relation29 : Relation := .affine (1,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,5,7,9)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (4,5,7,8)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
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

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,4)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (1,2,3) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (1,2,8) 7

def clause41 : Clause := [(relation41.index facts true).getD []]

def relation42 : Relation := .fan (1,3,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause45 : Clause := [(relation45.index facts true).getD []]

def relation46 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .plucker ⟨3,1,2,5,8⟩

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .plucker ⟨4,0,1,2,8⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨5,0,2,3,8⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 2 4 0 3 5 8

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 2 5 1 3 4 7

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 2 5 1 3 7 8

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .affine (1,3,5,7)

def clause56 : Clause := [(relation56.index facts false).getD []]

def terms57 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause57 : Clause := [(terms57.index facts).getD []]

theorem clause57_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause57).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms57 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms57,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation58 : Relation := .fan (1,2,4) 7

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨2,0,4,5,7⟩

def clause59 : Clause := [(relation59.index facts false).getD []]

def relation60 : Relation := .six 2 4 1 3 5 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .affine (0,2,7,8)

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause62 : Clause := [(relation62.index facts false).getD []]

def relation63 : Relation := .plucker ⟨4,0,2,5,8⟩

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .affine (3,4,5,8)

def clause64 : Clause := [(relation64.index facts true).getD []]

def relation65 : Relation := .six 0 4 1 2 5 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .six 1 8 2 3 4 5

def clause66 : Clause := [(relation66.index facts false).getD []]

def relation67 : Relation := .plucker ⟨5,0,1,2,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hbox hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 false (by decide) (by decide +kernel),
   clause57_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[50, 44, 33],⟨areaIndex (0,1,4),true,(22353/62500)⟩⟩, .regular ⟨.polynomial 1,[52, 42, 32],⟨areaIndex (0,1,9),true,(17997/62500)⟩⟩,
   .regular ⟨.polynomial 2,[11, 46, 27],⟨areaIndex (0,2,8),false,(2098/3125)⟩⟩, .regular ⟨.polynomial 3,[47, 45, 18],⟨areaIndex (0,4,7),true,(299521/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[5, 29, 20],⟨areaIndex (2,5,8),false,(2098/3125)⟩⟩, .regular ⟨.polynomial 5,[5, 25, 23],⟨areaIndex (4,5,8),false,(91927/500000)⟩⟩,
   .regular ⟨.polynomial 6,[60, 51, 58, 54, 18],⟨areaIndex (0,2,5),true,(1683/15625)⟩⟩, .regular ⟨.polynomial 7,[60, 38, 5, 43, 10],⟨areaIndex (0,1,7),true,(22063/200000)⟩⟩,
   .regular ⟨.polynomial 8,[45, 39, 44, 40, 11],⟨areaIndex (1,5,7),true,(164547/1000000)⟩⟩, .regular ⟨.polynomial 9,[57, 32, 56, 34, 6],⟨areaIndex (2,4,7),true,(109019/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[39, 33, 38, 34, 5],⟨areaIndex (2,3,7),true,(115051/1000000)⟩⟩, .regular ⟨.polynomial 11,[64, 30, 57, 46, 15],⟨areaIndex (0,3,9),true,(200033/1000000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(200033/1000000)⟩, ⟨areaIndex (2,3,7),true,(115051/1000000)⟩, ⟨areaIndex (2,4,7),true,(109019/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(164547/1000000)⟩, ⟨areaIndex (0,1,7),true,(22063/200000)⟩, ⟨areaIndex (0,2,5),true,(1683/15625)⟩,
   ⟨areaIndex (4,5,8),false,(91927/500000)⟩, ⟨areaIndex (2,5,8),false,(2098/3125)⟩, ⟨areaIndex (0,4,7),true,(299521/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(2098/3125)⟩, ⟨areaIndex (0,1,9),true,(17997/62500)⟩, ⟨areaIndex (0,1,4),true,(22353/62500)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[49, 1, 48, 41, 18],⟨areaIndex (3,5,7),true,(4717/20000)⟩⟩, .regular ⟨.polynomial 13,[51, 31, 50, 33, 13],⟨areaIndex (1,3,8),true,(226383/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[7, 35, 59, 43, 15],⟨areaIndex (0,3,5),true,(25851/250000)⟩⟩, .regular ⟨.polynomial 15,[52, 31, 49, 33, 15],⟨areaIndex (1,5,8),true,(134899/500000)⟩⟩,
   .regular ⟨.polynomial 16,[45, 32, 42, 34, 16],⟨areaIndex (2,5,8),true,(332957/1000000)⟩⟩, .regular ⟨.polynomial 17,[41, 3, 40, 54, 0, 53, 23],⟨areaIndex (5,7,8),true,(198987/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[48, 10, 64, 58, 66, 54, 28],⟨areaIndex (1,4,7),true,(13899/100000)⟩⟩, .regular ⟨.polynomial 19,[35, 55, 37, 0, 39, 10, 19],⟨areaIndex (1,7,8),true,(99709/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[19, 38, 53, 5, 64, 57, 20],⟨areaIndex (0,1,8),true,(137529/500000)⟩⟩, .regular ⟨.polynomial 21,[17, 39, 36, 6, 65, 8, 21],⟨areaIndex (0,7,8),true,(8031/50000)⟩⟩,
   .regular ⟨.polynomial 22,[70, 40, 67, 50, 15, 42, 23],⟨areaIndex (0,3,8),true,(108701/1000000)⟩⟩, .regular ⟨.polynomial 23,[60, 64, 8, 54, 75, 40, 36],⟨areaIndex (5,7,9),true,(107081/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(107081/1000000)⟩, ⟨areaIndex (0,3,8),true,(108701/1000000)⟩, ⟨areaIndex (0,7,8),true,(8031/50000)⟩,
   ⟨areaIndex (0,1,8),true,(137529/500000)⟩, ⟨areaIndex (1,7,8),true,(99709/1000000)⟩, ⟨areaIndex (1,4,7),true,(13899/100000)⟩,
   ⟨areaIndex (5,7,8),true,(198987/1000000)⟩, ⟨areaIndex (2,5,8),true,(332957/1000000)⟩, ⟨areaIndex (1,5,8),true,(134899/500000)⟩,
   ⟨areaIndex (0,3,5),true,(25851/250000)⟩, ⟨areaIndex (1,3,8),true,(226383/1000000)⟩, ⟨areaIndex (3,5,7),true,(4717/20000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[3, 68, 57],⟨areaIndex (0,1,4),true,(230529/500000)⟩⟩, .regular ⟨.polynomial 25,[2, 69, 45],⟨areaIndex (0,3,4),true,(294701/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[66, 62, 15],⟨areaIndex (1,2,3),true,(301051/1000000)⟩⟩, .regular ⟨.polynomial 27,[67, 8, 17],⟨areaIndex (1,2,4),true,(341009/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[68, 8, 51],⟨areaIndex (1,2,8),true,(285709/1000000)⟩⟩, .regular ⟨.polynomial 29,[62, 13, 45],⟨areaIndex (1,4,5),true,(227899/500000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 53, 12],⟨areaIndex (2,5,8),true,(384987/1000000)⟩⟩, .regular ⟨.polynomial 31,[55, 53, 7],⟨areaIndex (2,5,9),true,(293081/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 47, 14],⟨areaIndex (4,5,7),true,(384987/1000000)⟩⟩, .regular ⟨.polynomial 33,[7],⟨areaIndex (0,1,3),false,(705299/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(706919/1000000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(301051/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(301051/1000000)⟩, ⟨areaIndex (4,5,9),false,(706919/1000000)⟩, ⟨areaIndex (0,1,3),false,(705299/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(384987/1000000)⟩, ⟨areaIndex (2,5,9),true,(293081/1000000)⟩, ⟨areaIndex (2,5,8),true,(384987/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(227899/500000)⟩, ⟨areaIndex (1,2,8),true,(285709/1000000)⟩, ⟨areaIndex (1,2,4),true,(341009/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(301051/1000000)⟩, ⟨areaIndex (0,3,4),true,(294701/1000000)⟩, ⟨areaIndex (0,1,4),true,(230529/500000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[57],⟨areaIndex (2,3,5),false,(721/1000)⟩⟩, .regular ⟨.polynomial 37,[63],⟨areaIndex (2,3,4),false,(153/500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,0,2, true⟩,[50, 71, 82, 17, 92, 47],⟨areaIndex (0,2,8),false,(152941/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,1,2, true⟩,[51, 72, 83, 18, 53, 44],⟨areaIndex (1,2,8),false,(591907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,1,5, false⟩,[52, 73, 84, 19, 92, 42],⟨areaIndex (1,5,8),false,(122633/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[53, 74, 85, 20, 90, 14, 71],⟨areaIndex (2,3,8),true,(21421/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[54, 75, 86, 21, 90, 14],⟨areaIndex (2,4,8),true,(139813/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[55, 76, 87, 22, 36, 7, 44],⟨areaIndex (2,5,8),false,(57051/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[56, 77, 88, 23, 32, 79, 63],⟨areaIndex (3,8,9),true,(16573/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[56, 76, 86, 37, 19, 83, 64],⟨areaIndex (3,4,7),true,(29271/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,8), 7,2,4, false⟩,[7, 69, 24, 93, 94, 3],⟨areaIndex (2,4,7),true,(25351/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,9), 7,3,8, false⟩,[55, 69, 88, 94, 24, 5, 2],⟨areaIndex (3,7,8),true,(32997/250000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(32997/250000)⟩, ⟨areaIndex (2,4,7),true,(25351/200000)⟩, ⟨areaIndex (3,4,7),true,(29271/200000)⟩,
   ⟨areaIndex (3,8,9),true,(16573/125000)⟩, ⟨areaIndex (2,5,8),false,(57051/100000)⟩, ⟨areaIndex (2,4,8),true,(139813/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(21421/100000)⟩, ⟨areaIndex (1,5,8),false,(122633/200000)⟩, ⟨areaIndex (1,2,8),false,(591907/1000000)⟩,
   ⟨areaIndex (0,2,8),false,(152941/250000)⟩, ⟨areaIndex (2,3,4),false,(153/500)⟩, ⟨areaIndex (2,3,5),false,(721/1000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[55, 68, 92, 25, 40, 84, 29],⟨areaIndex (1,7,8),true,(106601/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[55, 38, 85, 89, 82, 6, 69],⟨areaIndex (4,7,8),true,(100813/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[10, 73, 1, 90, 85, 77, 5],⟨areaIndex (3,7,9),true,(128443/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,0,1, false⟩,[52, 18, 75, 4, 105, 26, 103],⟨areaIndex (0,1,7),true,(137581/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,1,5, true⟩,[53, 19, 76, 5, 16, 22],⟨areaIndex (1,5,7),true,(11539/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 35, 76, 77, 17, 24],⟨areaIndex (1,2,7),true,(2989/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 36, 77, 78, 83, 12],⟨areaIndex (2,3,7),true,(3441/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[11, 37, 78, 79, 18, 73],⟨areaIndex (3,5,7),false,(470777/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[12, 38, 79, 80, 57, 50],⟨areaIndex (4,5,7),false,(607811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[57, 73, 75, 77, 93, 38, 4],⟨areaIndex (1,7,8),true,(127603/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 40, 8, 74, 88, 87, 3],⟨areaIndex (2,3,8),true,(44193/200000)⟩⟩, .regular ⟨.polynomial 38,[82, 9],⟨areaIndex (0,2,4),true,(700663/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(700663/1000000)⟩, ⟨areaIndex (2,3,8),true,(44193/200000)⟩, ⟨areaIndex (1,7,8),true,(127603/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(607811/1000000)⟩, ⟨areaIndex (3,5,7),false,(470777/1000000)⟩, ⟨areaIndex (2,3,7),true,(3441/25000)⟩,
   ⟨areaIndex (1,2,7),true,(2989/31250)⟩, ⟨areaIndex (1,5,7),true,(11539/62500)⟩, ⟨areaIndex (0,1,7),true,(137581/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(128443/1000000)⟩, ⟨areaIndex (4,7,8),true,(100813/1000000)⟩, ⟨areaIndex (1,7,8),true,(106601/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 39,[83, 10],⟨areaIndex (2,4,5),true,(700663/1000000)⟩⟩, .regular ⟨.polynomial 40,[7, 97, 6],⟨areaIndex (1,2,3),true,(20393/62500)⟩⟩,
   .regular ⟨.polynomial 41,[8, 4, 85],⟨areaIndex (1,2,8),true,(316251/1000000)⟩⟩, .regular ⟨.polynomial 42,[99, 94, 12],⟨areaIndex (1,3,9),true,(314443/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[2, 3, 28, 94, 27],⟨areaIndex (1,2,4),true,(376643/1000000)⟩⟩, .regular ⟨.polynomial 44,[29, 88, 2, 89, 21],⟨areaIndex (1,2,7),true,(100627/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[96, 34, 93, 5, 29],⟨areaIndex (2,4,9),true,(74179/500000)⟩⟩, .regular ⟨.polynomial 10,[96, 90, 8, 91, 23],⟨areaIndex (2,3,7),true,(138741/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[7, 91, 25, 92, 24],⟨areaIndex (2,4,7),true,(137007/1000000)⟩⟩, .regular ⟨.polynomial 47,[118, 88, 43, 96, 31],⟨areaIndex (0,3,9),true,(61449/250000)⟩⟩,
   .regular ⟨.polynomial 48,[8, 88, 107, 11, 33],⟨areaIndex (1,3,8),true,(236031/1000000)⟩⟩, .regular ⟨.polynomial 49,[11, 104, 115, 6, 83],⟨areaIndex (2,4,8),true,(145527/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(145527/1000000)⟩, ⟨areaIndex (1,3,8),true,(236031/1000000)⟩, ⟨areaIndex (0,3,9),true,(61449/250000)⟩,
   ⟨areaIndex (2,4,7),true,(137007/1000000)⟩, ⟨areaIndex (2,3,7),true,(138741/1000000)⟩, ⟨areaIndex (2,4,9),true,(74179/500000)⟩,
   ⟨areaIndex (1,2,7),true,(100627/1000000)⟩, ⟨areaIndex (1,2,4),true,(376643/1000000)⟩, ⟨areaIndex (1,3,9),true,(314443/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(316251/1000000)⟩, ⟨areaIndex (1,2,3),true,(20393/62500)⟩, ⟨areaIndex (2,4,5),true,(700663/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[11, 91, 5, 93, 37],⟨areaIndex (2,3,4),true,(150729/1000000)⟩⟩, .regular ⟨.polynomial 51,[125, 12, 118, 37, 75],⟨areaIndex (0,2,5),true,(54329/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 92, 117, 103, 30],⟨areaIndex (0,3,5),true,(120433/1000000)⟩⟩, .regular ⟨.polynomial 17,[99, 4, 98, 112, 44, 111, 81],⟨areaIndex (5,7,8),true,(104641/500000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 4, 94, 16, 119, 3, 77],⟨areaIndex (0,3,8),true,(56397/500000)⟩⟩, .regular ⟨.polynomial 54,[115, 101, 31, 41, 113, 16, 40],⟨areaIndex (1,4,7),true,(46497/250000)⟩⟩,
   .regular ⟨.polynomial 55,[114, 47, 30, 42, 7, 102, 41],⟨areaIndex (1,7,8),true,(67607/500000)⟩⟩, .regular ⟨.polynomial 20,[54, 97, 112, 4, 123, 116, 79],⟨areaIndex (0,1,8),true,(152671/500000)⟩⟩,
   .regular ⟨.polynomial 23,[117, 121, 5, 111, 132, 29, 46],⟨areaIndex (5,7,9),true,(116261/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 125, 114],⟨areaIndex (0,1,4),true,(245671/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 126, 102],⟨areaIndex (0,3,4),true,(149397/500000)⟩⟩, .regular ⟨.polynomial 26,[17, 119, 15],⟨areaIndex (1,2,3),true,(20773/62500)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(20773/62500)⟩, ⟨areaIndex (0,3,4),true,(149397/500000)⟩, ⟨areaIndex (0,1,4),true,(245671/500000)⟩,
   ⟨areaIndex (5,7,9),true,(116261/1000000)⟩, ⟨areaIndex (0,1,8),true,(152671/500000)⟩, ⟨areaIndex (1,7,8),true,(67607/500000)⟩,
   ⟨areaIndex (1,4,7),true,(46497/250000)⟩, ⟨areaIndex (0,3,8),true,(56397/500000)⟩, ⟨areaIndex (5,7,8),true,(104641/500000)⟩,
   ⟨areaIndex (0,3,5),true,(120433/1000000)⟩, ⟨areaIndex (0,2,5),true,(54329/500000)⟩, ⟨areaIndex (2,3,4),true,(150729/1000000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 27,[18, 6, 15],⟨areaIndex (1,2,4),true,(211811/500000)⟩⟩, .regular ⟨.polynomial 28,[19, 6, 108],⟨areaIndex (1,2,8),true,(328841/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[123, 122, 30],⟨areaIndex (1,5,7),true,(15941/62500)⟩⟩, .regular ⟨.polynomial 30,[111, 110, 11],⟨areaIndex (2,5,8),true,(197641/500000)⟩⟩,
   .regular ⟨.polynomial 31,[112, 110, 7],⟨areaIndex (2,5,9),true,(302261/1000000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(350603/500000)⟩⟩,
   .regular ⟨.polynomial 57,[8],⟨areaIndex (1,3,4),false,(254329/500000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(697739/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(20773/62500)⟩⟩, .regular ⟨.polynomial 37,[20],⟨areaIndex (2,4,5),false,(849271/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[106, 127, 138, 14, 143, 10, 21],⟨areaIndex (2,3,8),true,(28043/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[107, 128, 139, 15, 35, 10],⟨areaIndex (2,4,8),true,(151873/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(151873/1000000)⟩, ⟨areaIndex (2,3,8),true,(28043/125000)⟩, ⟨areaIndex (2,4,5),false,(849271/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(20773/62500)⟩, ⟨areaIndex (4,5,9),false,(697739/1000000)⟩, ⟨areaIndex (1,3,4),false,(254329/500000)⟩,
   ⟨areaIndex (0,1,3),false,(350603/500000)⟩, ⟨areaIndex (2,5,9),true,(302261/1000000)⟩, ⟨areaIndex (2,5,8),true,(197641/500000)⟩,
   ⟨areaIndex (1,5,7),true,(15941/62500)⟩, ⟨areaIndex (1,2,8),true,(328841/1000000)⟩, ⟨areaIndex (1,2,4),true,(211811/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[108, 129, 140, 16, 22, 3, 2],⟨areaIndex (2,5,8),false,(560249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[109, 130, 141, 17, 27, 33, 116],⟨areaIndex (3,8,9),true,(143553/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,9), 7,3,4, false⟩,[109, 129, 139, 46, 15, 136, 117],⟨areaIndex (3,4,7),true,(18367/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[105, 31, 135, 33, 17, 39, 16],⟨areaIndex (0,4,7),true,(51727/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[106, 32, 136, 34, 133, 4, 120],⟨areaIndex (4,7,8),true,(51413/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[61, 124, 22, 35, 37, 128, 3],⟨areaIndex (3,7,9),true,(136387/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 26, 125, 126, 9, 16],⟨areaIndex (1,2,7),true,(109759/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 27, 126, 127, 132, 8],⟨areaIndex (2,3,7),true,(141843/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 28, 127, 128, 43, 8],⟨areaIndex (2,4,7),true,(70759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[8, 29, 128, 129, 68, 123],⟨areaIndex (3,5,7),false,(233097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 30, 129, 130, 12, 100],⟨areaIndex (4,5,7),false,(597837/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[107, 123, 125, 127, 143, 29, 20],⟨areaIndex (1,7,8),true,(15713/100000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(15713/100000)⟩, ⟨areaIndex (4,5,7),false,(597837/1000000)⟩, ⟨areaIndex (3,5,7),false,(233097/500000)⟩,
   ⟨areaIndex (2,4,7),true,(70759/500000)⟩, ⟨areaIndex (2,3,7),true,(141843/1000000)⟩, ⟨areaIndex (1,2,7),true,(109759/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(136387/1000000)⟩, ⟨areaIndex (4,7,8),true,(51413/500000)⟩, ⟨areaIndex (0,4,7),true,(51727/125000)⟩,
   ⟨areaIndex (3,4,7),true,(18367/125000)⟩, ⟨areaIndex (3,8,9),true,(143553/1000000)⟩, ⟨areaIndex (2,5,8),false,(560249/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 32, 7, 124, 35, 137, 4],⟨areaIndex (2,3,8),true,(11447/50000)⟩⟩, .regular ⟨.polynomial 38,[132, 8],⟨areaIndex (0,2,4),true,(175669/250000)⟩⟩,
   .regular ⟨.polynomial 39,[133, 9],⟨areaIndex (2,4,5),true,(175669/250000)⟩⟩, .regular ⟨.polynomial 40,[8, 147, 7],⟨areaIndex (1,2,3),true,(172301/500000)⟩⟩,
   .regular ⟨.polynomial 58,[9, 34, 7],⟨areaIndex (1,2,4),true,(87453/200000)⟩⟩, .regular ⟨.polynomial 41,[10, 5, 136],⟨areaIndex (1,2,8),true,(359889/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[150, 145, 12],⟨areaIndex (1,3,9),true,(322387/1000000)⟩⟩, .regular ⟨.polynomial 6,[169, 160, 167, 5, 127],⟨areaIndex (0,2,5),true,(27221/250000)⟩⟩,
   .regular ⟨.polynomial 59,[6, 140, 0, 11, 22],⟨areaIndex (0,2,7),true,(9509/100000)⟩⟩, .regular ⟨.polynomial 44,[24, 140, 3, 141, 20],⟨areaIndex (1,2,7),true,(114913/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[45, 29, 145, 7, 81],⟨areaIndex (2,4,9),true,(6153/40000)⟩⟩, .regular ⟨.polynomial 10,[148, 142, 10, 143, 22],⟨areaIndex (2,3,7),true,(71303/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(71303/500000)⟩, ⟨areaIndex (2,4,9),true,(6153/40000)⟩, ⟨areaIndex (1,2,7),true,(114913/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(9509/100000)⟩, ⟨areaIndex (0,2,5),true,(27221/250000)⟩, ⟨areaIndex (1,3,9),true,(322387/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(359889/1000000)⟩, ⟨areaIndex (1,2,4),true,(87453/200000)⟩, ⟨areaIndex (1,2,3),true,(172301/500000)⟩,
   ⟨areaIndex (2,4,5),true,(175669/250000)⟩, ⟨areaIndex (0,2,4),true,(175669/250000)⟩, ⟨areaIndex (2,3,8),true,(11447/50000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 46,[9, 143, 24, 144, 23],⟨areaIndex (2,4,7),true,(141853/1000000)⟩⟩, .regular ⟨.polynomial 11,[174, 140, 38, 6, 30],⟨areaIndex (0,3,9),true,(51483/200000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 140, 159, 13, 85],⟨areaIndex (1,3,8),true,(245393/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 156, 167, 10, 135],⟨areaIndex (2,4,8),true,(38497/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 143, 5, 145, 32],⟨areaIndex (2,3,4),true,(77583/500000)⟩⟩, .regular ⟨.polynomial 51,[177, 14, 170, 32, 127],⟨areaIndex (0,2,5),true,(112273/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 144, 169, 155, 29],⟨areaIndex (0,3,5),true,(123239/1000000)⟩⟩, .regular ⟨.polynomial 17,[151, 4, 150, 164, 39, 163, 133],⟨areaIndex (5,7,8),true,(212563/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[1, 4, 146, 18, 171, 3, 34],⟨areaIndex (0,3,8),true,(29071/250000)⟩⟩, .regular ⟨.polynomial 60,[166, 8, 42, 4, 165, 18, 134],⟨areaIndex (3,5,7),true,(271001/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[168, 154, 31, 37, 166, 19, 93],⟨areaIndex (1,4,7),true,(24109/125000)⟩⟩, .regular ⟨.polynomial 20,[49, 149, 164, 4, 175, 168, 131],⟨areaIndex (0,1,8),true,(313663/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(313663/1000000)⟩, ⟨areaIndex (1,4,7),true,(24109/125000)⟩, ⟨areaIndex (3,5,7),true,(271001/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(29071/250000)⟩, ⟨areaIndex (5,7,8),true,(212563/1000000)⟩, ⟨areaIndex (0,3,5),true,(123239/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(112273/1000000)⟩, ⟨areaIndex (2,3,4),true,(77583/500000)⟩, ⟨areaIndex (2,4,8),true,(38497/250000)⟩,
   ⟨areaIndex (1,3,8),true,(245393/1000000)⟩, ⟨areaIndex (0,3,9),true,(51483/200000)⟩, ⟨areaIndex (2,4,7),true,(141853/1000000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[32, 150, 31, 5, 176, 2, 132],⟨areaIndex (0,7,8),true,(10323/50000)⟩⟩, .regular ⟨.polynomial 23,[170, 174, 6, 164, 185, 31, 43],⟨areaIndex (5,7,9),true,(23673/200000)⟩⟩,
   .regular ⟨.polynomial 24,[2, 178, 167],⟨areaIndex (0,1,4),true,(499663/1000000)⟩⟩, .regular ⟨.polynomial 61,[18, 2, 158],⟨areaIndex (0,2,8),true,(7891/20000)⟩⟩,
   .regular ⟨.polynomial 25,[7, 180, 156],⟨areaIndex (0,3,4),true,(75571/250000)⟩⟩, .regular ⟨.polynomial 26,[19, 173, 17],⟨areaIndex (1,2,3),true,(350519/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 7, 17],⟨areaIndex (1,2,4),true,(224819/500000)⟩⟩, .regular ⟨.polynomial 28,[21, 31, 162],⟨areaIndex (1,2,8),true,(365043/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[177, 176, 34],⟨areaIndex (1,5,7),true,(259639/1000000)⟩⟩, .regular ⟨.polynomial 30,[165, 164, 13],⟨areaIndex (2,5,8),true,(398563/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[166, 164, 8],⟨areaIndex (2,5,9),true,(60873/200000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(174429/250000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(174429/250000)⟩, ⟨areaIndex (2,5,9),true,(60873/200000)⟩, ⟨areaIndex (2,5,8),true,(398563/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(259639/1000000)⟩, ⟨areaIndex (1,2,8),true,(365043/1000000)⟩, ⟨areaIndex (1,2,4),true,(224819/500000)⟩,
   ⟨areaIndex (1,2,3),true,(350519/1000000)⟩, ⟨areaIndex (0,3,4),true,(75571/250000)⟩, ⟨areaIndex (0,2,8),true,(7891/20000)⟩,
   ⟨areaIndex (0,1,4),true,(499663/1000000)⟩, ⟨areaIndex (5,7,9),true,(23673/200000)⟩, ⟨areaIndex (0,7,8),true,(10323/50000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(500337/1000000)⟩⟩, .regular ⟨.polynomial 34,[2],⟨areaIndex (4,5,9),false,(139127/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(350519/1000000)⟩⟩, .regular ⟨.polynomial 37,[22],⟨areaIndex (2,4,5),false,(422417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[160, 181, 192, 16, 197, 10, 23],⟨areaIndex (2,3,8),true,(115017/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[161, 182, 193, 17, 39, 10],⟨areaIndex (2,4,8),true,(155659/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[162, 183, 194, 18, 24, 3, 2],⟨areaIndex (2,5,8),false,(55407/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[163, 184, 195, 19, 29, 36, 170],⟨areaIndex (3,8,9),true,(36549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[161, 2, 196, 16, 197, 41],⟨areaIndex (4,5,8),true,(18621/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[159, 33, 189, 35, 21, 17, 24],⟨areaIndex (0,7,8),true,(213247/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[160, 34, 190, 36, 187, 4, 174],⟨areaIndex (4,7,8),true,(51729/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[115, 178, 47, 37, 40, 182, 3],⟨areaIndex (3,7,9),true,(17421/125000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(17421/125000)⟩, ⟨areaIndex (4,7,8),true,(51729/500000)⟩, ⟨areaIndex (0,7,8),true,(213247/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(18621/200000)⟩, ⟨areaIndex (3,8,9),true,(36549/250000)⟩, ⟨areaIndex (2,5,8),false,(55407/100000)⟩,
   ⟨areaIndex (2,4,8),true,(155659/1000000)⟩, ⟨areaIndex (2,3,8),true,(115017/500000)⟩, ⟨areaIndex (2,4,5),false,(422417/500000)⟩,
   ⟨areaIndex (1,2,5),true,(350519/1000000)⟩, ⟨areaIndex (4,5,9),false,(139127/200000)⟩, ⟨areaIndex (1,3,4),false,(500337/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 28, 179, 180, 9, 16],⟨areaIndex (1,2,7),true,(60053/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 29, 180, 181, 186, 8],⟨areaIndex (2,3,7),true,(7219/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 30, 181, 182, 47, 8],⟨areaIndex (2,4,7),true,(14407/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 31, 182, 183, 34, 180, 179],⟨areaIndex (3,4,7),true,(148069/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 32, 183, 184, 123, 178],⟨areaIndex (3,5,7),false,(463353/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 33, 184, 185, 13, 155],⟨areaIndex (4,5,7),false,(118417/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[162, 9, 180, 182, 24, 23, 15],⟨areaIndex (1,2,8),true,(187721/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[163, 10, 181, 183, 199, 32, 22],⟨areaIndex (1,7,8),true,(80007/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 36, 9, 11, 39, 193, 6],⟨areaIndex (2,3,8),true,(58283/250000)⟩⟩, .regular ⟨.polynomial 38,[188, 10],⟨areaIndex (0,2,4),true,(175827/250000)⟩⟩,
   .regular ⟨.polynomial 39,[189, 11],⟨areaIndex (2,4,5),true,(175827/250000)⟩⟩, .regular ⟨.polynomial 40,[10, 203, 9],⟨areaIndex (1,2,3),true,(178743/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(178743/500000)⟩, ⟨areaIndex (2,4,5),true,(175827/250000)⟩, ⟨areaIndex (0,2,4),true,(175827/250000)⟩,
   ⟨areaIndex (2,3,8),true,(58283/250000)⟩, ⟨areaIndex (1,7,8),true,(80007/500000)⟩, ⟨areaIndex (1,2,8),true,(187721/500000)⟩,
   ⟨areaIndex (4,5,7),false,(118417/200000)⟩, ⟨areaIndex (3,5,7),false,(463353/1000000)⟩, ⟨areaIndex (3,4,7),true,(148069/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(14407/100000)⟩, ⟨areaIndex (2,3,7),true,(7219/50000)⟩, ⟨areaIndex (1,2,7),true,(60053/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 58,[11, 37, 9],⟨areaIndex (1,2,4),true,(57131/125000)⟩⟩, .regular ⟨.polynomial 42,[205, 200, 13],⟨areaIndex (1,3,9),true,(40671/125000)⟩⟩,
   .regular ⟨.polynomial 5,[190, 188, 17],⟨areaIndex (3,4,5),true,(55821/200000)⟩⟩, .regular ⟨.polynomial 59,[5, 195, 45, 12, 23],⟨areaIndex (0,2,7),true,(48283/500000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 195, 9, 196, 21],⟨areaIndex (1,2,7),true,(121851/1000000)⟩⟩, .regular ⟨.polynomial 45,[48, 30, 200, 6, 136],⟨areaIndex (2,4,9),true,(7811/50000)⟩⟩,
   .regular ⟨.polynomial 10,[203, 197, 9, 198, 23],⟨areaIndex (2,3,7),true,(1449/10000)⟩⟩, .regular ⟨.polynomial 46,[8, 198, 25, 199, 24],⟨areaIndex (2,4,7),true,(9011/62500)⟩⟩,
   .regular ⟨.polynomial 11,[229, 195, 39, 6, 31],⟨areaIndex (0,3,9),true,(132873/500000)⟩⟩, .regular ⟨.polynomial 62,[9, 6, 214, 52, 140],⟨areaIndex (1,3,4),true,(274577/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[10, 196, 215, 13, 141],⟨areaIndex (1,3,8),true,(125367/500000)⟩⟩, .regular ⟨.polynomial 49,[13, 212, 223, 10, 191],⟨areaIndex (2,4,8),true,(78373/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(78373/500000)⟩, ⟨areaIndex (1,3,8),true,(125367/500000)⟩, ⟨areaIndex (1,3,4),true,(274577/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(132873/500000)⟩, ⟨areaIndex (2,4,7),true,(9011/62500)⟩, ⟨areaIndex (2,3,7),true,(1449/10000)⟩,
   ⟨areaIndex (2,4,9),true,(7811/50000)⟩, ⟨areaIndex (1,2,7),true,(121851/1000000)⟩, ⟨areaIndex (0,2,7),true,(48283/500000)⟩,
   ⟨areaIndex (3,4,5),true,(55821/200000)⟩, ⟨areaIndex (1,3,9),true,(40671/125000)⟩, ⟨areaIndex (1,2,4),true,(57131/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 63,[225, 0, 224, 13, 189],⟨areaIndex (4,5,8),true,(23323/250000)⟩⟩, .regular ⟨.polynomial 50,[14, 200, 7, 10, 35],⟨areaIndex (2,3,4),true,(4897/31250)⟩⟩,
   .regular ⟨.polynomial 51,[234, 15, 227, 35, 184],⟨areaIndex (0,2,5),true,(114311/1000000)⟩⟩, .regular ⟨.polynomial 52,[0, 201, 226, 212, 32],⟨areaIndex (0,3,5),true,(31239/250000)⟩⟩,
   .regular ⟨.polynomial 17,[208, 5, 207, 221, 42, 220, 190],⟨areaIndex (5,7,8),true,(107001/500000)⟩⟩, .regular ⟨.polynomial 53,[1, 5, 203, 19, 228, 3, 37],⟨areaIndex (0,3,8),true,(58927/500000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 210, 26, 39, 222, 19, 149],⟨areaIndex (1,4,7),true,(198119/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 205, 220, 3, 231, 224, 187],⟨areaIndex (0,1,8),true,(316187/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[225, 229, 4, 219, 240, 32, 44],⟨areaIndex (5,7,9),true,(119583/1000000)⟩⟩, .regular ⟨.polynomial 24,[1, 233, 222],⟨areaIndex (0,1,4),true,(502187/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[18, 36, 213],⟨areaIndex (0,2,8),true,(402813/1000000)⟩⟩, .regular ⟨.polynomial 25,[5, 235, 211],⟨areaIndex (0,3,4),true,(151927/500000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(151927/500000)⟩, ⟨areaIndex (0,2,8),true,(402813/1000000)⟩, ⟨areaIndex (0,1,4),true,(502187/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(119583/1000000)⟩, ⟨areaIndex (0,1,8),true,(316187/1000000)⟩, ⟨areaIndex (1,4,7),true,(198119/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(58927/500000)⟩, ⟨areaIndex (5,7,8),true,(107001/500000)⟩, ⟨areaIndex (0,3,5),true,(31239/250000)⟩,
   ⟨areaIndex (0,2,5),true,(114311/1000000)⟩, ⟨areaIndex (2,3,4),true,(4897/31250)⟩, ⟨areaIndex (4,5,8),true,(23323/250000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 26,[19, 228, 17],⟨areaIndex (1,2,3),true,(359751/1000000)⟩⟩, .regular ⟨.polynomial 27,[20, 6, 17],⟨areaIndex (1,2,4),true,(232073/500000)⟩⟩,
   .regular ⟨.polynomial 56,[231, 230, 33],⟨areaIndex (1,5,7),true,(3281/12500)⟩⟩, .regular ⟨.polynomial 30,[219, 218, 10],⟨areaIndex (2,5,8),true,(200001/500000)⟩⟩,
   .regular ⟨.polynomial 31,[220, 218, 7],⟨areaIndex (2,5,9),true,(305583/1000000)⟩⟩, .regular ⟨.polynomial 64,[217, 215, 16],⟨areaIndex (3,4,5),true,(69823/250000)⟩⟩,
   .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(348073/500000)⟩⟩, .regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(497813/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(694417/1000000)⟩⟩, .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(359751/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(180177/250000)⟩⟩, .regular ⟨.polynomial 37,[21],⟨areaIndex (2,4,5),false,(26353/31250)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(26353/31250)⟩, ⟨areaIndex (2,3,5),false,(180177/250000)⟩, ⟨areaIndex (1,2,5),true,(359751/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(694417/1000000)⟩, ⟨areaIndex (1,3,4),false,(497813/1000000)⟩, ⟨areaIndex (0,1,3),false,(348073/500000)⟩,
   ⟨areaIndex (3,4,5),true,(69823/250000)⟩, ⟨areaIndex (2,5,9),true,(305583/1000000)⟩, ⟨areaIndex (2,5,8),true,(200001/500000)⟩,
   ⟨areaIndex (1,5,7),true,(3281/12500)⟩, ⟨areaIndex (1,2,4),true,(232073/500000)⟩, ⟨areaIndex (1,2,3),true,(359751/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[216, 237, 248, 16, 38, 10],⟨areaIndex (2,4,8),true,(31541/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[217, 238, 249, 17, 22, 3, 1],⟨areaIndex (2,5,8),false,(22057/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[218, 239, 250, 18, 29, 36, 225],⟨areaIndex (3,8,9),true,(36931/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[216, 2, 251, 16, 252, 40],⟨areaIndex (4,5,8),true,(23349/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[214, 33, 244, 35, 20, 17, 22],⟨areaIndex (0,7,8),true,(43399/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[215, 34, 245, 36, 242, 4, 229],⟨areaIndex (4,7,8),true,(519/5000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[170, 233, 46, 37, 40, 237, 3],⟨areaIndex (3,7,9),true,(5631/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 26, 234, 235, 9, 48],⟨areaIndex (1,2,7),true,(123993/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 27, 235, 236, 241, 47],⟨areaIndex (2,3,7),true,(29119/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 28, 236, 237, 46, 8],⟨areaIndex (2,4,7),true,(145213/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 29, 237, 238, 32, 16, 234],⟨areaIndex (3,4,7),true,(149141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 30, 238, 239, 12, 233],⟨areaIndex (3,5,7),false,(461923/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(461923/1000000)⟩, ⟨areaIndex (3,4,7),true,(149141/1000000)⟩, ⟨areaIndex (2,4,7),true,(145213/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(29119/200000)⟩, ⟨areaIndex (1,2,7),true,(123993/1000000)⟩, ⟨areaIndex (3,7,9),true,(5631/40000)⟩,
   ⟨areaIndex (4,7,8),true,(519/5000)⟩, ⟨areaIndex (0,7,8),true,(43399/200000)⟩, ⟨areaIndex (4,5,8),true,(23349/250000)⟩,
   ⟨areaIndex (3,8,9),true,(36931/250000)⟩, ⟨areaIndex (2,5,8),false,(22057/40000)⟩, ⟨areaIndex (2,4,8),true,(31541/200000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 31, 239, 240, 12, 210],⟨areaIndex (4,5,7),false,(294927/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[217, 9, 235, 237, 24, 23, 15],⟨areaIndex (1,2,8),true,(386001/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[218, 10, 236, 238, 254, 31, 23],⟨areaIndex (1,7,8),true,(2532/15625)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 34, 9, 11, 37, 248, 6],⟨areaIndex (2,3,8),true,(117447/500000)⟩⟩,
   .regular ⟨.polynomial 38,[243, 10],⟨areaIndex (0,2,4),true,(14073/20000)⟩⟩, .regular ⟨.polynomial 39,[244, 11],⟨areaIndex (2,4,5),true,(14073/20000)⟩⟩,
   .regular ⟨.polynomial 40,[10, 258, 9],⟨areaIndex (1,2,3),true,(90647/250000)⟩⟩, .regular ⟨.polynomial 58,[11, 36, 9],⟨areaIndex (1,2,4),true,(18693/40000)⟩⟩,
   .regular ⟨.polynomial 42,[260, 255, 13],⟨areaIndex (1,3,9),true,(13071/40000)⟩⟩, .regular ⟨.polynomial 5,[245, 243, 17],⟨areaIndex (3,4,5),true,(69849/250000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 250, 43, 12, 22],⟨areaIndex (0,2,7),true,(97283/1000000)⟩⟩, .regular ⟨.polynomial 44,[25, 250, 9, 251, 21],⟨areaIndex (1,2,7),true,(62887/500000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(62887/500000)⟩, ⟨areaIndex (0,2,7),true,(97283/1000000)⟩, ⟨areaIndex (3,4,5),true,(69849/250000)⟩,
   ⟨areaIndex (1,3,9),true,(13071/40000)⟩, ⟨areaIndex (1,2,4),true,(18693/40000)⟩, ⟨areaIndex (1,2,3),true,(90647/250000)⟩,
   ⟨areaIndex (2,4,5),true,(14073/20000)⟩, ⟨areaIndex (0,2,4),true,(14073/20000)⟩, ⟨areaIndex (2,3,8),true,(117447/500000)⟩,
   ⟨areaIndex (1,7,8),true,(2532/15625)⟩, ⟨areaIndex (1,2,8),true,(386001/1000000)⟩, ⟨areaIndex (4,5,7),false,(294927/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 45,[46, 31, 255, 6, 25],⟨areaIndex (2,4,9),true,(157241/1000000)⟩⟩, .regular ⟨.polynomial 10,[258, 252, 9, 253, 23],⟨areaIndex (2,3,7),true,(36473/250000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 253, 25, 254, 24],⟨areaIndex (2,4,7),true,(14527/100000)⟩⟩, .regular ⟨.polynomial 11,[284, 250, 39, 6, 31],⟨areaIndex (0,3,9),true,(134489/500000)⟩⟩,
   .regular ⟨.polynomial 62,[9, 6, 269, 50, 29],⟨areaIndex (1,3,4),true,(278161/1000000)⟩⟩, .regular ⟨.polynomial 48,[10, 251, 270, 13, 30],⟨areaIndex (1,3,8),true,(126521/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 267, 278, 10, 246],⟨areaIndex (2,4,8),true,(7909/50000)⟩⟩, .regular ⟨.polynomial 63,[280, 0, 279, 13, 244],⟨areaIndex (4,5,8),true,(23371/250000)⟩⟩,
   .regular ⟨.polynomial 50,[14, 255, 7, 10, 35],⟨areaIndex (2,3,4),true,(157501/1000000)⟩⟩, .regular ⟨.polynomial 51,[289, 15, 282, 35, 239],⟨areaIndex (0,2,5),true,(115349/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 256, 281, 267, 32],⟨areaIndex (0,3,5),true,(12573/100000)⟩⟩, .regular ⟨.polynomial 65,[37, 283, 43, 49, 21, 284, 248],⟨areaIndex (1,5,8),true,(315189/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(315189/1000000)⟩, ⟨areaIndex (0,3,5),true,(12573/100000)⟩, ⟨areaIndex (0,2,5),true,(115349/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(157501/1000000)⟩, ⟨areaIndex (4,5,8),true,(23371/250000)⟩, ⟨areaIndex (2,4,8),true,(7909/50000)⟩,
   ⟨areaIndex (1,3,8),true,(126521/500000)⟩, ⟨areaIndex (1,3,4),true,(278161/1000000)⟩, ⟨areaIndex (0,3,9),true,(134489/500000)⟩,
   ⟨areaIndex (2,4,7),true,(14527/100000)⟩, ⟨areaIndex (2,3,7),true,(36473/250000)⟩, ⟨areaIndex (2,4,9),true,(157241/1000000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 17,[264, 6, 263, 277, 44, 276, 246],⟨areaIndex (5,7,8),true,(214627/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 1, 15, 23, 270, 274, 37],⟨areaIndex (1,3,8),true,(32031/125000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 7, 260, 21, 285, 5, 38],⟨areaIndex (0,3,8),true,(14819/125000)⟩⟩, .regular ⟨.polynomial 54,[10, 267, 28, 41, 279, 21, 40],⟨areaIndex (1,4,7),true,(100569/500000)⟩⟩,
   .regular ⟨.polynomial 20,[54, 262, 277, 5, 288, 281, 244],⟨areaIndex (0,1,8),true,(39627/125000)⟩⟩, .regular ⟨.polynomial 23,[282, 286, 6, 276, 297, 34, 46],⟨areaIndex (5,7,9),true,(7509/62500)⟩⟩,
   .regular ⟨.polynomial 24,[1, 290, 279],⟨areaIndex (0,1,4),true,(62877/125000)⟩⟩, .regular ⟨.polynomial 61,[20, 38, 270],⟨areaIndex (0,2,8),true,(203639/500000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 292, 268],⟨areaIndex (0,3,4),true,(38069/125000)⟩⟩, .regular ⟨.polynomial 26,[21, 285, 19],⟨areaIndex (1,2,3),true,(182333/500000)⟩⟩,
   .regular ⟨.polynomial 27,[22, 6, 19],⟨areaIndex (1,2,4),true,(236091/500000)⟩⟩, .regular ⟨.polynomial 56,[288, 287, 35],⟨areaIndex (1,5,7),true,(26391/100000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(26391/100000)⟩, ⟨areaIndex (1,2,4),true,(236091/500000)⟩, ⟨areaIndex (1,2,3),true,(182333/500000)⟩,
   ⟨areaIndex (0,3,4),true,(38069/125000)⟩, ⟨areaIndex (0,2,8),true,(203639/500000)⟩, ⟨areaIndex (0,1,4),true,(62877/125000)⟩,
   ⟨areaIndex (5,7,9),true,(7509/62500)⟩, ⟨areaIndex (0,1,8),true,(39627/125000)⟩, ⟨areaIndex (1,4,7),true,(100569/500000)⟩,
   ⟨areaIndex (0,3,8),true,(14819/125000)⟩, ⟨areaIndex (1,3,8),true,(32031/125000)⟩, ⟨areaIndex (5,7,8),true,(214627/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 30,[276, 275, 11],⟨areaIndex (2,5,8),true,(400627/1000000)⟩⟩, .regular ⟨.polynomial 31,[277, 275, 7],⟨areaIndex (2,5,9),true,(9567/31250)⟩⟩,
   .regular ⟨.polynomial 64,[274, 272, 18],⟨areaIndex (3,4,5),true,(69871/250000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(86931/125000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(62123/125000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(21683/31250)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(182333/500000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(180129/250000)⟩⟩,
   .regular ⟨.polynomial 37,[23],⟨areaIndex (2,4,5),false,(842499/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[273, 294, 305, 16, 40, 10],⟨areaIndex (2,4,8),true,(39709/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[274, 295, 306, 17, 24, 3, 1],⟨areaIndex (2,5,8),false,(550039/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[275, 296, 307, 18, 31, 38, 282],⟨areaIndex (3,8,9),true,(148351/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(148351/1000000)⟩, ⟨areaIndex (2,5,8),false,(550039/1000000)⟩, ⟨areaIndex (2,4,8),true,(39709/250000)⟩,
   ⟨areaIndex (2,4,5),false,(842499/1000000)⟩, ⟨areaIndex (2,3,5),false,(180129/250000)⟩, ⟨areaIndex (1,2,5),true,(182333/500000)⟩,
   ⟨areaIndex (4,5,9),false,(21683/31250)⟩, ⟨areaIndex (1,3,4),false,(62123/125000)⟩, ⟨areaIndex (0,1,3),false,(86931/125000)⟩,
   ⟨areaIndex (3,4,5),true,(69871/250000)⟩, ⟨areaIndex (2,5,9),true,(9567/31250)⟩, ⟨areaIndex (2,5,8),true,(400627/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[273, 2, 308, 16, 309, 42],⟨areaIndex (4,5,8),true,(23389/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[271, 35, 301, 37, 20, 17, 22],⟨areaIndex (0,7,8),true,(218709/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[272, 36, 302, 38, 299, 4, 286],⟨areaIndex (4,7,8),true,(25997/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[227, 290, 48, 39, 42, 294, 3],⟨areaIndex (3,7,9),true,(35373/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 27, 291, 292, 9, 50],⟨areaIndex (1,2,7),true,(126921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 28, 292, 293, 298, 49],⟨areaIndex (2,3,7),true,(7313/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 29, 293, 294, 48, 8],⟨areaIndex (2,4,7),true,(36457/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 30, 294, 295, 34, 16, 291],⟨areaIndex (3,4,7),true,(149699/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 31, 295, 296, 12, 290],⟨areaIndex (3,5,7),false,(57643/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 32, 296, 297, 12, 267],⟨areaIndex (4,5,7),false,(36793/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[274, 9, 292, 294, 24, 23, 15],⟨areaIndex (1,2,8),true,(3917/10000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[275, 10, 293, 295, 311, 31, 23],⟨areaIndex (1,7,8),true,(81583/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(81583/500000)⟩, ⟨areaIndex (1,2,8),true,(3917/10000)⟩, ⟨areaIndex (4,5,7),false,(36793/62500)⟩,
   ⟨areaIndex (3,5,7),false,(57643/125000)⟩, ⟨areaIndex (3,4,7),true,(149699/1000000)⟩, ⟨areaIndex (2,4,7),true,(36457/250000)⟩,
   ⟨areaIndex (2,3,7),true,(7313/50000)⟩, ⟨areaIndex (1,2,7),true,(126921/1000000)⟩, ⟨areaIndex (3,7,9),true,(35373/250000)⟩,
   ⟨areaIndex (4,7,8),true,(25997/250000)⟩, ⟨areaIndex (0,7,8),true,(218709/1000000)⟩, ⟨areaIndex (4,5,8),true,(23389/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 35, 9, 11, 39, 305, 6],⟨areaIndex (2,3,8),true,(235833/1000000)⟩⟩, .regular ⟨.polynomial 38,[300, 10],⟨areaIndex (0,2,4),true,(351919/500000)⟩⟩,
   .regular ⟨.polynomial 39,[301, 11],⟨areaIndex (2,4,5),true,(351919/500000)⟩⟩, .regular ⟨.polynomial 40,[10, 315, 9],⟨areaIndex (1,2,3),true,(366181/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 36, 9],⟨areaIndex (1,2,4),true,(473887/1000000)⟩⟩, .regular ⟨.polynomial 42,[317, 312, 13],⟨areaIndex (1,3,9),true,(81873/250000)⟩⟩,
   .regular ⟨.polynomial 5,[302, 300, 17],⟨areaIndex (3,4,5),true,(69889/250000)⟩⟩, .regular ⟨.polynomial 59,[5, 307, 45, 12, 22],⟨areaIndex (0,2,7),true,(97659/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[25, 307, 9, 308, 21],⟨areaIndex (1,2,7),true,(25577/200000)⟩⟩, .regular ⟨.polynomial 45,[48, 31, 312, 6, 25],⟨areaIndex (2,4,9),true,(19721/125000)⟩⟩,
   .regular ⟨.polynomial 10,[315, 309, 9, 310, 23],⟨areaIndex (2,3,7),true,(73209/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 310, 25, 311, 24],⟨areaIndex (2,4,7),true,(145859/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(145859/1000000)⟩, ⟨areaIndex (2,3,7),true,(73209/500000)⟩, ⟨areaIndex (2,4,9),true,(19721/125000)⟩,
   ⟨areaIndex (1,2,7),true,(25577/200000)⟩, ⟨areaIndex (0,2,7),true,(97659/1000000)⟩, ⟨areaIndex (3,4,5),true,(69889/250000)⟩,
   ⟨areaIndex (1,3,9),true,(81873/250000)⟩, ⟨areaIndex (1,2,4),true,(473887/1000000)⟩, ⟨areaIndex (1,2,3),true,(366181/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(351919/500000)⟩, ⟨areaIndex (0,2,4),true,(351919/500000)⟩, ⟨areaIndex (2,3,8),true,(235833/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 11,[341, 307, 39, 6, 31],⟨areaIndex (0,3,9),true,(10813/40000)⟩⟩, .regular ⟨.polynomial 62,[9, 6, 326, 52, 29],⟨areaIndex (1,3,4),true,(28041/100000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 323, 334, 9, 302],⟨areaIndex (2,4,8),true,(39773/250000)⟩⟩, .regular ⟨.polynomial 63,[336, 0, 335, 12, 300],⟨areaIndex (4,5,8),true,(23401/250000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 311, 6, 9, 34],⟨areaIndex (2,3,4),true,(78951/500000)⟩⟩, .regular ⟨.polynomial 67,[345, 40, 336, 34, 252],⟨areaIndex (0,2,5),true,(116073/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 312, 337, 323, 31],⟨areaIndex (0,3,5),true,(126169/1000000)⟩⟩, .regular ⟨.polynomial 65,[36, 339, 42, 48, 20, 340, 304],⟨areaIndex (1,5,8),true,(158547/500000)⟩⟩,
   .regular ⟨.polynomial 17,[320, 54, 319, 333, 43, 332, 302],⟨areaIndex (5,7,8),true,(215267/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 1, 14, 22, 326, 330, 36],⟨areaIndex (1,3,8),true,(129481/500000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 7, 316, 20, 341, 5, 37],⟨areaIndex (0,3,8),true,(29737/250000)⟩⟩, .regular ⟨.polynomial 54,[9, 323, 27, 40, 335, 20, 39],⟨areaIndex (1,4,7),true,(101403/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(101403/500000)⟩, ⟨areaIndex (0,3,8),true,(29737/250000)⟩, ⟨areaIndex (1,3,8),true,(129481/500000)⟩,
   ⟨areaIndex (5,7,8),true,(215267/1000000)⟩, ⟨areaIndex (1,5,8),true,(158547/500000)⟩, ⟨areaIndex (0,3,5),true,(126169/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(116073/1000000)⟩, ⟨areaIndex (2,3,4),true,(78951/500000)⟩, ⟨areaIndex (4,5,8),true,(23401/250000)⟩,
   ⟨areaIndex (2,4,8),true,(39773/250000)⟩, ⟨areaIndex (1,3,4),true,(28041/100000)⟩, ⟨areaIndex (0,3,9),true,(10813/40000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 20,[53, 318, 333, 5, 344, 337, 300],⟨areaIndex (0,1,8),true,(63467/200000)⟩⟩, .regular ⟨.polynomial 23,[338, 342, 6, 332, 353, 33, 45],⟨areaIndex (5,7,9),true,(6021/50000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 346, 335],⟨areaIndex (0,1,4),true,(100667/200000)⟩⟩, .regular ⟨.polynomial 61,[19, 37, 326],⟨areaIndex (0,2,8),true,(51171/125000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 348, 324],⟨areaIndex (0,3,4),true,(76237/250000)⟩⟩, .regular ⟨.polynomial 26,[20, 341, 18],⟨areaIndex (1,2,3),true,(367303/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 6, 18],⟨areaIndex (1,2,4),true,(9531/20000)⟩⟩, .regular ⟨.polynomial 56,[344, 343, 34],⟨areaIndex (1,5,7),true,(264689/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[332, 331, 11],⟨areaIndex (2,5,8),true,(401267/1000000)⟩⟩, .regular ⟨.polynomial 31,[333, 331, 7],⟨areaIndex (2,5,9),true,(15321/50000)⟩⟩,
   .regular ⟨.polynomial 64,[330, 328, 18],⟨areaIndex (3,4,5),true,(69901/250000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(173763/250000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,1,3),false,(173763/250000)⟩, ⟨areaIndex (3,4,5),true,(69901/250000)⟩, ⟨areaIndex (2,5,9),true,(15321/50000)⟩,
   ⟨areaIndex (2,5,8),true,(401267/1000000)⟩, ⟨areaIndex (1,5,7),true,(264689/1000000)⟩, ⟨areaIndex (1,2,4),true,(9531/20000)⟩,
   ⟨areaIndex (1,2,3),true,(367303/1000000)⟩, ⟨areaIndex (0,3,4),true,(76237/250000)⟩, ⟨areaIndex (0,2,8),true,(51171/125000)⟩,
   ⟨areaIndex (0,1,4),true,(100667/200000)⟩, ⟨areaIndex (5,7,9),true,(6021/50000)⟩, ⟨areaIndex (0,1,8),true,(63467/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(99333/200000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(34679/50000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(367303/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(180099/250000)⟩⟩,
   .regular ⟨.polynomial 37,[23],⟨areaIndex (2,4,5),false,(421049/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[329, 350, 361, 16, 39, 10],⟨areaIndex (2,4,8),true,(39863/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[330, 351, 362, 17, 24, 3, 1],⟨areaIndex (2,5,8),false,(549293/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[331, 352, 363, 18, 30, 37, 338],⟨areaIndex (3,8,9),true,(14863/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[329, 2, 364, 16, 365, 41],⟨areaIndex (4,5,8),true,(93643/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[327, 34, 357, 36, 20, 17, 22],⟨areaIndex (0,7,8),true,(43911/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[328, 35, 358, 37, 355, 4, 342],⟨areaIndex (4,7,8),true,(104091/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[283, 346, 47, 38, 41, 350, 3],⟨areaIndex (3,7,9),true,(70931/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(70931/500000)⟩, ⟨areaIndex (4,7,8),true,(104091/1000000)⟩, ⟨areaIndex (0,7,8),true,(43911/200000)⟩,
   ⟨areaIndex (4,5,8),true,(93643/1000000)⟩, ⟨areaIndex (3,8,9),true,(14863/100000)⟩, ⟨areaIndex (2,5,8),false,(549293/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(39863/250000)⟩, ⟨areaIndex (2,4,5),false,(421049/500000)⟩, ⟨areaIndex (2,3,5),false,(180099/250000)⟩,
   ⟨areaIndex (1,2,5),true,(367303/1000000)⟩, ⟨areaIndex (4,5,9),false,(34679/50000)⟩, ⟨areaIndex (1,3,4),false,(99333/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 27, 347, 348, 9, 49],⟨areaIndex (1,2,7),true,(25701/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 28, 348, 349, 354, 48],⟨areaIndex (2,3,7),true,(146617/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 29, 349, 350, 47, 8],⟨areaIndex (2,4,7),true,(73081/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 30, 350, 351, 34, 16, 347],⟨areaIndex (3,4,7),true,(37507/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 31, 351, 352, 12, 346],⟨areaIndex (3,5,7),false,(57589/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 32, 352, 353, 12, 323],⟨areaIndex (4,5,7),false,(294039/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[330, 9, 348, 350, 24, 23, 15],⟨areaIndex (1,2,8),true,(394773/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[331, 10, 349, 351, 367, 31, 23],⟨areaIndex (1,7,8),true,(81891/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 35, 9, 11, 39, 361, 6],⟨areaIndex (2,3,8),true,(236333/1000000)⟩⟩, .regular ⟨.polynomial 38,[356, 10],⟨areaIndex (0,2,4),true,(703941/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[357, 11],⟨areaIndex (2,4,5),true,(703941/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 371, 9],⟨areaIndex (1,2,3),true,(184061/500000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(184061/500000)⟩, ⟨areaIndex (2,4,5),true,(703941/1000000)⟩, ⟨areaIndex (0,2,4),true,(703941/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(236333/1000000)⟩, ⟨areaIndex (1,7,8),true,(81891/500000)⟩, ⟨areaIndex (1,2,8),true,(394773/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(294039/500000)⟩, ⟨areaIndex (3,5,7),false,(57589/125000)⟩, ⟨areaIndex (3,4,7),true,(37507/250000)⟩,
   ⟨areaIndex (2,4,7),true,(73081/500000)⟩, ⟨areaIndex (2,3,7),true,(146617/1000000)⟩, ⟨areaIndex (1,2,7),true,(25701/200000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 58,[11, 36, 9],⟨areaIndex (1,2,4),true,(477473/1000000)⟩⟩, .regular ⟨.polynomial 42,[373, 368, 13],⟨areaIndex (1,3,9),true,(163931/500000)⟩⟩,
   .regular ⟨.polynomial 5,[358, 356, 17],⟨areaIndex (3,4,5),true,(279643/1000000)⟩⟩, .regular ⟨.polynomial 59,[5, 363, 45, 12, 22],⟨areaIndex (0,2,7),true,(3059/31250)⟩⟩,
   .regular ⟨.polynomial 44,[25, 363, 9, 364, 21],⟨areaIndex (1,2,7),true,(5161/40000)⟩⟩, .regular ⟨.polynomial 45,[48, 31, 368, 6, 25],⟨areaIndex (2,4,9),true,(158039/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[371, 365, 9, 366, 23],⟨areaIndex (2,3,7),true,(73351/500000)⟩⟩, .regular ⟨.polynomial 46,[8, 366, 25, 367, 24],⟨areaIndex (2,4,7),true,(146179/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[397, 363, 39, 6, 31],⟨areaIndex (0,3,9),true,(270987/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 6, 382, 52, 29],⟨areaIndex (1,3,4),true,(140803/500000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 379, 390, 9, 358],⟨areaIndex (2,4,8),true,(15959/100000)⟩⟩, .regular ⟨.polynomial 63,[392, 0, 391, 12, 356],⟨areaIndex (4,5,8),true,(93669/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(93669/1000000)⟩, ⟨areaIndex (2,4,8),true,(15959/100000)⟩, ⟨areaIndex (1,3,4),true,(140803/500000)⟩,
   ⟨areaIndex (0,3,9),true,(270987/1000000)⟩, ⟨areaIndex (2,4,7),true,(146179/1000000)⟩, ⟨areaIndex (2,3,7),true,(73351/500000)⟩,
   ⟨areaIndex (2,4,9),true,(158039/1000000)⟩, ⟨areaIndex (1,2,7),true,(5161/40000)⟩, ⟨areaIndex (0,2,7),true,(3059/31250)⟩,
   ⟨areaIndex (3,4,5),true,(279643/1000000)⟩, ⟨areaIndex (1,3,9),true,(163931/500000)⟩, ⟨areaIndex (1,2,4),true,(477473/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[13, 367, 6, 9, 34],⟨areaIndex (2,3,4),true,(39527/250000)⟩⟩, .regular ⟨.polynomial 67,[401, 40, 392, 34, 308],⟨areaIndex (0,2,5),true,(11657/100000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 368, 393, 379, 31],⟨areaIndex (0,3,5),true,(5057/40000)⟩⟩, .regular ⟨.polynomial 65,[36, 395, 42, 48, 20, 396, 360],⟨areaIndex (1,5,8),true,(159119/500000)⟩⟩,
   .regular ⟨.polynomial 17,[376, 54, 375, 389, 43, 388, 358],⟨areaIndex (5,7,8),true,(215827/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 1, 14, 22, 382, 386, 36],⟨areaIndex (1,3,8),true,(130219/500000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 7, 372, 20, 397, 5, 37],⟨areaIndex (0,3,8),true,(59581/500000)⟩⟩, .regular ⟨.polynomial 54,[9, 379, 27, 40, 391, 20, 39],⟨areaIndex (1,4,7),true,(203723/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 374, 389, 5, 400, 393, 356],⟨areaIndex (0,1,8),true,(317479/1000000)⟩⟩, .regular ⟨.polynomial 23,[394, 398, 6, 388, 409, 33, 45],⟨areaIndex (5,7,9),true,(30143/250000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 402, 391],⟨areaIndex (0,1,4),true,(503479/1000000)⟩⟩, .regular ⟨.polynomial 61,[19, 37, 382],⟨areaIndex (0,2,8),true,(410443/1000000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(410443/1000000)⟩, ⟨areaIndex (0,1,4),true,(503479/1000000)⟩, ⟨areaIndex (5,7,9),true,(30143/250000)⟩,
   ⟨areaIndex (0,1,8),true,(317479/1000000)⟩, ⟨areaIndex (1,4,7),true,(203723/1000000)⟩, ⟨areaIndex (0,3,8),true,(59581/500000)⟩,
   ⟨areaIndex (1,3,8),true,(130219/500000)⟩, ⟨areaIndex (5,7,8),true,(215827/1000000)⟩, ⟨areaIndex (1,5,8),true,(159119/500000)⟩,
   ⟨areaIndex (0,3,5),true,(5057/40000)⟩, ⟨areaIndex (0,2,5),true,(11657/100000)⟩, ⟨areaIndex (2,3,4),true,(39527/250000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[5, 404, 380],⟨areaIndex (0,3,4),true,(152581/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 397, 18],⟨areaIndex (1,2,3),true,(368727/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 6, 18],⟨areaIndex (1,2,4),true,(478927/1000000)⟩⟩, .regular ⟨.polynomial 56,[400, 399, 34],⟨areaIndex (1,5,7),true,(265121/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[388, 387, 11],⟨areaIndex (2,5,8),true,(401827/1000000)⟩⟩, .regular ⟨.polynomial 31,[389, 387, 7],⟨areaIndex (2,5,9),true,(76643/250000)⟩⟩,
   .regular ⟨.polynomial 64,[386, 384, 18],⟨areaIndex (3,4,5),true,(279669/1000000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(347419/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(496521/1000000)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(173357/250000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(368727/1000000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(720331/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(720331/1000000)⟩, ⟨areaIndex (1,2,5),true,(368727/1000000)⟩, ⟨areaIndex (4,5,9),false,(173357/250000)⟩,
   ⟨areaIndex (1,3,4),false,(496521/1000000)⟩, ⟨areaIndex (0,1,3),false,(347419/500000)⟩, ⟨areaIndex (3,4,5),true,(279669/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(76643/250000)⟩, ⟨areaIndex (2,5,8),true,(401827/1000000)⟩, ⟨areaIndex (1,5,7),true,(265121/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(478927/1000000)⟩, ⟨areaIndex (1,2,3),true,(368727/1000000)⟩, ⟨areaIndex (0,3,4),true,(152581/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 37,[23],⟨areaIndex (2,4,5),false,(210473/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[385, 406, 417, 16, 39, 10],⟨areaIndex (2,4,8),true,(159787/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[386, 407, 418, 17, 24, 3, 1],⟨areaIndex (2,5,8),false,(548883/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[387, 408, 419, 18, 30, 37, 394],⟨areaIndex (3,8,9),true,(148769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[385, 2, 420, 16, 421, 41],⟨areaIndex (4,5,8),true,(9369/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[383, 34, 413, 36, 20, 17, 22],⟨areaIndex (0,7,8),true,(43999/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[384, 35, 414, 37, 411, 4, 398],⟨areaIndex (4,7,8),true,(104147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[339, 402, 47, 38, 41, 406, 3],⟨areaIndex (3,7,9),true,(142057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 27, 403, 404, 9, 49],⟨areaIndex (1,2,7),true,(129363/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 28, 404, 405, 410, 48],⟨areaIndex (2,3,7),true,(146811/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 29, 405, 406, 47, 8],⟨areaIndex (2,4,7),true,(29269/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 30, 406, 407, 34, 16, 403],⟨areaIndex (3,4,7),true,(150229/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(150229/1000000)⟩, ⟨areaIndex (2,4,7),true,(29269/200000)⟩, ⟨areaIndex (2,3,7),true,(146811/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(129363/1000000)⟩, ⟨areaIndex (3,7,9),true,(142057/1000000)⟩, ⟨areaIndex (4,7,8),true,(104147/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(43999/200000)⟩, ⟨areaIndex (4,5,8),true,(9369/100000)⟩, ⟨areaIndex (3,8,9),true,(148769/1000000)⟩,
   ⟨areaIndex (2,5,8),false,(548883/1000000)⟩, ⟨areaIndex (2,4,8),true,(159787/1000000)⟩, ⟨areaIndex (2,4,5),false,(210473/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[9, 31, 407, 408, 12, 402],⟨areaIndex (3,5,7),false,(18419/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[10, 32, 408, 409, 12, 379],⟨areaIndex (4,5,7),false,(73469/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[386, 9, 404, 406, 24, 23, 15],⟨areaIndex (1,2,8),true,(99109/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[387, 10, 405, 407, 423, 31, 23],⟨areaIndex (1,7,8),true,(164121/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 35, 9, 11, 39, 417, 6],⟨areaIndex (2,3,8),true,(59151/250000)⟩⟩, .regular ⟨.polynomial 38,[412, 10],⟨areaIndex (0,2,4),true,(703997/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[413, 11],⟨areaIndex (2,4,5),true,(703997/1000000)⟩⟩, .regular ⟨.polynomial 40,[10, 427, 9],⟨areaIndex (1,2,3),true,(184587/500000)⟩⟩,
   .regular ⟨.polynomial 58,[11, 36, 9],⟨areaIndex (1,2,4),true,(479431/1000000)⟩⟩, .regular ⟨.polynomial 42,[429, 424, 13],⟨areaIndex (1,3,9),true,(328057/1000000)⟩⟩,
   .regular ⟨.polynomial 5,[414, 412, 17],⟨areaIndex (3,4,5),true,(27969/100000)⟩⟩, .regular ⟨.polynomial 59,[5, 419, 45, 12, 22],⟨areaIndex (0,2,7),true,(9803/100000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(9803/100000)⟩, ⟨areaIndex (3,4,5),true,(27969/100000)⟩, ⟨areaIndex (1,3,9),true,(328057/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(479431/1000000)⟩, ⟨areaIndex (1,2,3),true,(184587/500000)⟩, ⟨areaIndex (2,4,5),true,(703997/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(703997/1000000)⟩, ⟨areaIndex (2,3,8),true,(59151/250000)⟩, ⟨areaIndex (1,7,8),true,(164121/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(99109/250000)⟩, ⟨areaIndex (4,5,7),false,(73469/125000)⟩, ⟨areaIndex (3,5,7),false,(18419/40000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 44,[25, 419, 9, 420, 21],⟨areaIndex (1,2,7),true,(25929/200000)⟩⟩, .regular ⟨.polynomial 45,[48, 31, 424, 6, 25],⟨areaIndex (2,4,9),true,(158181/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[427, 421, 9, 422, 23],⟨areaIndex (2,3,7),true,(146857/1000000)⟩⟩, .regular ⟨.polynomial 46,[8, 422, 25, 423, 24],⟨areaIndex (2,4,7),true,(29271/200000)⟩⟩,
   .regular ⟨.polynomial 11,[453, 419, 39, 6, 31],⟨areaIndex (0,3,9),true,(271327/1000000)⟩⟩, .regular ⟨.polynomial 62,[9, 6, 438, 52, 29],⟨areaIndex (1,3,4),true,(56449/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 435, 446, 9, 414],⟨areaIndex (2,4,8),true,(159863/1000000)⟩⟩, .regular ⟨.polynomial 63,[448, 0, 447, 12, 412],⟨areaIndex (4,5,8),true,(18741/200000)⟩⟩,
   .regular ⟨.polynomial 50,[13, 423, 6, 9, 34],⟨areaIndex (2,3,4),true,(79109/500000)⟩⟩, .regular ⟨.polynomial 67,[457, 40, 448, 34, 364],⟨areaIndex (0,2,5),true,(116871/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 424, 449, 435, 31],⟨areaIndex (0,3,5),true,(12657/100000)⟩⟩, .regular ⟨.polynomial 65,[36, 451, 42, 48, 20, 452, 416],⟨areaIndex (1,5,8),true,(318969/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(318969/1000000)⟩, ⟨areaIndex (0,3,5),true,(12657/100000)⟩, ⟨areaIndex (0,2,5),true,(116871/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(79109/500000)⟩, ⟨areaIndex (4,5,8),true,(18741/200000)⟩, ⟨areaIndex (2,4,8),true,(159863/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(56449/200000)⟩, ⟨areaIndex (0,3,9),true,(271327/1000000)⟩, ⟨areaIndex (2,4,7),true,(29271/200000)⟩,
   ⟨areaIndex (2,3,7),true,(146857/1000000)⟩, ⟨areaIndex (2,4,9),true,(158181/1000000)⟩, ⟨areaIndex (1,2,7),true,(25929/200000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 17,[432, 54, 431, 445, 43, 444, 414],⟨areaIndex (5,7,8),true,(108083/500000)⟩⟩, .regular ⟨.polynomial 66,[4, 1, 14, 22, 438, 442, 36],⟨areaIndex (1,3,8),true,(32657/125000)⟩⟩,
   .regular ⟨.polynomial 53,[3, 7, 428, 20, 453, 5, 37],⟨areaIndex (0,3,8),true,(59639/500000)⟩⟩, .regular ⟨.polynomial 54,[9, 435, 27, 40, 447, 20, 39],⟨areaIndex (1,4,7),true,(204231/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[53, 430, 445, 5, 456, 449, 412],⟨areaIndex (0,1,8),true,(19847/62500)⟩⟩, .regular ⟨.polynomial 23,[450, 454, 6, 444, 465, 33, 45],⟨areaIndex (5,7,9),true,(24131/200000)⟩⟩,
   .regular ⟨.polynomial 24,[1, 458, 447],⟨areaIndex (0,1,4),true,(7868/15625)⟩⟩, .regular ⟨.polynomial 61,[19, 37, 438],⟨areaIndex (0,2,8),true,(16441/40000)⟩⟩,
   .regular ⟨.polynomial 25,[5, 460, 436],⟨areaIndex (0,3,4),true,(152639/500000)⟩⟩, .regular ⟨.polynomial 26,[20, 453, 18],⟨areaIndex (1,2,3),true,(184751/500000)⟩⟩,
   .regular ⟨.polynomial 27,[21, 6, 18],⟨areaIndex (1,2,4),true,(480231/1000000)⟩⟩, .regular ⟨.polynomial 56,[456, 455, 34],⟨areaIndex (1,5,7),true,(132679/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(132679/500000)⟩, ⟨areaIndex (1,2,4),true,(480231/1000000)⟩, ⟨areaIndex (1,2,3),true,(184751/500000)⟩,
   ⟨areaIndex (0,3,4),true,(152639/500000)⟩, ⟨areaIndex (0,2,8),true,(16441/40000)⟩, ⟨areaIndex (0,1,4),true,(7868/15625)⟩,
   ⟨areaIndex (5,7,9),true,(24131/200000)⟩, ⟨areaIndex (0,1,8),true,(19847/62500)⟩, ⟨areaIndex (1,4,7),true,(204231/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(59639/500000)⟩, ⟨areaIndex (1,3,8),true,(32657/125000)⟩, ⟨areaIndex (5,7,8),true,(108083/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 30,[444, 443, 11],⟨areaIndex (2,5,8),true,(201083/500000)⟩⟩, .regular ⟨.polynomial 31,[445, 443, 7],⟨areaIndex (2,5,9),true,(61331/200000)⟩⟩,
   .regular ⟨.polynomial 64,[442, 440, 18],⟨areaIndex (3,4,5),true,(55941/200000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (0,1,3),false,(347361/500000)⟩⟩,
   .regular ⟨.polynomial 57,[9],⟨areaIndex (1,3,4),false,(7757/15625)⟩⟩, .regular ⟨.polynomial 34,[3],⟨areaIndex (4,5,9),false,(138669/200000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (1,2,5),true,(184751/500000)⟩⟩, .regular ⟨.polynomial 36,[4],⟨areaIndex (2,3,5),false,(144059/200000)⟩⟩,
   .regular ⟨.polynomial 37,[23],⟨areaIndex (2,4,5),false,(420891/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[441, 462, 473, 16, 39, 10],⟨areaIndex (2,4,8),true,(159971/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[442, 463, 474, 17, 24, 3, 1],⟨areaIndex (2,5,8),false,(548657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[443, 464, 475, 18, 30, 37, 450],⟨areaIndex (3,8,9),true,(148841/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(148841/1000000)⟩, ⟨areaIndex (2,5,8),false,(548657/1000000)⟩, ⟨areaIndex (2,4,8),true,(159971/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(420891/500000)⟩, ⟨areaIndex (2,3,5),false,(144059/200000)⟩, ⟨areaIndex (1,2,5),true,(184751/500000)⟩,
   ⟨areaIndex (4,5,9),false,(138669/200000)⟩, ⟨areaIndex (1,3,4),false,(7757/15625)⟩, ⟨areaIndex (0,1,3),false,(347361/500000)⟩,
   ⟨areaIndex (3,4,5),true,(55941/200000)⟩, ⟨areaIndex (2,5,9),true,(61331/200000)⟩, ⟨areaIndex (2,5,8),true,(201083/500000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[441, 2, 476, 16, 477, 41],⟨areaIndex (4,5,8),true,(23429/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[439, 34, 469, 36, 20, 17, 22],⟨areaIndex (0,7,8),true,(220233/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[440, 35, 470, 37, 467, 4, 454],⟨areaIndex (4,7,8),true,(52089/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[395, 458, 47, 38, 41, 462, 3],⟨areaIndex (3,7,9),true,(71081/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 27, 459, 460, 9, 49],⟨areaIndex (1,2,7),true,(12983/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 28, 460, 461, 466, 48],⟨areaIndex (2,3,7),true,(73459/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 29, 461, 462, 47, 8],⟨areaIndex (2,4,7),true,(73223/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 30, 462, 463, 34, 16, 459],⟨areaIndex (3,4,7),true,(75171/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 31, 463, 464, 11, 434],⟨areaIndex (4,5,7),false,(293787/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[441, 8, 459, 461, 23, 22, 14],⟨areaIndex (1,2,8),true,(12417/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 8,1,7, false⟩,[442, 9, 460, 462, 478, 30, 22],⟨areaIndex (1,7,8),true,(41077/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[2, 34, 8, 10, 38, 472, 5],⟨areaIndex (2,3,8),true,(14797/62500)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(14797/62500)⟩, ⟨areaIndex (1,7,8),true,(41077/250000)⟩, ⟨areaIndex (1,2,8),true,(12417/31250)⟩,
   ⟨areaIndex (4,5,7),false,(293787/500000)⟩, ⟨areaIndex (3,4,7),true,(75171/500000)⟩, ⟨areaIndex (2,4,7),true,(73223/500000)⟩,
   ⟨areaIndex (2,3,7),true,(73459/500000)⟩, ⟨areaIndex (1,2,7),true,(12983/100000)⟩, ⟨areaIndex (3,7,9),true,(71081/500000)⟩,
   ⟨areaIndex (4,7,8),true,(52089/500000)⟩, ⟨areaIndex (0,7,8),true,(220233/1000000)⟩, ⟨areaIndex (4,5,8),true,(23429/250000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 38,[467, 9],⟨areaIndex (0,2,4),true,(176007/250000)⟩⟩, .regular ⟨.polynomial 39,[468, 10],⟨areaIndex (2,4,5),true,(176007/250000)⟩⟩,
   .regular ⟨.polynomial 40,[9, 482, 8],⟨areaIndex (1,2,3),true,(92437/250000)⟩⟩, .regular ⟨.polynomial 58,[10, 35, 8],⟨areaIndex (1,2,4),true,(480507/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[484, 479, 12],⟨areaIndex (1,3,9),true,(164081/500000)⟩⟩, .regular ⟨.polynomial 5,[469, 467, 16],⟨areaIndex (3,4,5),true,(69929/250000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 474, 44, 11, 21],⟨areaIndex (0,2,7),true,(98113/1000000)⟩⟩, .regular ⟨.polynomial 44,[24, 474, 9, 475, 20],⟨areaIndex (1,2,7),true,(2031/15625)⟩⟩,
   .regular ⟨.polynomial 45,[47, 30, 479, 6, 24],⟨areaIndex (2,4,9),true,(79129/500000)⟩⟩, .regular ⟨.polynomial 10,[482, 476, 9, 477, 22],⟨areaIndex (2,3,7),true,(146943/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[8, 477, 24, 478, 23],⟨areaIndex (2,4,7),true,(146451/1000000)⟩⟩, .regular ⟨.polynomial 11,[508, 474, 38, 6, 30],⟨areaIndex (0,3,9),true,(67877/250000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(67877/250000)⟩, ⟨areaIndex (2,4,7),true,(146451/1000000)⟩, ⟨areaIndex (2,3,7),true,(146943/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(79129/500000)⟩, ⟨areaIndex (1,2,7),true,(2031/15625)⟩, ⟨areaIndex (0,2,7),true,(98113/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(69929/250000)⟩, ⟨areaIndex (1,3,9),true,(164081/500000)⟩, ⟨areaIndex (1,2,4),true,(480507/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(92437/250000)⟩, ⟨areaIndex (2,4,5),true,(176007/250000)⟩, ⟨areaIndex (0,2,4),true,(176007/250000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 62,[9, 6, 493, 51, 28],⟨areaIndex (1,3,4),true,(8831/31250)⟩⟩, .regular ⟨.polynomial 49,[12, 490, 501, 9, 469],⟨areaIndex (2,4,8),true,(40003/250000)⟩⟩,
   .regular ⟨.polynomial 63,[503, 0, 502, 12, 467],⟨areaIndex (4,5,8),true,(23431/250000)⟩⟩, .regular ⟨.polynomial 50,[13, 478, 6, 9, 33],⟨areaIndex (2,3,4),true,(79139/500000)⟩⟩,
   .regular ⟨.polynomial 67,[512, 39, 503, 33, 419],⟨areaIndex (0,2,5),true,(1463/12500)⟩⟩, .regular ⟨.polynomial 52,[0, 479, 504, 490, 30],⟨areaIndex (0,3,5),true,(126651/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[35, 506, 41, 47, 20, 507, 471],⟨areaIndex (1,5,8),true,(63877/200000)⟩⟩, .regular ⟨.polynomial 17,[487, 53, 486, 500, 42, 499, 469],⟨areaIndex (5,7,8),true,(5409/25000)⟩⟩,
   .regular ⟨.polynomial 66,[4, 1, 14, 22, 493, 497, 35],⟨areaIndex (1,3,8),true,(52341/200000)⟩⟩, .regular ⟨.polynomial 53,[3, 7, 483, 20, 508, 5, 36],⟨areaIndex (0,3,8),true,(59671/500000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 490, 26, 39, 502, 20, 38],⟨areaIndex (1,4,7),true,(204509/1000000)⟩⟩, .regular ⟨.polynomial 20,[52, 485, 500, 5, 511, 504, 467],⟨areaIndex (0,1,8),true,(317591/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(317591/1000000)⟩, ⟨areaIndex (1,4,7),true,(204509/1000000)⟩, ⟨areaIndex (0,3,8),true,(59671/500000)⟩,
   ⟨areaIndex (1,3,8),true,(52341/200000)⟩, ⟨areaIndex (5,7,8),true,(5409/25000)⟩, ⟨areaIndex (1,5,8),true,(63877/200000)⟩,
   ⟨areaIndex (0,3,5),true,(126651/1000000)⟩, ⟨areaIndex (0,2,5),true,(1463/12500)⟩, ⟨areaIndex (2,3,4),true,(79139/500000)⟩,
   ⟨areaIndex (4,5,8),true,(23431/250000)⟩, ⟨areaIndex (2,4,8),true,(40003/250000)⟩, ⟨areaIndex (1,3,4),true,(8831/31250)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 23,[505, 509, 6, 499, 520, 32, 44],⟨areaIndex (5,7,9),true,(1207/10000)⟩⟩, .regular ⟨.polynomial 24,[1, 513, 502],⟨areaIndex (0,1,4),true,(503591/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[19, 36, 493],⟨areaIndex (0,2,8),true,(205673/500000)⟩⟩, .regular ⟨.polynomial 26,[19, 507, 17],⟨areaIndex (1,2,3),true,(369927/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[20, 5, 17],⟨areaIndex (1,2,4),true,(30059/62500)⟩⟩, .regular ⟨.polynomial 30,[497, 496, 9],⟨areaIndex (2,5,8),true,(10059/25000)⟩⟩,
   .regular ⟨.polynomial 31,[498, 496, 5],⟨areaIndex (2,5,9),true,(3067/10000)⟩⟩, .regular ⟨.polynomial 64,[495, 493, 16],⟨areaIndex (3,4,5),true,(69931/250000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (4,5,9),false,(6933/10000)⟩⟩, .regular ⟨.polynomial 35,[5],⟨areaIndex (1,2,5),true,(369927/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[2],⟨areaIndex (2,3,5),false,(180069/250000)⟩⟩, .regular ⟨.polynomial 37,[19],⟨areaIndex (2,4,5),false,(420861/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(420861/500000)⟩, ⟨areaIndex (2,3,5),false,(180069/250000)⟩, ⟨areaIndex (1,2,5),true,(369927/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(6933/10000)⟩, ⟨areaIndex (3,4,5),true,(69931/250000)⟩, ⟨areaIndex (2,5,9),true,(3067/10000)⟩,
   ⟨areaIndex (2,5,8),true,(10059/25000)⟩, ⟨areaIndex (1,2,4),true,(30059/62500)⟩, ⟨areaIndex (1,2,3),true,(369927/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(205673/500000)⟩, ⟨areaIndex (0,1,4),true,(503591/1000000)⟩, ⟨areaIndex (5,7,9),true,(1207/10000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[492, 513, 524, 12, 35, 7],⟨areaIndex (2,4,8),true,(160071/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[493, 514, 525, 13, 20, 3, 1],⟨areaIndex (2,5,8),false,(548533/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[494, 515, 526, 14, 26, 33, 501],⟨areaIndex (3,8,9),true,(1861/12500)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[492, 2, 527, 12, 528, 37],⟨areaIndex (4,5,8),true,(9373/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[490, 30, 520, 32, 16, 13, 18],⟨areaIndex (0,7,8),true,(55091/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[491, 31, 521, 33, 518, 4, 505],⟨areaIndex (4,7,8),true,(52097/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,9, true⟩,[446, 509, 43, 34, 37, 513, 3],⟨areaIndex (3,7,9),true,(142219/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 23, 510, 511, 9, 45],⟨areaIndex (1,2,7),true,(26017/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 24, 511, 512, 517, 44],⟨areaIndex (2,3,7),true,(4593/31250)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 25, 512, 513, 43, 8],⟨areaIndex (2,4,7),true,(73251/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,4, false⟩,[8, 26, 513, 514, 30, 14, 510],⟨areaIndex (3,4,7),true,(30081/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[9, 27, 514, 515, 11, 485],⟨areaIndex (4,5,7),false,(587477/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(587477/1000000)⟩, ⟨areaIndex (3,4,7),true,(30081/200000)⟩, ⟨areaIndex (2,4,7),true,(73251/500000)⟩,
   ⟨areaIndex (2,3,7),true,(4593/31250)⟩, ⟨areaIndex (1,2,7),true,(26017/200000)⟩, ⟨areaIndex (3,7,9),true,(142219/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(52097/500000)⟩, ⟨areaIndex (0,7,8),true,(55091/250000)⟩, ⟨areaIndex (4,5,8),true,(9373/100000)⟩,
   ⟨areaIndex (3,8,9),true,(1861/12500)⟩, ⟨areaIndex (2,5,8),false,(548533/1000000)⟩, ⟨areaIndex (2,4,8),true,(160071/1000000)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 8,1,2, false⟩,[492, 8, 510, 512, 20, 19, 14],⟨areaIndex (1,2,8),true,(198921/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[1, 29, 7, 9, 33, 522, 4],⟨areaIndex (2,3,8),true,(7401/31250)⟩⟩,
   .regular ⟨.polynomial 38,[517, 8],⟨areaIndex (0,2,4),true,(176011/250000)⟩⟩, .regular ⟨.polynomial 39,[518, 9],⟨areaIndex (2,4,5),true,(176011/250000)⟩⟩,
   .regular ⟨.polynomial 40,[8, 532, 7],⟨areaIndex (1,2,3),true,(370061/1000000)⟩⟩, .regular ⟨.polynomial 58,[9, 30, 7],⟨areaIndex (1,2,4),true,(60137/125000)⟩⟩,
   .regular ⟨.polynomial 42,[534, 529, 11],⟨areaIndex (1,3,9),true,(328219/1000000)⟩⟩, .regular ⟨.polynomial 5,[519, 517, 15],⟨areaIndex (3,4,5),true,(27973/100000)⟩⟩,
   .regular ⟨.polynomial 59,[5, 524, 39, 10, 20],⟨areaIndex (0,2,7),true,(98159/1000000)⟩⟩, .regular ⟨.polynomial 44,[23, 524, 8, 525, 19],⟨areaIndex (1,2,7),true,(130169/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[42, 27, 529, 6, 23],⟨areaIndex (2,4,9),true,(1583/10000)⟩⟩, .regular ⟨.polynomial 10,[532, 526, 9, 527, 21],⟨areaIndex (2,3,7),true,(14699/100000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(14699/100000)⟩, ⟨areaIndex (2,4,9),true,(1583/10000)⟩, ⟨areaIndex (1,2,7),true,(130169/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(98159/1000000)⟩, ⟨areaIndex (3,4,5),true,(27973/100000)⟩, ⟨areaIndex (1,3,9),true,(328219/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(60137/125000)⟩, ⟨areaIndex (1,2,3),true,(370061/1000000)⟩, ⟨areaIndex (2,4,5),true,(176011/250000)⟩,
   ⟨areaIndex (0,2,4),true,(176011/250000)⟩, ⟨areaIndex (2,3,8),true,(7401/31250)⟩, ⟨areaIndex (1,2,8),true,(198921/500000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 46,[8, 527, 23, 528, 22],⟨areaIndex (2,4,7),true,(18313/125000)⟩⟩, .regular ⟨.polynomial 62,[8, 5, 542, 45, 26],⟨areaIndex (1,3,4),true,(282781/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[11, 539, 550, 8, 518],⟨areaIndex (2,4,8),true,(80047/500000)⟩⟩, .regular ⟨.polynomial 63,[552, 0, 551, 11, 516],⟨areaIndex (4,5,8),true,(18747/200000)⟩⟩,
   .regular ⟨.polynomial 50,[12, 527, 5, 8, 31],⟨areaIndex (2,3,4),true,(158311/1000000)⟩⟩, .regular ⟨.polynomial 67,[561, 35, 552, 31, 468],⟨areaIndex (0,2,5),true,(58567/500000)⟩⟩,
   .regular ⟨.polynomial 52,[0, 528, 553, 539, 28],⟨areaIndex (0,3,5),true,(15837/125000)⟩⟩, .regular ⟨.polynomial 17,[535, 46, 534, 548, 37, 547, 517],⟨areaIndex (5,7,8),true,(216467/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[6, 536, 21, 34, 548, 16, 33],⟨areaIndex (1,4,7),true,(102331/500000)⟩⟩, .regular ⟨.polynomial 20,[43, 531, 546, 2, 557, 550, 513],⟨areaIndex (0,1,8),true,(79403/250000)⟩⟩,
   .regular ⟨.polynomial 24,[0, 558, 547],⟨areaIndex (0,1,4),true,(125903/250000)⟩⟩, .regular ⟨.polynomial 61,[14, 30, 538],⟨areaIndex (0,2,8),true,(411523/1000000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(411523/1000000)⟩, ⟨areaIndex (0,1,4),true,(125903/250000)⟩, ⟨areaIndex (0,1,8),true,(79403/250000)⟩,
   ⟨areaIndex (1,4,7),true,(102331/500000)⟩, ⟨areaIndex (5,7,8),true,(216467/1000000)⟩, ⟨areaIndex (0,3,5),true,(15837/125000)⟩,
   ⟨areaIndex (0,2,5),true,(58567/500000)⟩, ⟨areaIndex (2,3,4),true,(158311/1000000)⟩, ⟨areaIndex (4,5,8),true,(18747/200000)⟩,
   ⟨areaIndex (2,4,8),true,(80047/500000)⟩, ⟨areaIndex (1,3,4),true,(282781/1000000)⟩, ⟨areaIndex (2,4,7),true,(18313/125000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 26,[14, 552, 12],⟨areaIndex (1,2,3),true,(370159/1000000)⟩⟩, .regular ⟨.polynomial 27,[15, 4, 12],⟨areaIndex (1,2,4),true,(96267/200000)⟩⟩,
   .regular ⟨.polynomial 64,[538, 536, 10],⟨areaIndex (3,4,5),true,(55947/200000)⟩⟩, .regular ⟨.polynomial 35,[2],⟨areaIndex (1,2,5),true,(370159/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[1],⟨areaIndex (2,3,5),false,(144053/200000)⟩⟩, .regular ⟨.polynomial 37,[12],⟨areaIndex (2,4,5),false,(841689/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[26],⟨areaIndex (2,3,4),false,(73989/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,4, false⟩,[535, 556, 567, 9, 28, 5],⟨areaIndex (2,4,8),true,(80063/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,5, false⟩,[536, 557, 568, 10, 14, 4, 2],⟨areaIndex (2,5,8),false,(109693/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 8,4,5, false⟩,[534, 1, 569, 9, 570, 29],⟨areaIndex (4,5,8),true,(46869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[1, 14, 549, 550, 6, 33],⟨areaIndex (1,2,7),true,(5209/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[2, 15, 550, 551, 31, 3],⟨areaIndex (2,4,7),true,(36633/250000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(36633/250000)⟩, ⟨areaIndex (1,2,7),true,(5209/40000)⟩, ⟨areaIndex (4,5,8),true,(46869/500000)⟩,
   ⟨areaIndex (2,5,8),false,(109693/200000)⟩, ⟨areaIndex (2,4,8),true,(80063/500000)⟩, ⟨areaIndex (2,3,4),false,(73989/250000)⟩,
   ⟨areaIndex (2,4,5),false,(841689/1000000)⟩, ⟨areaIndex (2,3,5),false,(144053/200000)⟩, ⟨areaIndex (1,2,5),true,(370159/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(55947/200000)⟩, ⟨areaIndex (1,2,4),true,(96267/200000)⟩, ⟨areaIndex (1,2,3),true,(370159/1000000)⟩] ++ state42

theorem steps43_checked : replay facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,3,5, true⟩,[3, 16, 551, 552, 7, 546],⟨areaIndex (3,5,7),false,(230117/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(230117/500000)⟩] ++ state43

theorem steps44_checked : replay facts clauses state43 steps44 = some state44 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,4),true,(125903/250000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,8),true,(79403/250000)⟩,
   ⟨areaIndex (0,4,8),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(370159/1000000)⟩, ⟨areaIndex (1,2,4),true,(96267/200000)⟩,
   ⟨areaIndex (1,2,7),true,(5209/40000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(328219/1000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (2,3,4),false,(73989/250000)⟩,
   ⟨areaIndex (2,3,5),false,(144053/200000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(176011/250000)⟩,
   ⟨areaIndex (2,4,7),true,(36633/250000)⟩, ⟨areaIndex (2,4,8),true,(80063/500000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(55947/200000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),false,(230117/500000)⟩,
   ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),true,(46869/500000)⟩]

theorem exported_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : ∀ e ∈ exported, e.Holds (areaVars W) := by
  have hx := S.domain.area_vars
  have hr := clauses_hold S hbox hs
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
  have hb33 := replay_sound hs hx hr hb32 steps32_checked
  have hb34 := replay_sound hs hx hr hb33 steps33_checked
  have hb35 := replay_sound hs hx hr hb34 steps34_checked
  have hb36 := replay_sound hs hx hr hb35 steps35_checked
  have hb37 := replay_sound hs hx hr hb36 steps36_checked
  have hb38 := replay_sound hs hx hr hb37 steps37_checked
  have hb39 := replay_sound hs hx hr hb38 steps38_checked
  have hb40 := replay_sound hs hx hr hb39 steps39_checked
  have hb41 := replay_sound hs hx hr hb40 steps40_checked
  have hb42 := replay_sound hs hx hr hb41 steps41_checked
  have hb43 := replay_sound hs hx hr hb42 steps42_checked
  have hb44 := replay_sound hs hx hr hb43 steps43_checked
  have hb45 := replay_sound hs hx hr hb44 steps44_checked
  have hsub : exported.all (state44.contains) = true := by decide +kernel
  intro e he
  exact hb45 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmpmmmppmStage1
