module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_EF/rmpmpmpmmpHHH-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((358691/1000000),(115197/200000)), ((29003/200000),(201211/500000)), ((119201/200000),(27527/31250)), ((633933/1000000),(907/1000)), ((78551/200000),(300707/500000)), ((391353/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((494417/1000000),(714681/1000000)), ((261947/1000000),(123941/250000)), ((150123/250000),(203997/250000)), ((616971/1000000),(163007/200000)), ((377417/500000),(1)), ((7899/62500),(200849/500000))]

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
   Bracket.fact (3,7,8) false, Bracket.fact (4,7,8) true, Bracket.fact (5,7,8) true,
   Bracket.fact (1,4,7) false, Bracket.fact (1,4,8) false, Bracket.fact (0,4,7) false,
   Bracket.fact (1,5,7) false, Bracket.fact (0,4,8) false, Bracket.fact (1,5,8) false,
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) true, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) true, Bracket.fact (2,4,8) false, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (4,8,9) false, Bracket.fact (5,7,9) true,
   Bracket.fact (3,5,7) true, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (0,2,7) true, Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false,
   Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) false, Bracket.fact (4,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,8),false,(138492322881/500000000000)⟩, ⟨areaIndex (3,5,9),false,(401708219/500000000)⟩, ⟨areaIndex (3,4,9),false,(12420640023/25000000000)⟩,
   ⟨areaIndex (3,4,7),false,(87744885597/200000000000)⟩, ⟨areaIndex (2,4,5),false,(6621368083/10000000000)⟩, ⟨areaIndex (2,3,8),false,(549058459/1562500000)⟩,
   ⟨areaIndex (2,3,5),false,(188914307/200000000)⟩, ⟨areaIndex (2,3,4),false,(2353371/4000000)⟩, ⟨areaIndex (1,5,9),false,(91323723547/100000000000)⟩,
   ⟨areaIndex (1,3,9),false,(16685374269/25000000000)⟩, ⟨areaIndex (1,3,5),false,(197302721/200000000)⟩, ⟨areaIndex (1,3,4),false,(34896721929/50000000000)⟩,
   ⟨areaIndex (1,2,9),false,(147794535801/500000000000)⟩, ⟨areaIndex (1,2,5),false,(735849/1000000)⟩, ⟨areaIndex (1,2,4),false,(735849/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(667415043/1000000000)⟩, ⟨areaIndex (0,5,9),false,(641309/1000000)⟩, ⟨areaIndex (0,4,9),false,(390510841049/500000000000)⟩,
   ⟨areaIndex (0,3,9),false,(97577/125000)⟩, ⟨areaIndex (0,3,5),false,(641309/1000000)⟩, ⟨areaIndex (0,3,4),false,(53320632829/100000000000)⟩,
   ⟨areaIndex (0,2,4),false,(15612556001/20000000000)⟩, ⟨areaIndex (0,2,3),false,(5422276231/6250000000)⟩, ⟨areaIndex (5,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(23498610201/100000000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,9),true,(279/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (2,7,8),true,(93/1000)⟩,
   ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(78551/200000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(5925771537/20000000000)⟩,
   ⟨areaIndex (1,8,9),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(201656640591/500000000000)⟩,
   ⟨areaIndex (1,5,7),true,(22177284263/125000000000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(361418235897/500000000000)⟩, ⟨areaIndex (1,3,4),true,(13034133/31250000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,7),true,(102206376657/1000000000000)⟩, ⟨areaIndex (0,4,8),true,(27662313403/250000000000)⟩, ⟨areaIndex (0,4,7),true,(234636450631/1000000000000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,2,9),true,(93/1000)⟩,
   ⟨areaIndex (0,2,8),true,(92331811843/250000000000)⟩, ⟨areaIndex (0,2,4),true,(383148839/800000000)⟩, ⟨areaIndex (0,2,3),true,(52273660821/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(8863335737/50000000000)⟩, ⟨areaIndex (0,1,8),true,(63211387543/250000000000)⟩, ⟨areaIndex (0,1,7),true,(138411014179/1000000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(11693855417/50000000000)⟩, ⟨areaIndex (0,1,3),true,(39860521863/100000000000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,8) true false
      [((-1),[4, 11]), ((-1),[5, 10]), ((1),[4, 5]), ((1),[10])] (138492322881/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (401708219/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,9) true false
      [((1),[4, 13]), ((-1),[3, 4]), ((-1),[13]), ((-1),[12]), ((1),[]), ((1),[3, 12])] (12420640023/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,7) true false
      [((1),[4, 9]), ((-1),[3, 4]), ((-1),[9]), ((-1),[8]), ((1),[]), ((1),[3, 8])] (87744885597/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (6621368083/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,8) true false
      [((1),[11]), ((-1),[2, 11]), ((-1),[3, 10]), ((1),[2, 3])] (549058459/1562500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (188914307/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (2353371/4000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (91323723547/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (16685374269/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (197302721/200000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (34896721929/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (147794535801/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,5) true false
      [((1),[2, 5]), ((-1),[1, 5])] (735849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (735849/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (667415043/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (390510841049/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,9) false false
      [((-1),[13]), ((1),[0]), ((1),[3, 12]), ((-1),[0, 12])] (97577/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (641309/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (53320632829/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (15612556001/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (5422276231/6250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (23498610201/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (78551/200000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (5925771537/20000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (201656640591/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,7) false true
      [((-1),[1, 9]), ((-1),[5, 8]), ((1),[1, 5])] (22177284263/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (361418235897/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (13034133/31250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,5,7) false true
      [((-1),[5, 8]), ((1),[0, 8])] (102206376657/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,8) false true
      [((1),[4, 11]), ((-1),[0, 4]), ((-1),[10]), ((1),[0, 10])] (27662313403/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,7) false true
      [((1),[4, 9]), ((-1),[0, 4]), ((-1),[8]), ((1),[0, 8])] (234636450631/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,8) true true
      [((-1),[2, 11]), ((1),[0, 2]), ((-1),[0, 10])] (92331811843/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (383148839/800000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (52273660821/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (8863335737/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (63211387543/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,7) true true
      [((-1),[1, 9]), ((1),[0, 1]), ((-1),[0, 8])] (138411014179/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (11693855417/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (39860521863/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (0,4,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (0,5,9) 7

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .fan (1,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨2,3,4,5,7⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨3,0,1,4,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .plucker ⟨3,1,4,8,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨3,2,4,5,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨4,0,3,8,9⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 0 9 1 3 4 7

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 9 1 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 3 0 2 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 3 0 5 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 1 3 2 4 5 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 3 2 5 7 8

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 3 4 5 8 9

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 2 4 0 3 5 8

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 3 9 2 4 5 7

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 4 7 2 3 5 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .six 4 8 1 3 5 9

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 4 8 2 3 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,3,4,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (0,3,5,8)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (0,3,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (0,4,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (0,5,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,2,3,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (2,3,4,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def relation31 : Relation := .affine (2,4,5,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (3,4,8,9)

def clause32 : Clause := [(relation32.index facts false).getD []]

def relation33 : Relation := .affine (3,5,7,8)

def clause33 : Clause := [(relation33.index facts true).getD []]

def relation34 : Relation := .affine (3,5,8,9)

def clause34 : Clause := [(relation34.index facts false).getD []]

def terms35 : SignedPoly := [((54601/62500),[]), ((-1),[(3,5,9)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((1),[(2,5,9),(0,5,9)]), ((1023/1000),[(2,5,9)]), ((1023/1000),[(0,2,9)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 9) (b := 2) (c := 1) (d := 0) (e := 5) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms37 : SignedPoly := [((1),[(3,4,7),(3,4,9)]), ((-1023/1000),[(3,4,7)]), ((1023/1000),[(4,7,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 4) (b := 7) (c := 2) (d := 9) (e := 3) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms38 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,2,4) 7

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,3,5) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,9) 7

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (0,8,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (1,2,3) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (1,3,9) 7

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .fan (3,4,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (3,4,9) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .fan (3,5,9) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,4,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .six 7 9 0 1 2 3

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .six 8 9 2 3 4 5

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (0,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .affine (1,3,4,8)

def clause55 : Clause := [(relation55.index facts true).getD []]

def terms56 : SignedPoly := [((1),[(3,4,9),(3,4,7)]), ((-1023/1000),[(3,4,9)]), ((1023/1000),[(3,7,9)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 3) (b := 9) (c := 2) (d := 7) (e := 4) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation57 : Relation := .six 2 5 1 3 4 7

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .six 4 8 1 2 3 5

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,4,7,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .fan (1,8,9) 7

def clause60 : Clause := [(relation60.index facts false).getD []]

def relation61 : Relation := .six 3 5 1 4 8 9

def clause61 : Clause := [(relation61.index facts false).getD []]

def relation62 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause62 : Clause := [(relation62.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation34 false (by decide) (by decide +kernel),
   clause35_holds S hbox hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   clause40_holds S hs,
   clause41_holds S hs,
   UpperPairSidePair.equation_clause hs relation42 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   clause56_holds S hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[61, 58, 31],⟨areaIndex (0,3,4),true,(296649/1000000)⟩⟩, .regular ⟨.polynomial 0,[21, 62, 32],⟨areaIndex (0,4,8),false,(347207/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[61, 58, 27],⟨areaIndex (0,4,9),true,(105159/250000)⟩⟩, .regular ⟨.polynomial 2,[60, 59, 26],⟨areaIndex (0,5,9),true,(144103/500000)⟩⟩,
   .regular ⟨.polynomial 2,[20, 60, 27],⟨areaIndex (0,5,7),false,(455309/1000000)⟩⟩, .regular ⟨.polynomial 3,[53, 51, 28],⟨areaIndex (1,5,9),true,(181709/500000)⟩⟩,
   .regular ⟨.polynomial 4,[50, 44, 49, 46, 10],⟨areaIndex (2,3,7),true,(13909/100000)⟩⟩, .regular ⟨.polynomial 5,[78, 39, 6, 57, 18],⟨areaIndex (0,3,7),true,(198871/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[79, 37, 69, 59, 27],⟨areaIndex (1,3,8),true,(81313/500000)⟩⟩, .regular ⟨.polynomial 7,[74, 38, 70, 52, 14],⟨areaIndex (0,3,5),true,(161009/500000)⟩⟩,
   .regular ⟨.polynomial 7,[75, 39, 71, 53, 29],⟨areaIndex (2,3,8),true,(88223/500000)⟩⟩, .regular ⟨.polynomial 8,[62, 43, 61, 44, 22],⟨areaIndex (3,5,7),true,(150673/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(150673/500000)⟩, ⟨areaIndex (2,3,8),true,(88223/500000)⟩, ⟨areaIndex (0,3,5),true,(161009/500000)⟩,
   ⟨areaIndex (1,3,8),true,(81313/500000)⟩, ⟨areaIndex (0,3,7),true,(198871/1000000)⟩, ⟨areaIndex (2,3,7),true,(13909/100000)⟩,
   ⟨areaIndex (1,5,9),true,(181709/500000)⟩, ⟨areaIndex (0,5,7),false,(455309/1000000)⟩, ⟨areaIndex (0,5,9),true,(144103/500000)⟩,
   ⟨areaIndex (0,4,9),true,(105159/250000)⟩, ⟨areaIndex (0,4,8),false,(347207/1000000)⟩, ⟨areaIndex (0,3,4),true,(296649/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 9,[3, 42, 61, 43, 23],⟨areaIndex (3,8,9),true,(51093/500000)⟩⟩, .regular ⟨.polynomial 10,[56, 43, 55, 46, 20],⟨areaIndex (3,5,9),true,(85951/250000)⟩⟩,
   .regular ⟨.polynomial 11,[13, 38, 11, 45, 16],⟨areaIndex (0,4,8),true,(134267/1000000)⟩⟩, .regular ⟨.polynomial 12,[67, 71, 47, 81, 65, 12, 33],⟨areaIndex (1,4,7),true,(163161/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[67, 72, 4, 82, 66, 12, 34],⟨areaIndex (1,5,7),true,(188883/1000000)⟩⟩, .regular ⟨.polynomial 14,[51, 88, 73, 72, 79, 67, 26],⟨areaIndex (0,2,7),true,(53689/500000)⟩⟩,
   .regular ⟨.polynomial 15,[41, 89, 74, 69, 14, 68, 27],⟨areaIndex (0,5,7),true,(7857/40000)⟩⟩, .regular ⟨.polynomial 15,[42, 90, 75, 70, 15, 69, 14],⟨areaIndex (1,3,9),true,(28793/100000)⟩⟩,
   .regular ⟨.polynomial 16,[61, 70, 58, 72, 60, 71, 35],⟨areaIndex (4,5,7),true,(213569/1000000)⟩⟩, .regular ⟨.polynomial 17,[59, 12, 56, 72, 58, 71, 36],⟨areaIndex (5,7,8),true,(8113/50000)⟩⟩,
   .regular ⟨.polynomial 18,[49, 64, 46, 65, 48, 11, 29],⟨areaIndex (5,8,9),true,(1559/8000)⟩⟩, .regular ⟨.polynomial 19,[13, 62, 52, 87, 84, 64, 30],⟨areaIndex (0,5,8),true,(18869/100000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(18869/100000)⟩, ⟨areaIndex (5,8,9),true,(1559/8000)⟩, ⟨areaIndex (5,7,8),true,(8113/50000)⟩,
   ⟨areaIndex (4,5,7),true,(213569/1000000)⟩, ⟨areaIndex (1,3,9),true,(28793/100000)⟩, ⟨areaIndex (0,5,7),true,(7857/40000)⟩,
   ⟨areaIndex (0,2,7),true,(53689/500000)⟩, ⟨areaIndex (1,5,7),true,(188883/1000000)⟩, ⟨areaIndex (1,4,7),true,(163161/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(134267/1000000)⟩, ⟨areaIndex (3,5,9),true,(85951/250000)⟩, ⟨areaIndex (3,8,9),true,(51093/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 20,[3, 66, 62, 54, 64, 10, 28],⟨areaIndex (3,7,9),true,(3671/31250)⟩⟩, .regular ⟨.polynomial 21,[11, 65, 61, 57, 67, 4, 31],⟨areaIndex (4,7,9),true,(68643/500000)⟩⟩,
   .regular ⟨.polynomial 22,[77, 50, 20, 57, 6, 53, 27],⟨areaIndex (1,4,8),true,(159069/1000000)⟩⟩, .regular ⟨.polynomial 23,[70, 51, 63, 58, 69, 54, 28],⟨areaIndex (2,4,8),true,(24679/200000)⟩⟩,
   .regular ⟨.polynomial 24,[89, 13, 59],⟨areaIndex (0,3,4),true,(320267/1000000)⟩⟩, .regular ⟨.polynomial 25,[90, 5, 58],⟨areaIndex (0,3,5),true,(37469/100000)⟩⟩,
   .regular ⟨.polynomial 26,[22, 86, 5],⟨areaIndex (0,3,9),true,(409343/1000000)⟩⟩, .regular ⟨.polynomial 27,[90, 87, 5],⟨areaIndex (0,4,9),true,(232461/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 88, 55],⟨areaIndex (0,5,9),true,(15297/40000)⟩⟩, .regular ⟨.polynomial 29,[87, 83, 26],⟨areaIndex (1,2,3),true,(32509/100000)⟩⟩,
   .regular ⟨.polynomial 30,[23, 6, 65],⟨areaIndex (2,3,4),true,(392841/1000000)⟩⟩, .regular ⟨.polynomial 31,[75, 73, 14],⟨areaIndex (2,4,5),true,(399569/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(399569/1000000)⟩, ⟨areaIndex (2,3,4),true,(392841/1000000)⟩, ⟨areaIndex (1,2,3),true,(32509/100000)⟩,
   ⟨areaIndex (0,5,9),true,(15297/40000)⟩, ⟨areaIndex (0,4,9),true,(232461/500000)⟩, ⟨areaIndex (0,3,9),true,(409343/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(37469/100000)⟩, ⟨areaIndex (0,3,4),true,(320267/1000000)⟩, ⟨areaIndex (2,4,8),true,(24679/200000)⟩,
   ⟨areaIndex (1,4,8),true,(159069/1000000)⟩, ⟨areaIndex (4,7,9),true,(68643/500000)⟩, ⟨areaIndex (3,7,9),true,(3671/31250)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 32,[67, 23, 60],⟨areaIndex (3,4,9),true,(144093/500000)⟩⟩, .regular ⟨.polynomial 33,[66, 65, 15],⟨areaIndex (3,5,7),true,(17413/50000)⟩⟩,
   .regular ⟨.polynomial 34,[67, 25, 15],⟨areaIndex (3,5,9),true,(390061/1000000)⟩⟩, .regular ⟨.polynomial 35,[72],⟨areaIndex (3,5,9),false,(97577/125000)⟩⟩,
   .support 36 ⟨areaIndex (2,5,9), areaIndex (0,5,9), areaIndex (0,2,9), (1023/1000)⟩ [76, 56] ⟨areaIndex (0,2,9),true,(104097/1000000)⟩, .support 37 ⟨areaIndex (3,4,7), areaIndex (3,4,9), areaIndex (4,7,9), (1023/1000)⟩ [73, 43] ⟨areaIndex (4,7,9),true,(71751/500000)⟩,
   .regular ⟨.polynomial 38,[8],⟨areaIndex (1,2,5),true,(32509/100000)⟩⟩, .regular ⟨.polynomial 39,[76],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩,
   .regular ⟨.polynomial 40,[9],⟨areaIndex (2,4,5),false,(607159/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[65, 76, 30, 106, 14, 8],⟨areaIndex (3,8,9),true,(6083/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,5), 8,2,9, false⟩,[65, 75, 22, 107, 5, 88, 82],⟨areaIndex (2,8,9),true,(60791/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[63, 70, 103, 28, 119, 4, 100],⟨areaIndex (1,2,7),true,(1979/15625)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(1979/15625)⟩, ⟨areaIndex (2,8,9),true,(60791/500000)⟩, ⟨areaIndex (3,8,9),true,(6083/50000)⟩,
   ⟨areaIndex (2,4,5),false,(607159/1000000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,5),true,(32509/100000)⟩,
   ⟨areaIndex (4,7,9),true,(71751/500000)⟩, ⟨areaIndex (0,2,9),true,(104097/1000000)⟩, ⟨areaIndex (3,5,9),false,(97577/125000)⟩,
   ⟨areaIndex (3,5,9),true,(390061/1000000)⟩, ⟨areaIndex (3,5,7),true,(17413/50000)⟩, ⟨areaIndex (3,4,9),true,(144093/500000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[63, 41, 98, 0, 118, 112, 19],⟨areaIndex (0,4,7),true,(142209/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,8, true⟩,[64, 42, 99, 1, 116, 112, 110],⟨areaIndex (0,7,8),true,(10301/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,4), 7,8,9, true⟩,[64, 90, 34, 2, 95, 3, 74],⟨areaIndex (7,8,9),true,(24569/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,5), 8,2,9, false⟩,[61, 80, 98, 42, 104, 93, 87],⟨areaIndex (2,8,9),true,(123661/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,4,8, true⟩,[60, 75, 98, 35, 25, 79, 76],⟨areaIndex (4,7,8),true,(6233/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,1,5, true⟩,[9, 15, 91, 46, 10, 104],⟨areaIndex (1,5,7),true,(198941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[9, 33, 92, 94, 19, 97],⟨areaIndex (2,3,7),true,(83237/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 34, 93, 95, 97, 18, 16],⟨areaIndex (3,7,9),true,(84199/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[58, 80, 10, 87, 27, 24],⟨areaIndex (0,4,8),true,(73489/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,5, true⟩,[59, 81, 11, 88, 27, 117, 24],⟨areaIndex (0,5,8),true,(99953/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,9, true⟩,[60, 82, 12, 89, 76, 75],⟨areaIndex (0,8,9),false,(158687/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[61, 83, 13, 90, 4, 99, 93],⟨areaIndex (2,7,8),true,(106753/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(106753/1000000)⟩, ⟨areaIndex (0,8,9),false,(158687/250000)⟩, ⟨areaIndex (0,5,8),true,(99953/500000)⟩,
   ⟨areaIndex (0,4,8),true,(73489/500000)⟩, ⟨areaIndex (3,7,9),true,(84199/500000)⟩, ⟨areaIndex (2,3,7),true,(83237/500000)⟩,
   ⟨areaIndex (1,5,7),true,(198941/1000000)⟩, ⟨areaIndex (4,7,8),true,(6233/62500)⟩, ⟨areaIndex (2,8,9),true,(123661/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(24569/200000)⟩, ⟨areaIndex (0,7,8),true,(10301/62500)⟩, ⟨areaIndex (0,4,7),true,(142209/500000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[0, 88],⟨areaIndex (2,3,5),true,(706603/1000000)⟩⟩, .regular ⟨.polynomial 42,[43, 12, 101],⟨areaIndex (0,2,4),true,(121199/250000)⟩⟩,
   .regular ⟨.polynomial 0,[123, 5, 93],⟨areaIndex (0,3,4),true,(166489/500000)⟩⟩, .regular ⟨.polynomial 43,[124, 5, 92],⟨areaIndex (0,3,5),true,(192953/500000)⟩⟩,
   .regular ⟨.polynomial 44,[56, 120, 8],⟨areaIndex (0,3,9),true,(460269/1000000)⟩⟩, .regular ⟨.polynomial 1,[16, 121, 23],⟨areaIndex (0,4,9),true,(13023/25000)⟩⟩,
   .regular ⟨.polynomial 45,[16, 122, 15],⟨areaIndex (0,8,9),true,(380661/1000000)⟩⟩, .regular ⟨.polynomial 46,[19, 117, 12],⟨areaIndex (1,2,3),true,(38613/100000)⟩⟩,
   .regular ⟨.polynomial 47,[118, 114, 12],⟨areaIndex (1,3,9),true,(177199/500000)⟩⟩, .regular ⟨.polynomial 3,[15, 115, 92],⟨areaIndex (1,5,9),true,(384941/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[101, 98, 17],⟨areaIndex (3,4,7),true,(8929/31250)⟩⟩, .regular ⟨.polynomial 49,[102, 25, 95],⟨areaIndex (3,4,9),true,(15383/50000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(15383/50000)⟩, ⟨areaIndex (3,4,7),true,(8929/31250)⟩, ⟨areaIndex (1,5,9),true,(384941/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(177199/500000)⟩, ⟨areaIndex (1,2,3),true,(38613/100000)⟩, ⟨areaIndex (0,8,9),true,(380661/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(13023/25000)⟩, ⟨areaIndex (0,3,9),true,(460269/1000000)⟩, ⟨areaIndex (0,3,5),true,(192953/500000)⟩,
   ⟨areaIndex (0,3,4),true,(166489/500000)⟩, ⟨areaIndex (0,2,4),true,(121199/250000)⟩, ⟨areaIndex (2,3,5),true,(706603/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 50,[101, 26, 49],⟨areaIndex (3,5,9),true,(81907/200000)⟩⟩, .regular ⟨.polynomial 4,[38, 111, 12, 113, 28],⟨areaIndex (2,3,7),true,(42101/250000)⟩⟩,
   .regular ⟨.polynomial 5,[145, 3, 11, 124, 85],⟨areaIndex (0,3,7),true,(103777/500000)⟩⟩, .regular ⟨.polynomial 7,[140, 104, 136, 14, 94],⟨areaIndex (2,3,8),true,(178273/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[137, 4, 11, 107, 96],⟨areaIndex (3,8,9),true,(133939/1000000)⟩⟩, .regular ⟨.polynomial 11,[14, 101, 11, 108, 79],⟨areaIndex (0,4,8),true,(159839/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[112, 149, 134, 10, 37, 128, 87],⟨areaIndex (0,2,7),true,(123853/1000000)⟩⟩, .regular ⟨.polynomial 15,[102, 150, 135, 130, 46, 129, 88],⟨areaIndex (0,5,7),true,(104777/500000)⟩⟩,
   .regular ⟨.polynomial 16,[44, 130, 118, 132, 120, 131, 95],⟨areaIndex (4,5,7),true,(214519/1000000)⟩⟩, .regular ⟨.polynomial 19,[17, 53, 110, 19, 142, 45, 88],⟨areaIndex (0,5,8),true,(220729/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 122, 118, 11, 124, 1, 38],⟨areaIndex (4,7,9),true,(151879/1000000)⟩⟩, .regular ⟨.polynomial 22,[134, 107, 13, 114, 14, 110, 43],⟨areaIndex (1,4,8),true,(87099/500000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(87099/500000)⟩, ⟨areaIndex (4,7,9),true,(151879/1000000)⟩, ⟨areaIndex (0,5,8),true,(220729/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(214519/1000000)⟩, ⟨areaIndex (0,5,7),true,(104777/500000)⟩, ⟨areaIndex (0,2,7),true,(123853/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(159839/1000000)⟩, ⟨areaIndex (3,8,9),true,(133939/1000000)⟩, ⟨areaIndex (2,3,8),true,(178273/1000000)⟩,
   ⟨areaIndex (0,3,7),true,(103777/500000)⟩, ⟨areaIndex (2,3,7),true,(42101/250000)⟩, ⟨areaIndex (3,5,9),true,(81907/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 23,[23, 108, 120, 115, 126, 111, 44],⟨areaIndex (2,4,8),true,(128501/1000000)⟩⟩, .regular ⟨.polynomial 52,[157, 29, 17, 141, 156, 119, 107],⟨areaIndex (1,7,9),true,(25543/250000)⟩⟩,
   .regular ⟨.polynomial 53,[119, 34, 50, 9, 25, 110, 93],⟨areaIndex (5,8,9),true,(55551/250000)⟩⟩, .regular ⟨.polynomial 54,[8, 38, 127],⟨areaIndex (0,2,4),true,(501271/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[149, 10, 119],⟨areaIndex (0,3,4),true,(345839/1000000)⟩⟩, .regular ⟨.polynomial 25,[150, 7, 118],⟨areaIndex (0,3,5),true,(406729/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 146, 34],⟨areaIndex (0,3,9),true,(58619/125000)⟩⟩, .regular ⟨.polynomial 27,[42, 147, 8],⟨areaIndex (0,4,9),true,(529297/1000000)⟩⟩,
   .regular ⟨.polynomial 28,[12, 148, 115],⟨areaIndex (0,5,9),true,(197777/500000)⟩⟩, .regular ⟨.polynomial 29,[45, 143, 19],⟨areaIndex (1,2,3),true,(19403/50000)⟩⟩,
   .regular ⟨.polynomial 55,[85, 10, 125],⟨areaIndex (1,3,4),true,(6716/15625)⟩⟩, .regular ⟨.polynomial 30,[19, 10, 126],⟨areaIndex (2,3,4),true,(199887/500000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(199887/500000)⟩, ⟨areaIndex (1,3,4),true,(6716/15625)⟩, ⟨areaIndex (1,2,3),true,(19403/50000)⟩,
   ⟨areaIndex (0,5,9),true,(197777/500000)⟩, ⟨areaIndex (0,4,9),true,(529297/1000000)⟩, ⟨areaIndex (0,3,9),true,(58619/125000)⟩,
   ⟨areaIndex (0,3,5),true,(406729/1000000)⟩, ⟨areaIndex (0,3,4),true,(345839/1000000)⟩, ⟨areaIndex (0,2,4),true,(501271/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(55551/250000)⟩, ⟨areaIndex (1,7,9),true,(25543/250000)⟩, ⟨areaIndex (2,4,8),true,(128501/1000000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 31,[136, 134, 15],⟨areaIndex (2,4,5),true,(400519/1000000)⟩⟩, .regular ⟨.polynomial 32,[128, 20, 121],⟨areaIndex (3,4,9),true,(319939/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[127, 21, 11],⟨areaIndex (3,5,9),true,(449143/1000000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [1, 102] ⟨areaIndex (3,7,9),true,(182729/1000000)⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(19403/50000)⟩⟩, .regular ⟨.polynomial 40,[5],⟨areaIndex (2,4,5),false,(300113/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[123, 142, 53, 23, 35, 50, 126],⟨areaIndex (7,8,9),true,(138441/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[123, 134, 25, 164, 12, 5],⟨areaIndex (3,8,9),true,(27519/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[120, 127, 160, 24, 176, 3, 157],⟨areaIndex (1,2,7),true,(33947/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[121, 128, 161, 25, 27, 132, 129],⟨areaIndex (4,7,8),true,(25673/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[121, 32, 156, 1, 176, 18, 17],⟨areaIndex (0,4,7),true,(58783/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[116, 7, 21, 157, 174, 168, 40],⟨areaIndex (0,7,8),true,(176847/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (0,7,8),true,(176847/1000000)⟩, ⟨areaIndex (0,4,7),true,(58783/200000)⟩, ⟨areaIndex (4,7,8),true,(25673/250000)⟩,
   ⟨areaIndex (1,2,7),true,(33947/250000)⟩, ⟨areaIndex (3,8,9),true,(27519/200000)⟩, ⟨areaIndex (7,8,9),true,(138441/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(300113/500000)⟩, ⟨areaIndex (1,2,5),true,(19403/50000)⟩, ⟨areaIndex (3,7,9),true,(182729/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(449143/1000000)⟩, ⟨areaIndex (3,4,9),true,(319939/1000000)⟩, ⟨areaIndex (2,4,5),true,(400519/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[6, 27, 146, 148, 12, 47],⟨areaIndex (2,3,7),true,(171423/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[7, 28, 147, 149, 151, 11, 10],⟨areaIndex (3,7,9),true,(183343/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[112, 134, 6, 141, 21, 18],⟨areaIndex (0,4,8),true,(32763/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[113, 135, 7, 142, 2, 151, 145],⟨areaIndex (2,7,8),true,(107679/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 140],⟨areaIndex (2,3,5),true,(707529/1000000)⟩⟩, .regular ⟨.polynomial 42,[34, 6, 153],⟨areaIndex (0,2,4),true,(31923/62500)⟩⟩,
   .regular ⟨.polynomial 0,[175, 3, 145],⟨areaIndex (0,3,4),true,(69963/200000)⟩⟩, .regular ⟨.polynomial 44,[40, 171, 5],⟨areaIndex (0,3,9),true,(483897/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[9, 172, 33],⟨areaIndex (0,4,9),true,(269397/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 173, 14],⟨areaIndex (0,8,9),true,(12759/31250)⟩⟩,
   .regular ⟨.polynomial 46,[13, 168, 9],⟨areaIndex (1,2,3),true,(400211/1000000)⟩⟩, .regular ⟨.polynomial 48,[150, 147, 13],⟨areaIndex (3,4,7),true,(72173/250000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(72173/250000)⟩, ⟨areaIndex (1,2,3),true,(400211/1000000)⟩, ⟨areaIndex (0,8,9),true,(12759/31250)⟩,
   ⟨areaIndex (0,4,9),true,(269397/500000)⟩, ⟨areaIndex (0,3,9),true,(483897/1000000)⟩, ⟨areaIndex (0,3,4),true,(69963/200000)⟩,
   ⟨areaIndex (0,2,4),true,(31923/62500)⟩, ⟨areaIndex (2,3,5),true,(707529/1000000)⟩, ⟨areaIndex (2,7,8),true,(107679/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(32763/200000)⟩, ⟨areaIndex (3,7,9),true,(183343/1000000)⟩, ⟨areaIndex (2,3,7),true,(171423/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 49,[151, 16, 144],⟨areaIndex (3,4,9),true,(64719/200000)⟩⟩, .regular ⟨.polynomial 50,[150, 17, 34],⟨areaIndex (3,5,9),true,(452799/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[26, 160, 9, 162, 20],⟨areaIndex (2,3,7),true,(171567/1000000)⟩⟩, .regular ⟨.polynomial 5,[194, 3, 8, 173, 134],⟨areaIndex (0,3,7),true,(211491/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[189, 153, 185, 11, 143],⟨areaIndex (2,3,8),true,(22301/125000)⟩⟩, .regular ⟨.polynomial 51,[186, 4, 9, 156, 145],⟨areaIndex (3,8,9),true,(140839/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[11, 150, 9, 157, 128],⟨areaIndex (0,4,8),true,(166337/1000000)⟩⟩, .regular ⟨.polynomial 14,[161, 198, 183, 8, 86, 177, 136],⟨areaIndex (0,2,7),true,(25163/200000)⟩⟩,
   .regular ⟨.polynomial 15,[151, 199, 184, 179, 35, 178, 137],⟨areaIndex (0,5,7),true,(211383/1000000)⟩⟩, .regular ⟨.polynomial 16,[32, 179, 167, 34, 169, 180, 144],⟨areaIndex (4,5,7),true,(8657/40000)⟩⟩,
   .regular ⟨.polynomial 19,[40, 45, 159, 16, 191, 33, 137],⟨areaIndex (0,5,8),true,(116441/500000)⟩⟩, .regular ⟨.polynomial 57,[36, 169, 11, 30, 181, 34, 87],⟨areaIndex (1,4,7),true,(13041/62500)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(13041/62500)⟩, ⟨areaIndex (0,5,8),true,(116441/500000)⟩, ⟨areaIndex (4,5,7),true,(8657/40000)⟩,
   ⟨areaIndex (0,5,7),true,(211383/1000000)⟩, ⟨areaIndex (0,2,7),true,(25163/200000)⟩, ⟨areaIndex (0,4,8),true,(166337/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(140839/1000000)⟩, ⟨areaIndex (2,3,8),true,(22301/125000)⟩, ⟨areaIndex (0,3,7),true,(211491/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(171567/1000000)⟩, ⟨areaIndex (3,5,9),true,(452799/1000000)⟩, ⟨areaIndex (3,4,9),true,(64719/200000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 21,[10, 172, 168, 12, 174, 2, 88],⟨areaIndex (4,7,9),true,(157423/1000000)⟩⟩, .regular ⟨.polynomial 58,[14, 160, 184, 48, 32, 164, 89],⟨areaIndex (1,4,8),true,(36647/200000)⟩⟩,
   .regular ⟨.polynomial 23,[21, 158, 170, 165, 176, 161, 94],⟨areaIndex (2,4,8),true,(128611/1000000)⟩⟩, .regular ⟨.polynomial 52,[207, 25, 16, 191, 206, 169, 157],⟨areaIndex (1,7,9),true,(26321/250000)⟩⟩,
   .regular ⟨.polynomial 53,[169, 84, 39, 10, 23, 160, 143],⟨areaIndex (5,8,9),true,(3551/15625)⟩⟩, .regular ⟨.polynomial 54,[9, 30, 177],⟨areaIndex (0,2,4),true,(51273/100000)⟩⟩,
   .regular ⟨.polynomial 24,[199, 11, 169],⟨areaIndex (0,3,4),true,(352337/1000000)⟩⟩, .regular ⟨.polynomial 25,[200, 8, 168],⟨areaIndex (0,3,5),true,(209441/500000)⟩⟩,
   .regular ⟨.polynomial 26,[16, 196, 30],⟨areaIndex (0,3,9),true,(243917/500000)⟩⟩, .regular ⟨.polynomial 27,[34, 197, 8],⟨areaIndex (0,4,9),true,(272169/500000)⟩⟩,
   .regular ⟨.polynomial 28,[13, 198, 165],⟨areaIndex (0,5,9),true,(397383/1000000)⟩⟩, .regular ⟨.polynomial 29,[38, 193, 20],⟨areaIndex (1,2,3),true,(80071/200000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(80071/200000)⟩, ⟨areaIndex (0,5,9),true,(397383/1000000)⟩, ⟨areaIndex (0,4,9),true,(272169/500000)⟩,
   ⟨areaIndex (0,3,9),true,(243917/500000)⟩, ⟨areaIndex (0,3,5),true,(209441/500000)⟩, ⟨areaIndex (0,3,4),true,(352337/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(51273/100000)⟩, ⟨areaIndex (5,8,9),true,(3551/15625)⟩, ⟨areaIndex (1,7,9),true,(26321/250000)⟩,
   ⟨areaIndex (2,4,8),true,(128611/1000000)⟩, ⟨areaIndex (1,4,8),true,(36647/200000)⟩, ⟨areaIndex (4,7,9),true,(157423/1000000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 55,[135, 10, 175],⟨areaIndex (1,3,4),true,(438861/1000000)⟩⟩, .regular ⟨.polynomial 59,[13, 9, 12],⟨areaIndex (1,4,9),true,(471363/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[21, 11, 177],⟨areaIndex (2,3,4),true,(400019/1000000)⟩⟩, .regular ⟨.polynomial 31,[187, 185, 17],⟨areaIndex (2,4,5),true,(16097/40000)⟩⟩,
   .regular ⟨.polynomial 32,[179, 22, 172],⟨areaIndex (3,4,9),true,(326839/1000000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 152] ⟨areaIndex (3,7,9),true,(18667/100000)⟩,
   .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(80071/200000)⟩⟩, .regular ⟨.polynomial 40,[4],⟨areaIndex (2,4,5),false,(599981/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[173, 192, 45, 24, 34, 100, 176],⟨areaIndex (7,8,9),true,(71053/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[173, 184, 26, 214, 221, 203, 21],⟨areaIndex (1,7,8),true,(30273/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[174, 185, 27, 215, 13, 5],⟨areaIndex (3,8,9),true,(35523/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[171, 178, 211, 26, 227, 4, 208],⟨areaIndex (1,2,7),true,(137571/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(137571/1000000)⟩, ⟨areaIndex (3,8,9),true,(35523/250000)⟩, ⟨areaIndex (1,7,8),true,(30273/250000)⟩,
   ⟨areaIndex (7,8,9),true,(71053/500000)⟩, ⟨areaIndex (2,4,5),false,(599981/1000000)⟩, ⟨areaIndex (1,2,5),true,(80071/200000)⟩,
   ⟨areaIndex (3,7,9),true,(18667/100000)⟩, ⟨areaIndex (3,4,9),true,(326839/1000000)⟩, ⟨areaIndex (2,4,5),true,(16097/40000)⟩,
   ⟨areaIndex (2,3,4),true,(400019/1000000)⟩, ⟨areaIndex (1,4,9),true,(471363/1000000)⟩, ⟨areaIndex (1,3,4),true,(438861/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[172, 179, 212, 27, 29, 183, 180],⟨areaIndex (4,7,8),true,(20727/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[172, 34, 207, 1, 227, 19, 18],⟨areaIndex (0,4,7),true,(297151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[167, 8, 22, 208, 225, 219, 40],⟨areaIndex (0,7,8),true,(4541/25000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 29, 197, 199, 12, 46],⟨areaIndex (2,3,7),true,(6867/40000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[162, 184, 5, 191, 21, 18],⟨areaIndex (0,4,8),true,(167847/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[163, 185, 6, 192, 1, 201, 195],⟨areaIndex (2,7,8),true,(107727/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 190],⟨areaIndex (2,3,5),true,(707577/1000000)⟩⟩, .regular ⟨.polynomial 42,[35, 5, 203],⟨areaIndex (0,2,4),true,(257983/500000)⟩⟩,
   .regular ⟨.polynomial 0,[225, 3, 195],⟨areaIndex (0,3,4),true,(353847/1000000)⟩⟩, .regular ⟨.polynomial 44,[41, 221, 15],⟨areaIndex (0,3,9),true,(491161/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[8, 222, 33],⟨areaIndex (0,4,9),true,(273787/500000)⟩⟩, .regular ⟨.polynomial 45,[8, 223, 14],⟨areaIndex (0,8,9),true,(208373/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(208373/500000)⟩, ⟨areaIndex (0,4,9),true,(273787/500000)⟩, ⟨areaIndex (0,3,9),true,(491161/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(353847/1000000)⟩, ⟨areaIndex (0,2,4),true,(257983/500000)⟩, ⟨areaIndex (2,3,5),true,(707577/1000000)⟩,
   ⟨areaIndex (2,7,8),true,(107727/1000000)⟩, ⟨areaIndex (0,4,8),true,(167847/1000000)⟩, ⟨areaIndex (2,3,7),true,(6867/40000)⟩,
   ⟨areaIndex (0,7,8),true,(4541/25000)⟩, ⟨areaIndex (0,4,7),true,(297151/1000000)⟩, ⟨areaIndex (4,7,8),true,(20727/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 46,[12, 218, 8],⟨areaIndex (1,2,3),true,(201123/500000)⟩⟩, .regular ⟨.polynomial 60,[15, 33, 16],⟨areaIndex (1,8,9),true,(184241/500000)⟩⟩,
   .regular ⟨.polynomial 48,[201, 198, 13],⟨areaIndex (3,4,7),true,(57927/200000)⟩⟩, .regular ⟨.polynomial 49,[202, 16, 195],⟨areaIndex (3,4,9),true,(82023/250000)⟩⟩,
   .regular ⟨.polynomial 50,[201, 17, 35],⟨areaIndex (3,5,9),true,(115589/250000)⟩⟩, .regular ⟨.polynomial 4,[26, 211, 10, 213, 21],⟨areaIndex (2,3,7),true,(85841/500000)⟩⟩,
   .regular ⟨.polynomial 5,[245, 3, 9, 224, 185],⟨areaIndex (0,3,7),true,(106283/500000)⟩⟩, .regular ⟨.polynomial 7,[240, 204, 236, 12, 194],⟨areaIndex (2,3,8),true,(35683/200000)⟩⟩,
   .regular ⟨.polynomial 51,[237, 4, 10, 207, 196],⟨areaIndex (3,8,9),true,(142891/1000000)⟩⟩, .regular ⟨.polynomial 11,[12, 201, 10, 208, 179],⟨areaIndex (0,4,8),true,(33747/200000)⟩⟩,
   .regular ⟨.polynomial 14,[212, 249, 234, 9, 137, 228, 187],⟨areaIndex (0,2,7),true,(63049/500000)⟩⟩, .regular ⟨.polynomial 15,[202, 250, 235, 230, 36, 229, 188],⟨areaIndex (0,5,7),true,(105819/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(105819/500000)⟩, ⟨areaIndex (0,2,7),true,(63049/500000)⟩, ⟨areaIndex (0,4,8),true,(33747/200000)⟩,
   ⟨areaIndex (3,8,9),true,(142891/1000000)⟩, ⟨areaIndex (2,3,8),true,(35683/200000)⟩, ⟨areaIndex (0,3,7),true,(106283/500000)⟩,
   ⟨areaIndex (2,3,7),true,(85841/500000)⟩, ⟨areaIndex (3,5,9),true,(115589/250000)⟩, ⟨areaIndex (3,4,9),true,(82023/250000)⟩,
   ⟨areaIndex (3,4,7),true,(57927/200000)⟩, ⟨areaIndex (1,8,9),true,(184241/500000)⟩, ⟨areaIndex (1,2,3),true,(201123/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[32, 230, 218, 35, 220, 231, 195],⟨areaIndex (4,5,7),true,(4359/20000)⟩⟩, .regular ⟨.polynomial 19,[41, 46, 210, 17, 242, 33, 188],⟨areaIndex (0,5,8),true,(118369/500000)⟩⟩,
   .regular ⟨.polynomial 57,[37, 220, 11, 31, 232, 34, 138],⟨areaIndex (1,4,7),true,(53527/250000)⟩⟩, .regular ⟨.polynomial 61,[207, 234, 13, 216, 37, 212, 143],⟨areaIndex (1,4,8),true,(46543/250000)⟩⟩,
   .regular ⟨.polynomial 21,[11, 224, 220, 13, 226, 3, 140],⟨areaIndex (4,7,9),true,(158849/1000000)⟩⟩, .regular ⟨.polynomial 23,[22, 209, 221, 216, 227, 212, 145],⟨areaIndex (2,4,8),true,(128617/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[258, 36, 17, 242, 257, 220, 208],⟨areaIndex (1,7,9),true,(52929/500000)⟩⟩, .regular ⟨.polynomial 53,[220, 135, 39, 10, 24, 211, 194],⟨areaIndex (5,8,9),true,(229131/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 30, 228],⟨areaIndex (0,2,4),true,(516249/1000000)⟩⟩, .regular ⟨.polynomial 24,[250, 11, 220],⟨areaIndex (0,3,4),true,(70947/200000)⟩⟩,
   .regular ⟨.polynomial 25,[251, 8, 219],⟨areaIndex (0,3,5),true,(211369/500000)⟩⟩, .regular ⟨.polynomial 26,[16, 247, 41],⟨areaIndex (0,3,9),true,(123059/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(123059/250000)⟩, ⟨areaIndex (0,3,5),true,(211369/500000)⟩, ⟨areaIndex (0,3,4),true,(70947/200000)⟩,
   ⟨areaIndex (0,2,4),true,(516249/1000000)⟩, ⟨areaIndex (5,8,9),true,(229131/1000000)⟩, ⟨areaIndex (1,7,9),true,(52929/500000)⟩,
   ⟨areaIndex (2,4,8),true,(128617/1000000)⟩, ⟨areaIndex (4,7,9),true,(158849/1000000)⟩, ⟨areaIndex (1,4,8),true,(46543/250000)⟩,
   ⟨areaIndex (1,4,7),true,(53527/250000)⟩, ⟨areaIndex (0,5,8),true,(118369/500000)⟩, ⟨areaIndex (4,5,7),true,(4359/20000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 27,[34, 248, 7],⟨areaIndex (0,4,9),true,(549/1000)⟩⟩, .regular ⟨.polynomial 28,[13, 249, 216],⟨areaIndex (0,5,9),true,(198819/500000)⟩⟩,
   .regular ⟨.polynomial 29,[38, 244, 20],⟨areaIndex (1,2,3),true,(402253/1000000)⟩⟩, .regular ⟨.polynomial 55,[186, 11, 226],⟨areaIndex (1,3,4),true,(220899/500000)⟩⟩,
   .regular ⟨.polynomial 59,[13, 9, 11],⟨areaIndex (1,4,9),true,(95763/200000)⟩⟩, .regular ⟨.polynomial 30,[21, 11, 228],⟨areaIndex (2,3,4),true,(12501/31250)⟩⟩,
   .regular ⟨.polynomial 31,[238, 236, 17],⟨areaIndex (2,4,5),true,(8079/20000)⟩⟩, .regular ⟨.polynomial 32,[230, 22, 223],⟨areaIndex (3,4,9),true,(328891/1000000)⟩⟩,
   .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 203] ⟨areaIndex (3,7,9),true,(93921/500000)⟩, .regular ⟨.polynomial 38,[6],⟨areaIndex (1,2,5),true,(402253/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[4],⟨areaIndex (2,4,5),false,(18749/31250)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[224, 243, 45, 24, 35, 151, 227],⟨areaIndex (7,8,9),true,(3581/25000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(3581/25000)⟩, ⟨areaIndex (2,4,5),false,(18749/31250)⟩, ⟨areaIndex (1,2,5),true,(402253/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(93921/500000)⟩, ⟨areaIndex (3,4,9),true,(328891/1000000)⟩, ⟨areaIndex (2,4,5),true,(8079/20000)⟩,
   ⟨areaIndex (2,3,4),true,(12501/31250)⟩, ⟨areaIndex (1,4,9),true,(95763/200000)⟩, ⟨areaIndex (1,3,4),true,(220899/500000)⟩,
   ⟨areaIndex (1,2,3),true,(402253/1000000)⟩, ⟨areaIndex (0,5,9),true,(198819/500000)⟩, ⟨areaIndex (0,4,9),true,(549/1000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[224, 235, 26, 265, 272, 254, 21],⟨areaIndex (1,7,8),true,(122043/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[225, 236, 27, 266, 13, 5],⟨areaIndex (3,8,9),true,(71609/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[222, 229, 262, 26, 278, 4, 259],⟨areaIndex (1,2,7),true,(68923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[223, 230, 263, 27, 29, 234, 231],⟨areaIndex (4,7,8),true,(51991/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[223, 34, 258, 1, 278, 19, 18],⟨areaIndex (0,4,7),true,(59637/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[218, 8, 22, 259, 276, 270, 41],⟨areaIndex (0,7,8),true,(183099/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,2,3, false⟩,[7, 29, 248, 250, 12, 47],⟨areaIndex (2,3,7),true,(21461/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,4,5, true⟩,[8, 30, 249, 251, 8],⟨areaIndex (4,5,7),false,(25873/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[214, 236, 6, 243, 22, 19],⟨areaIndex (0,4,8),true,(10573/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,2,7, true⟩,[215, 237, 7, 244, 2, 253, 247],⟨areaIndex (2,7,8),true,(107729/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[0, 242],⟨areaIndex (2,3,5),true,(707579/1000000)⟩⟩, .regular ⟨.polynomial 42,[36, 6, 255],⟨areaIndex (0,2,4),true,(517283/1000000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(517283/1000000)⟩, ⟨areaIndex (2,3,5),true,(707579/1000000)⟩, ⟨areaIndex (2,7,8),true,(107729/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10573/62500)⟩, ⟨areaIndex (4,5,7),false,(25873/62500)⟩, ⟨areaIndex (2,3,7),true,(21461/125000)⟩,
   ⟨areaIndex (0,7,8),true,(183099/1000000)⟩, ⟨areaIndex (0,4,7),true,(59637/200000)⟩, ⟨areaIndex (4,7,8),true,(51991/500000)⟩,
   ⟨areaIndex (1,2,7),true,(68923/500000)⟩, ⟨areaIndex (3,8,9),true,(71609/500000)⟩, ⟨areaIndex (1,7,8),true,(122043/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 0,[277, 3, 247],⟨areaIndex (0,3,4),true,(11099/31250)⟩⟩, .regular ⟨.polynomial 44,[42, 273, 16],⟨areaIndex (0,3,9),true,(15419/31250)⟩⟩,
   .regular ⟨.polynomial 1,[9, 274, 33],⟨areaIndex (0,4,9),true,(275017/500000)⟩⟩, .regular ⟨.polynomial 45,[9, 275, 15],⟨areaIndex (0,8,9),true,(419339/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[13, 270, 9],⟨areaIndex (1,2,3),true,(201267/500000)⟩⟩, .regular ⟨.polynomial 60,[16, 34, 17],⟨areaIndex (1,8,9),true,(371141/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[253, 250, 14],⟨areaIndex (3,4,7),true,(144991/500000)⟩⟩, .regular ⟨.polynomial 49,[254, 17, 247],⟨areaIndex (3,4,9),true,(164609/500000)⟩⟩,
   .regular ⟨.polynomial 50,[253, 18, 36],⟨areaIndex (3,5,9),true,(465349/1000000)⟩⟩, .regular ⟨.polynomial 5,[296, 2, 8, 275, 236],⟨areaIndex (0,3,7),true,(212941/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[287, 2, 8, 257, 246],⟨areaIndex (3,8,9),true,(143479/1000000)⟩⟩, .regular ⟨.polynomial 11,[10, 251, 8, 258, 229],⟨areaIndex (0,4,8),true,(169443/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(169443/1000000)⟩, ⟨areaIndex (3,8,9),true,(143479/1000000)⟩, ⟨areaIndex (0,3,7),true,(212941/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(465349/1000000)⟩, ⟨areaIndex (3,4,9),true,(164609/500000)⟩, ⟨areaIndex (3,4,7),true,(144991/500000)⟩,
   ⟨areaIndex (1,8,9),true,(371141/1000000)⟩, ⟨areaIndex (1,2,3),true,(201267/500000)⟩, ⟨areaIndex (0,8,9),true,(419339/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(275017/500000)⟩, ⟨areaIndex (0,3,9),true,(15419/31250)⟩, ⟨areaIndex (0,3,4),true,(11099/31250)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[262, 299, 284, 7, 187, 278, 237],⟨areaIndex (0,2,7),true,(63069/500000)⟩⟩, .regular ⟨.polynomial 15,[252, 300, 285, 280, 35, 279, 238],⟨areaIndex (0,5,7),true,(105837/500000)⟩⟩,
   .regular ⟨.polynomial 16,[31, 280, 268, 34, 270, 281, 245],⟨areaIndex (4,5,7),true,(54643/250000)⟩⟩, .regular ⟨.polynomial 19,[40, 45, 260, 15, 292, 32, 238],⟨areaIndex (0,5,8),true,(119017/500000)⟩⟩,
   .regular ⟨.polynomial 57,[36, 270, 9, 30, 282, 33, 188],⟨areaIndex (1,4,7),true,(107663/500000)⟩⟩, .regular ⟨.polynomial 61,[257, 284, 11, 266, 36, 262, 193],⟨areaIndex (1,4,8),true,(187377/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[9, 274, 270, 11, 276, 3, 190],⟨areaIndex (4,7,9),true,(159327/1000000)⟩⟩, .regular ⟨.polynomial 52,[307, 34, 14, 291, 306, 269, 257],⟨areaIndex (1,7,9),true,(21203/200000)⟩⟩,
   .regular ⟨.polynomial 53,[269, 184, 37, 9, 21, 260, 243],⟨areaIndex (5,8,9),true,(114953/500000)⟩⟩, .regular ⟨.polynomial 54,[8, 28, 277],⟨areaIndex (0,2,4),true,(517323/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[299, 10, 269],⟨areaIndex (0,3,4),true,(355443/1000000)⟩⟩, .regular ⟨.polynomial 25,[300, 7, 268],⟨areaIndex (0,3,5),true,(212017/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(212017/500000)⟩, ⟨areaIndex (0,3,4),true,(355443/1000000)⟩, ⟨areaIndex (0,2,4),true,(517323/1000000)⟩,
   ⟨areaIndex (5,8,9),true,(114953/500000)⟩, ⟨areaIndex (1,7,9),true,(21203/200000)⟩, ⟨areaIndex (4,7,9),true,(159327/1000000)⟩,
   ⟨areaIndex (1,4,8),true,(187377/1000000)⟩, ⟨areaIndex (1,4,7),true,(107663/500000)⟩, ⟨areaIndex (0,5,8),true,(119017/500000)⟩,
   ⟨areaIndex (4,5,7),true,(54643/250000)⟩, ⟨areaIndex (0,5,7),true,(105837/500000)⟩, ⟨areaIndex (0,2,7),true,(63069/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 26,[14, 296, 39],⟨areaIndex (0,3,9),true,(493783/1000000)⟩⟩, .regular ⟨.polynomial 27,[32, 297, 6],⟨areaIndex (0,4,9),true,(34407/62500)⟩⟩,
   .regular ⟨.polynomial 28,[12, 298, 265],⟨areaIndex (0,5,9),true,(198837/500000)⟩⟩, .regular ⟨.polynomial 55,[234, 9, 274],⟨areaIndex (1,3,4),true,(443003/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[11, 8, 9],⟨areaIndex (1,4,9),true,(120167/250000)⟩⟩, .regular ⟨.polynomial 31,[285, 283, 14],⟨areaIndex (2,4,5),true,(101143/250000)⟩⟩,
   .regular ⟨.polynomial 32,[277, 19, 270],⟨areaIndex (3,4,9),true,(329479/1000000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 250] ⟨areaIndex (3,7,9),true,(94089/500000)⟩,
   .regular ⟨.polynomial 38,[27],⟨areaIndex (1,2,5),true,(201267/500000)⟩⟩, .regular ⟨.polynomial 39,[34],⟨areaIndex (3,4,5),false,(292421/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[271, 290, 41, 21, 30, 198, 274],⟨areaIndex (7,8,9),true,(14359/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[271, 282, 23, 312, 319, 301, 18],⟨areaIndex (1,7,8),true,(7641/62500)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(7641/62500)⟩, ⟨areaIndex (7,8,9),true,(14359/100000)⟩, ⟨areaIndex (3,4,5),false,(292421/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(201267/500000)⟩, ⟨areaIndex (3,7,9),true,(94089/500000)⟩, ⟨areaIndex (3,4,9),true,(329479/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(101143/250000)⟩, ⟨areaIndex (1,4,9),true,(120167/250000)⟩, ⟨areaIndex (1,3,4),true,(443003/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(198837/500000)⟩, ⟨areaIndex (0,4,9),true,(34407/62500)⟩, ⟨areaIndex (0,3,9),true,(493783/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[272, 283, 24, 313, 11, 5],⟨areaIndex (3,8,9),true,(14359/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[269, 276, 309, 23, 325, 4, 306],⟨areaIndex (1,2,7),true,(137887/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[270, 277, 310, 24, 26, 281, 278],⟨areaIndex (4,7,8),true,(20817/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[270, 44, 305, 1, 325, 17, 16],⟨areaIndex (0,4,7),true,(37311/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[265, 8, 20, 306, 323, 317, 36],⟨areaIndex (0,7,8),true,(183541/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[259, 281, 4, 288, 18, 15],⟨areaIndex (0,4,8),true,(10599/62500)⟩⟩,
   .regular ⟨.polynomial 42,[29, 2, 298],⟨areaIndex (0,2,4),true,(258813/500000)⟩⟩, .regular ⟨.polynomial 0,[320, 1, 290],⟨areaIndex (0,3,4),true,(5556/15625)⟩⟩,
   .regular ⟨.polynomial 44,[34, 316, 12],⟨areaIndex (0,3,9),true,(494119/1000000)⟩⟩, .regular ⟨.polynomial 1,[5, 317, 26],⟨areaIndex (0,4,9),true,(110163/200000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 318, 11],⟨areaIndex (0,8,9),true,(420131/1000000)⟩⟩, .regular ⟨.polynomial 46,[9, 313, 52],⟨areaIndex (1,2,3),true,(16103/40000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(16103/40000)⟩, ⟨areaIndex (0,8,9),true,(420131/1000000)⟩, ⟨areaIndex (0,4,9),true,(110163/200000)⟩,
   ⟨areaIndex (0,3,9),true,(494119/1000000)⟩, ⟨areaIndex (0,3,4),true,(5556/15625)⟩, ⟨areaIndex (0,2,4),true,(258813/500000)⟩,
   ⟨areaIndex (0,4,8),true,(10599/62500)⟩, ⟨areaIndex (0,7,8),true,(183541/1000000)⟩, ⟨areaIndex (0,4,7),true,(37311/125000)⟩,
   ⟨areaIndex (4,7,8),true,(20817/200000)⟩, ⟨areaIndex (1,2,7),true,(137887/1000000)⟩, ⟨areaIndex (3,8,9),true,(14359/100000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 60,[12, 28, 13],⟨areaIndex (1,8,9),true,(371861/1000000)⟩⟩, .regular ⟨.polynomial 48,[296, 293, 10],⟨areaIndex (3,4,7),true,(58017/200000)⟩⟩,
   .regular ⟨.polynomial 49,[297, 13, 290],⟨areaIndex (3,4,9),true,(32959/100000)⟩⟩, .regular ⟨.polynomial 50,[296, 14, 30],⟨areaIndex (3,5,9),true,(7289/15625)⟩⟩,
   .regular ⟨.polynomial 5,[339, 2, 8, 318, 279],⟨areaIndex (0,3,7),true,(42611/200000)⟩⟩, .regular ⟨.polynomial 51,[330, 2, 8, 300, 289],⟨areaIndex (3,8,9),true,(35917/250000)⟩⟩,
   .regular ⟨.polynomial 11,[10, 294, 8, 301, 272],⟨areaIndex (0,4,8),true,(169667/1000000)⟩⟩, .regular ⟨.polynomial 14,[305, 342, 327, 7, 230, 321, 280],⟨areaIndex (0,2,7),true,(1971/15625)⟩⟩,
   .regular ⟨.polynomial 15,[295, 343, 328, 323, 29, 322, 281],⟨areaIndex (0,5,7),true,(211679/1000000)⟩⟩, .regular ⟨.polynomial 16,[27, 323, 311, 29, 313, 324, 288],⟨areaIndex (4,5,7),true,(109413/500000)⟩⟩,
   .regular ⟨.polynomial 19,[34, 88, 303, 15, 335, 28, 281],⟨areaIndex (0,5,8),true,(23847/100000)⟩⟩, .regular ⟨.polynomial 57,[31, 313, 9, 26, 325, 29, 231],⟨areaIndex (1,4,7),true,(6739/31250)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (1,4,7),true,(6739/31250)⟩, ⟨areaIndex (0,5,8),true,(23847/100000)⟩, ⟨areaIndex (4,5,7),true,(109413/500000)⟩,
   ⟨areaIndex (0,5,7),true,(211679/1000000)⟩, ⟨areaIndex (0,2,7),true,(1971/15625)⟩, ⟨areaIndex (0,4,8),true,(169667/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(35917/250000)⟩, ⟨areaIndex (0,3,7),true,(42611/200000)⟩, ⟨areaIndex (3,5,9),true,(7289/15625)⟩,
   ⟨areaIndex (3,4,9),true,(32959/100000)⟩, ⟨areaIndex (3,4,7),true,(58017/200000)⟩, ⟨areaIndex (1,8,9),true,(371861/1000000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 61,[300, 327, 11, 309, 31, 305, 236],⟨areaIndex (1,4,8),true,(187683/1000000)⟩⟩, .regular ⟨.polynomial 21,[9, 317, 313, 11, 319, 3, 233],⟨areaIndex (4,7,9),true,(79751/500000)⟩⟩,
   .regular ⟨.polynomial 52,[350, 30, 14, 334, 349, 312, 300],⟨areaIndex (1,7,9),true,(21211/200000)⟩⟩, .regular ⟨.polynomial 53,[312, 227, 33, 9, 64, 303, 286],⟨areaIndex (5,8,9),true,(230187/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[8, 24, 320],⟨areaIndex (0,2,4),true,(8088/15625)⟩⟩, .regular ⟨.polynomial 24,[342, 10, 312],⟨areaIndex (0,3,4),true,(355667/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[343, 7, 311],⟨areaIndex (0,3,5),true,(42447/100000)⟩⟩, .regular ⟨.polynomial 26,[14, 339, 35],⟨areaIndex (0,3,9),true,(494233/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[28, 340, 6],⟨areaIndex (0,4,9),true,(55099/100000)⟩⟩, .regular ⟨.polynomial 55,[276, 8, 316],⟨areaIndex (1,3,4),true,(443309/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 7, 8],⟨areaIndex (1,4,9),true,(96241/200000)⟩⟩, .regular ⟨.polynomial 31,[327, 325, 13],⟨areaIndex (2,4,5),true,(202413/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(202413/500000)⟩, ⟨areaIndex (1,4,9),true,(96241/200000)⟩, ⟨areaIndex (1,3,4),true,(443309/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(55099/100000)⟩, ⟨areaIndex (0,3,9),true,(494233/1000000)⟩, ⟨areaIndex (0,3,5),true,(42447/100000)⟩,
   ⟨areaIndex (0,3,4),true,(355667/1000000)⟩, ⟨areaIndex (0,2,4),true,(8088/15625)⟩, ⟨areaIndex (5,8,9),true,(230187/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(21211/200000)⟩, ⟨areaIndex (4,7,9),true,(79751/500000)⟩, ⟨areaIndex (1,4,8),true,(187683/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 32,[319, 18, 312],⟨areaIndex (3,4,9),true,(82417/250000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 292] ⟨areaIndex (3,7,9),true,(94143/500000)⟩,
   .regular ⟨.polynomial 38,[26],⟨areaIndex (1,2,5),true,(16103/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[312, 331, 35, 19, 28, 239, 315],⟨areaIndex (7,8,9),true,(8981/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[312, 323, 21, 353, 360, 342, 16],⟨areaIndex (1,7,8),true,(15289/125000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[313, 324, 22, 354, 9, 4],⟨areaIndex (3,8,9),true,(143701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[310, 317, 350, 21, 366, 3, 347],⟨areaIndex (1,2,7),true,(137893/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[311, 318, 351, 22, 24, 322, 319],⟨areaIndex (4,7,8),true,(104117/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[311, 85, 346, 1, 366, 15, 14],⟨areaIndex (0,4,7),true,(298579/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[306, 7, 18, 347, 364, 358, 34],⟨areaIndex (0,7,8),true,(91839/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[300, 322, 4, 329, 16, 13],⟨areaIndex (0,4,8),true,(33943/200000)⟩⟩, .regular ⟨.polynomial 42,[27, 2, 339],⟨areaIndex (0,2,4),true,(517723/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(517723/1000000)⟩, ⟨areaIndex (0,4,8),true,(33943/200000)⟩, ⟨areaIndex (0,7,8),true,(91839/500000)⟩,
   ⟨areaIndex (0,4,7),true,(298579/1000000)⟩, ⟨areaIndex (4,7,8),true,(104117/1000000)⟩, ⟨areaIndex (1,2,7),true,(137893/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(143701/1000000)⟩, ⟨areaIndex (1,7,8),true,(15289/125000)⟩, ⟨areaIndex (7,8,9),true,(8981/62500)⟩,
   ⟨areaIndex (1,2,5),true,(16103/40000)⟩, ⟨areaIndex (3,7,9),true,(94143/500000)⟩, ⟨areaIndex (3,4,9),true,(82417/250000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 0,[361, 1, 331],⟨areaIndex (0,3,4),true,(71143/200000)⟩⟩, .regular ⟨.polynomial 44,[32, 357, 11],⟨areaIndex (0,3,9),true,(494341/1000000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 358, 24],⟨areaIndex (0,4,9),true,(551081/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 359, 11],⟨areaIndex (0,8,9),true,(210187/500000)⟩⟩,
   .regular ⟨.polynomial 46,[9, 354, 93],⟨areaIndex (1,2,3),true,(402581/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 26, 13],⟨areaIndex (1,8,9),true,(372063/1000000)⟩⟩,
   .regular ⟨.polynomial 48,[337, 334, 10],⟨areaIndex (3,4,7),true,(290117/1000000)⟩⟩, .regular ⟨.polynomial 49,[338, 13, 331],⟨areaIndex (3,4,9),true,(329701/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[337, 14, 28],⟨areaIndex (3,5,9),true,(58361/125000)⟩⟩, .regular ⟨.polynomial 5,[380, 2, 8, 359, 320],⟨areaIndex (0,3,7),true,(213091/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[371, 2, 8, 341, 330],⟨areaIndex (3,8,9),true,(71863/500000)⟩⟩, .regular ⟨.polynomial 11,[10, 335, 8, 342, 313],⟨areaIndex (0,4,8),true,(169741/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(169741/1000000)⟩, ⟨areaIndex (3,8,9),true,(71863/500000)⟩, ⟨areaIndex (0,3,7),true,(213091/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(58361/125000)⟩, ⟨areaIndex (3,4,9),true,(329701/1000000)⟩, ⟨areaIndex (3,4,7),true,(290117/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(372063/1000000)⟩, ⟨areaIndex (1,2,3),true,(402581/1000000)⟩, ⟨areaIndex (0,8,9),true,(210187/500000)⟩,
   ⟨areaIndex (0,4,9),true,(551081/1000000)⟩, ⟨areaIndex (0,3,9),true,(494341/1000000)⟩, ⟨areaIndex (0,3,4),true,(71143/200000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 14,[346, 383, 368, 7, 271, 362, 321],⟨areaIndex (0,2,7),true,(25229/200000)⟩⟩, .regular ⟨.polynomial 16,[25, 363, 351, 27, 353, 364, 328],⟨areaIndex (4,5,7),true,(27363/125000)⟩⟩,
   .regular ⟨.polynomial 19,[31, 128, 343, 14, 375, 26, 321],⟨areaIndex (0,5,8),true,(238621/1000000)⟩⟩, .regular ⟨.polynomial 57,[29, 353, 8, 24, 365, 27, 271],⟨areaIndex (1,4,7),true,(215733/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[340, 367, 10, 349, 29, 345, 276],⟨areaIndex (1,4,8),true,(187771/1000000)⟩⟩, .regular ⟨.polynomial 21,[8, 357, 353, 10, 359, 3, 273],⟨areaIndex (4,7,9),true,(3989/25000)⟩⟩,
   .regular ⟨.polynomial 52,[390, 28, 13, 374, 389, 352, 340],⟨areaIndex (1,7,9),true,(26517/250000)⟩⟩, .regular ⟨.polynomial 53,[352, 267, 31, 8, 104, 343, 326],⟨areaIndex (5,8,9),true,(230289/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[7, 23, 360],⟨areaIndex (0,2,4),true,(129431/250000)⟩⟩, .regular ⟨.polynomial 24,[382, 9, 352],⟨areaIndex (0,3,4),true,(355741/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[383, 7, 351],⟨areaIndex (0,3,5),true,(424621/1000000)⟩⟩, .regular ⟨.polynomial 26,[13, 379, 33],⟨areaIndex (0,3,9),true,(494377/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(494377/1000000)⟩, ⟨areaIndex (0,3,5),true,(424621/1000000)⟩, ⟨areaIndex (0,3,4),true,(355741/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(129431/250000)⟩, ⟨areaIndex (5,8,9),true,(230289/1000000)⟩, ⟨areaIndex (1,7,9),true,(26517/250000)⟩,
   ⟨areaIndex (4,7,9),true,(3989/25000)⟩, ⟨areaIndex (1,4,8),true,(187771/1000000)⟩, ⟨areaIndex (1,4,7),true,(215733/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(238621/1000000)⟩, ⟨areaIndex (4,5,7),true,(27363/125000)⟩, ⟨areaIndex (0,2,7),true,(25229/200000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 27,[27, 380, 6],⟨areaIndex (0,4,9),true,(551139/1000000)⟩⟩, .regular ⟨.polynomial 55,[316, 8, 356],⟨areaIndex (1,3,4),true,(443397/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 7, 8],⟨areaIndex (1,4,9),true,(481361/1000000)⟩⟩, .regular ⟨.polynomial 31,[367, 365, 13],⟨areaIndex (2,4,5),true,(50613/125000)⟩⟩,
   .regular ⟨.polynomial 32,[359, 17, 352],⟨areaIndex (3,4,9),true,(164863/500000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 332] ⟨areaIndex (3,7,9),true,(188319/1000000)⟩,
   .regular ⟨.polynomial 38,[25],⟨areaIndex (1,2,5),true,(402581/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[352, 371, 34, 18, 27, 279, 355],⟨areaIndex (7,8,9),true,(143729/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[352, 363, 20, 393, 400, 382, 16],⟨areaIndex (1,7,8),true,(122327/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[353, 364, 21, 394, 9, 4],⟨areaIndex (3,8,9),true,(143737/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 7,1,2, false⟩,[350, 357, 390, 61, 406, 3, 387],⟨areaIndex (1,2,7),true,(68947/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[351, 358, 391, 62, 23, 362, 359],⟨areaIndex (4,7,8),true,(1627/15625)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(1627/15625)⟩, ⟨areaIndex (1,2,7),true,(68947/500000)⟩, ⟨areaIndex (3,8,9),true,(143737/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(122327/1000000)⟩, ⟨areaIndex (7,8,9),true,(143729/1000000)⟩, ⟨areaIndex (1,2,5),true,(402581/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(188319/1000000)⟩, ⟨areaIndex (3,4,9),true,(164863/500000)⟩, ⟨areaIndex (2,4,5),true,(50613/125000)⟩,
   ⟨areaIndex (1,4,9),true,(481361/1000000)⟩, ⟨areaIndex (1,3,4),true,(443397/1000000)⟩, ⟨areaIndex (0,4,9),true,(551139/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[351, 125, 386, 1, 406, 15, 14],⟨areaIndex (0,4,7),true,(298607/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[346, 7, 18, 387, 404, 398, 33],⟨areaIndex (0,7,8),true,(183719/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[340, 362, 4, 369, 16, 13],⟨areaIndex (0,4,8),true,(169757/1000000)⟩⟩, .regular ⟨.polynomial 42,[26, 2, 379],⟨areaIndex (0,2,4),true,(64719/125000)⟩⟩,
   .regular ⟨.polynomial 0,[401, 1, 371],⟨areaIndex (0,3,4),true,(355757/1000000)⟩⟩, .regular ⟨.polynomial 44,[31, 397, 11],⟨areaIndex (0,3,9),true,(49441/100000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 398, 24],⟨areaIndex (0,4,9),true,(551167/1000000)⟩⟩, .regular ⟨.polynomial 45,[5, 399, 11],⟨areaIndex (0,8,9),true,(13139/31250)⟩⟩,
   .regular ⟨.polynomial 46,[9, 394, 133],⟨areaIndex (1,2,3),true,(201291/500000)⟩⟩, .regular ⟨.polynomial 60,[12, 26, 13],⟨areaIndex (1,8,9),true,(93031/250000)⟩⟩,
   .regular ⟨.polynomial 48,[377, 374, 10],⟨areaIndex (3,4,7),true,(18133/62500)⟩⟩, .regular ⟨.polynomial 49,[378, 13, 371],⟨areaIndex (3,4,9),true,(329737/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(329737/1000000)⟩, ⟨areaIndex (3,4,7),true,(18133/62500)⟩, ⟨areaIndex (1,8,9),true,(93031/250000)⟩,
   ⟨areaIndex (1,2,3),true,(201291/500000)⟩, ⟨areaIndex (0,8,9),true,(13139/31250)⟩, ⟨areaIndex (0,4,9),true,(551167/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(49441/100000)⟩, ⟨areaIndex (0,3,4),true,(355757/1000000)⟩, ⟨areaIndex (0,2,4),true,(64719/125000)⟩,
   ⟨areaIndex (0,4,8),true,(169757/1000000)⟩, ⟨areaIndex (0,7,8),true,(183719/1000000)⟩, ⟨areaIndex (0,4,7),true,(298607/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 50,[377, 14, 28],⟨areaIndex (3,5,9),true,(233513/500000)⟩⟩, .regular ⟨.polynomial 5,[420, 2, 8, 399, 360],⟨areaIndex (0,3,7),true,(213103/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[411, 2, 8, 381, 370],⟨areaIndex (3,8,9),true,(2246/15625)⟩⟩, .regular ⟨.polynomial 11,[10, 375, 8, 382, 353],⟨areaIndex (0,4,8),true,(33953/200000)⟩⟩,
   .regular ⟨.polynomial 16,[24, 402, 390, 26, 392, 403, 367],⟨areaIndex (4,5,7),true,(218927/1000000)⟩⟩, .regular ⟨.polynomial 19,[30, 167, 382, 13, 414, 25, 360],⟨areaIndex (0,5,8),true,(238671/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[28, 392, 7, 23, 404, 26, 310],⟨areaIndex (1,4,7),true,(215757/1000000)⟩⟩, .regular ⟨.polynomial 61,[379, 406, 9, 388, 28, 384, 315],⟨areaIndex (1,4,8),true,(187797/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 396, 392, 9, 398, 3, 312],⟨areaIndex (4,7,9),true,(7979/50000)⟩⟩, .regular ⟨.polynomial 52,[429, 27, 12, 413, 428, 391, 379],⟨areaIndex (1,7,9),true,(106071/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[391, 306, 30, 7, 143, 382, 365],⟨areaIndex (5,8,9),true,(230321/1000000)⟩⟩, .regular ⟨.polynomial 24,[420, 7, 390],⟨areaIndex (0,3,4),true,(71153/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(71153/200000)⟩, ⟨areaIndex (5,8,9),true,(230321/1000000)⟩, ⟨areaIndex (1,7,9),true,(106071/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(7979/50000)⟩, ⟨areaIndex (1,4,8),true,(187797/1000000)⟩, ⟨areaIndex (1,4,7),true,(215757/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(238671/1000000)⟩, ⟨areaIndex (4,5,7),true,(218927/1000000)⟩, ⟨areaIndex (0,4,8),true,(33953/200000)⟩,
   ⟨areaIndex (3,8,9),true,(2246/15625)⟩, ⟨areaIndex (0,3,7),true,(213103/1000000)⟩, ⟨areaIndex (3,5,9),true,(233513/500000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 25,[421, 6, 389],⟨areaIndex (0,3,5),true,(424671/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 417, 31],⟨areaIndex (0,3,9),true,(247211/500000)⟩⟩,
   .regular ⟨.polynomial 27,[25, 418, 5],⟨areaIndex (0,4,9),true,(551187/1000000)⟩⟩, .regular ⟨.polynomial 55,[354, 7, 394],⟨areaIndex (1,3,4),true,(443423/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 6, 7],⟨areaIndex (1,4,9),true,(7522/15625)⟩⟩, .regular ⟨.polynomial 31,[405, 403, 12],⟨areaIndex (2,4,5),true,(404927/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[397, 15, 390],⟨areaIndex (3,4,9),true,(20609/62500)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 370] ⟨areaIndex (3,7,9),true,(188329/1000000)⟩,
   .regular ⟨.polynomial 38,[23],⟨areaIndex (1,2,5),true,(201291/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[390, 409, 32, 56, 25, 317, 393],⟨areaIndex (7,8,9),true,(71869/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[390, 401, 18, 431, 438, 420, 15],⟨areaIndex (1,7,8),true,(122331/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[391, 402, 19, 432, 9, 4],⟨areaIndex (3,8,9),true,(35937/250000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(35937/250000)⟩, ⟨areaIndex (1,7,8),true,(122331/1000000)⟩, ⟨areaIndex (7,8,9),true,(71869/500000)⟩,
   ⟨areaIndex (1,2,5),true,(201291/500000)⟩, ⟨areaIndex (3,7,9),true,(188329/1000000)⟩, ⟨areaIndex (3,4,9),true,(20609/62500)⟩,
   ⟨areaIndex (2,4,5),true,(404927/1000000)⟩, ⟨areaIndex (1,4,9),true,(7522/15625)⟩, ⟨areaIndex (1,3,4),true,(443423/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(551187/1000000)⟩, ⟨areaIndex (0,3,9),true,(247211/500000)⟩, ⟨areaIndex (0,3,5),true,(424671/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[388, 395, 428, 99, 20, 399, 396],⟨areaIndex (4,7,8),true,(26033/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[388, 162, 423, 38, 443, 33, 13],⟨areaIndex (0,4,7),true,(37327/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[383, 6, 16, 424, 441, 435, 30],⟨areaIndex (0,7,8),true,(45933/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[377, 399, 3, 406, 15, 12],⟨areaIndex (0,4,8),true,(16977/100000)⟩⟩,
   .regular ⟨.polynomial 42,[63, 2, 416],⟨areaIndex (0,2,4),true,(517761/1000000)⟩⟩, .regular ⟨.polynomial 0,[438, 1, 408],⟨areaIndex (0,3,4),true,(35577/100000)⟩⟩,
   .regular ⟨.polynomial 44,[28, 434, 10],⟨areaIndex (0,3,9),true,(15451/31250)⟩⟩, .regular ⟨.polynomial 1,[5, 435, 22],⟨areaIndex (0,4,9),true,(137799/250000)⟩⟩,
   .regular ⟨.polynomial 45,[5, 436, 10],⟨areaIndex (0,8,9),true,(42047/100000)⟩⟩, .regular ⟨.polynomial 60,[10, 23, 11],⟨areaIndex (1,8,9),true,(18607/50000)⟩⟩,
   .regular ⟨.polynomial 48,[413, 410, 9],⟨areaIndex (3,4,7),true,(72533/250000)⟩⟩, .regular ⟨.polynomial 49,[414, 11, 407],⟨areaIndex (3,4,9),true,(82437/250000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,4,9),true,(82437/250000)⟩, ⟨areaIndex (3,4,7),true,(72533/250000)⟩, ⟨areaIndex (1,8,9),true,(18607/50000)⟩,
   ⟨areaIndex (0,8,9),true,(42047/100000)⟩, ⟨areaIndex (0,4,9),true,(137799/250000)⟩, ⟨areaIndex (0,3,9),true,(15451/31250)⟩,
   ⟨areaIndex (0,3,4),true,(35577/100000)⟩, ⟨areaIndex (0,2,4),true,(517761/1000000)⟩, ⟨areaIndex (0,4,8),true,(16977/100000)⟩,
   ⟨areaIndex (0,7,8),true,(45933/250000)⟩, ⟨areaIndex (0,4,7),true,(37327/125000)⟩, ⟨areaIndex (4,7,8),true,(26033/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 50,[413, 12, 25],⟨areaIndex (3,5,9),true,(467069/1000000)⟩⟩, .regular ⟨.polynomial 5,[456, 2, 7, 435, 396],⟨areaIndex (0,3,7),true,(213107/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[447, 2, 7, 417, 406],⟨areaIndex (3,8,9),true,(23/160)⟩⟩, .regular ⟨.polynomial 11,[9, 411, 7, 418, 389],⟨areaIndex (0,4,8),true,(169773/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[22, 438, 426, 24, 428, 439, 403],⟨areaIndex (4,5,7),true,(109467/500000)⟩⟩, .regular ⟨.polynomial 19,[28, 203, 418, 12, 450, 23, 396],⟨areaIndex (0,5,8),true,(238687/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[26, 428, 7, 21, 440, 24, 346],⟨areaIndex (1,4,7),true,(53941/250000)⟩⟩, .regular ⟨.polynomial 61,[415, 442, 9, 424, 26, 420, 351],⟨areaIndex (1,4,8),true,(37561/200000)⟩⟩,
   .regular ⟨.polynomial 21,[7, 432, 428, 9, 434, 3, 348],⟨areaIndex (4,7,9),true,(79793/500000)⟩⟩, .regular ⟨.polynomial 52,[465, 25, 48, 449, 464, 427, 415],⟨areaIndex (1,7,9),true,(13259/125000)⟩⟩,
   .regular ⟨.polynomial 53,[427, 342, 28, 7, 179, 418, 401],⟨areaIndex (5,8,9),true,(230331/1000000)⟩⟩, .regular ⟨.polynomial 24,[456, 7, 426],⟨areaIndex (0,3,4),true,(355773/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(355773/1000000)⟩, ⟨areaIndex (5,8,9),true,(230331/1000000)⟩, ⟨areaIndex (1,7,9),true,(13259/125000)⟩,
   ⟨areaIndex (4,7,9),true,(79793/500000)⟩, ⟨areaIndex (1,4,8),true,(37561/200000)⟩, ⟨areaIndex (1,4,7),true,(53941/250000)⟩,
   ⟨areaIndex (0,5,8),true,(238687/1000000)⟩, ⟨areaIndex (4,5,7),true,(109467/500000)⟩, ⟨areaIndex (0,4,8),true,(169773/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(23/160)⟩, ⟨areaIndex (0,3,7),true,(213107/1000000)⟩, ⟨areaIndex (3,5,9),true,(467069/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 25,[457, 6, 425],⟨areaIndex (0,3,5),true,(424687/1000000)⟩⟩, .regular ⟨.polynomial 26,[11, 453, 29],⟨areaIndex (0,3,9),true,(123609/250000)⟩⟩,
   .regular ⟨.polynomial 27,[24, 454, 5],⟨areaIndex (0,4,9),true,(275601/500000)⟩⟩, .regular ⟨.polynomial 55,[390, 7, 430],⟨areaIndex (1,3,4),true,(443431/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 6, 7],⟨areaIndex (1,4,9),true,(240711/500000)⟩⟩, .regular ⟨.polynomial 31,[441, 439, 12],⟨areaIndex (2,4,5),true,(202467/500000)⟩⟩,
   .regular ⟨.polynomial 32,[433, 15, 426],⟨areaIndex (3,4,9),true,(1319/4000)⟩⟩, .support 56 ⟨areaIndex (3,4,9), areaIndex (3,4,7), areaIndex (3,7,9), (1023/1000)⟩ [0, 406] ⟨areaIndex (3,7,9),true,(188333/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,2,4), 7,8,9, true⟩,[425, 444, 30, 91, 23, 352, 428],⟨areaIndex (7,8,9),true,(143741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 8,1,7, false⟩,[425, 436, 17, 466, 473, 455, 14],⟨areaIndex (1,7,8),true,(30583/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,3,4), 8,3,9, true⟩,[426, 437, 18, 467, 8, 3],⟨areaIndex (3,8,9),true,(143751/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 7,4,8, true⟩,[423, 430, 463, 134, 19, 434, 431],⟨areaIndex (4,7,8),true,(104133/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104133/1000000)⟩, ⟨areaIndex (3,8,9),true,(143751/1000000)⟩, ⟨areaIndex (1,7,8),true,(30583/250000)⟩,
   ⟨areaIndex (7,8,9),true,(143741/1000000)⟩, ⟨areaIndex (3,7,9),true,(188333/1000000)⟩, ⟨areaIndex (3,4,9),true,(1319/4000)⟩,
   ⟨areaIndex (2,4,5),true,(202467/500000)⟩, ⟨areaIndex (1,4,9),true,(240711/500000)⟩, ⟨areaIndex (1,3,4),true,(443431/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(275601/500000)⟩, ⟨areaIndex (0,3,9),true,(123609/250000)⟩, ⟨areaIndex (0,3,5),true,(424687/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,0,4, true⟩,[423, 197, 458, 73, 478, 31, 12],⟨areaIndex (0,4,7),true,(298619/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,0,8, true⟩,[418, 5, 15, 459, 476, 470, 28],⟨areaIndex (0,7,8),true,(22967/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,9), 8,0,4, true⟩,[412, 434, 3, 441, 14, 11],⟨areaIndex (0,4,8),true,(6791/40000)⟩⟩, .regular ⟨.polynomial 42,[98, 2, 451],⟨areaIndex (0,2,4),true,(129441/250000)⟩⟩,
   .regular ⟨.polynomial 0,[473, 1, 443],⟨areaIndex (0,3,4),true,(14231/40000)⟩⟩, .regular ⟨.polynomial 44,[27, 469, 9],⟨areaIndex (0,3,9),true,(12361/25000)⟩⟩,
   .regular ⟨.polynomial 1,[5, 470, 21],⟨areaIndex (0,4,9),true,(110241/200000)⟩⟩, .regular ⟨.polynomial 45,[5, 471, 10],⟨areaIndex (0,8,9),true,(420477/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[10, 22, 11],⟨areaIndex (1,8,9),true,(74429/200000)⟩⟩, .regular ⟨.polynomial 48,[448, 445, 9],⟨areaIndex (3,4,7),true,(290133/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[449, 11, 442],⟨areaIndex (3,4,9),true,(329751/1000000)⟩⟩, .regular ⟨.polynomial 50,[448, 12, 24],⟨areaIndex (3,5,9),true,(233541/500000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(233541/500000)⟩, ⟨areaIndex (3,4,9),true,(329751/1000000)⟩, ⟨areaIndex (3,4,7),true,(290133/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(74429/200000)⟩, ⟨areaIndex (0,8,9),true,(420477/1000000)⟩, ⟨areaIndex (0,4,9),true,(110241/200000)⟩,
   ⟨areaIndex (0,3,9),true,(12361/25000)⟩, ⟨areaIndex (0,3,4),true,(14231/40000)⟩, ⟨areaIndex (0,2,4),true,(129441/250000)⟩,
   ⟨areaIndex (0,4,8),true,(6791/40000)⟩, ⟨areaIndex (0,7,8),true,(22967/125000)⟩, ⟨areaIndex (0,4,7),true,(298619/1000000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 62,[222, 456, 462, 18, 376],⟨areaIndex (2,4,9),true,(164573/1000000)⟩⟩, .regular ⟨.polynomial 51,[482, 2, 7, 452, 441],⟨areaIndex (3,8,9),true,(17969/125000)⟩⟩,
   .regular ⟨.polynomial 11,[9, 446, 7, 453, 424],⟨areaIndex (0,4,8),true,(10611/62500)⟩⟩, .regular ⟨.polynomial 16,[21, 473, 461, 23, 463, 474, 438],⟨areaIndex (4,5,7),true,(27367/125000)⟩⟩,
   .regular ⟨.polynomial 19,[27, 238, 453, 12, 485, 22, 431],⟨areaIndex (0,5,8),true,(59673/250000)⟩⟩, .regular ⟨.polynomial 61,[449, 476, 8, 458, 24, 454, 385],⟨areaIndex (1,4,8),true,(187807/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[6, 466, 462, 8, 468, 2, 382],⟨areaIndex (4,7,9),true,(39897/250000)⟩⟩, .regular ⟨.polynomial 53,[460, 375, 25, 5, 212, 451, 434],⟨areaIndex (5,8,9),true,(115167/500000)⟩⟩,
   .regular ⟨.polynomial 25,[489, 3, 457],⟨areaIndex (0,3,5),true,(106173/250000)⟩⟩, .regular ⟨.polynomial 27,[20, 485, 2],⟨areaIndex (0,4,9),true,(551207/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[421, 4, 461],⟨areaIndex (1,3,4),true,(443433/1000000)⟩⟩, .regular ⟨.polynomial 31,[471, 469, 7],⟨areaIndex (2,4,5),true,(50617/125000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(50617/125000)⟩, ⟨areaIndex (1,3,4),true,(443433/1000000)⟩, ⟨areaIndex (0,4,9),true,(551207/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(106173/250000)⟩, ⟨areaIndex (5,8,9),true,(115167/500000)⟩, ⟨areaIndex (4,7,9),true,(39897/250000)⟩,
   ⟨areaIndex (1,4,8),true,(187807/1000000)⟩, ⟨areaIndex (0,5,8),true,(59673/250000)⟩, ⟨areaIndex (4,5,7),true,(27367/125000)⟩,
   ⟨areaIndex (0,4,8),true,(10611/62500)⟩, ⟨areaIndex (3,8,9),true,(17969/125000)⟩, ⟨areaIndex (2,4,9),true,(164573/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 34,[461, 10, 4],⟨areaIndex (3,5,9),true,(233543/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(233543/500000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(106173/250000)⟩, ⟨areaIndex (0,3,5),false,(641309/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(10611/62500)⟩, ⟨areaIndex (0,4,8),false,(347207/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(551207/1000000)⟩, ⟨areaIndex (0,4,9),false,(390510841049/500000000000)⟩, ⟨areaIndex (0,8,9),true,(420477/1000000)⟩,
   ⟨areaIndex (0,8,9),false,(158687/250000)⟩, ⟨areaIndex (1,2,3),true,(201291/500000)⟩, ⟨areaIndex (1,2,3),false,(667415043/1000000000)⟩,
   ⟨areaIndex (1,2,5),true,(201291/500000)⟩, ⟨areaIndex (1,2,5),false,(735849/1000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,9),false,(147794535801/500000000000)⟩, ⟨areaIndex (1,3,4),true,(443433/1000000)⟩, ⟨areaIndex (1,3,5),true,(361418235897/500000000000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,4),true,(12501/31250)⟩, ⟨areaIndex (2,3,5),true,(707579/1000000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(50617/125000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(128617/1000000)⟩, ⟨areaIndex (2,4,9),true,(164573/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),false,(292421/1000000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩,
   ⟨areaIndex (3,5,9),true,(233543/500000)⟩, ⟨areaIndex (3,5,9),false,(97577/125000)⟩, ⟨areaIndex (4,5,7),true,(27367/125000)⟩,
   ⟨areaIndex (4,5,7),false,(25873/62500)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,8),false,(138492322881/500000000000)⟩,
   ⟨areaIndex (4,8,9),true,(93/1000)⟩]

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
  have hsub : exported.all (state36.contains) = true := by decide +kernel
  intro e he
  exact hb37 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCEF.RmpmpmpmmphhhStage2
