module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage EF_HA/rmmmpmmpp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmppStage0

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((121957/1000000),(292401/1000000)), ((109697/1000000),(371581/1000000)), ((89183/200000),(435261/500000)), ((83567/200000),(83771/100000)), ((109697/1000000),(553011/1000000)), ((520483/1000000),(96447/100000)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((414027/1000000),(907/1000)), ((259997/500000),(907/1000)), ((202697/1000000),(332367/500000)), ((88807/250000),(371247/500000)), ((411087/500000),(1)), ((122103/1000000),(672527/1000000))]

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
   Bracket.fact (1,7,8) true, Bracket.fact (2,7,8) true, Bracket.fact (7,8,9) true,
   Bracket.fact (3,7,8) true, Bracket.fact (4,7,8) false, Bracket.fact (5,7,8) false,
   Bracket.fact (0,3,7) true, Bracket.fact (0,3,8) true, Bracket.fact (0,2,7) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,7,9) false, Bracket.fact (1,3,7) true,
   Bracket.fact (0,2,8) true, Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (0,4,7) false, Bracket.fact (0,4,8) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) false,
   Bracket.fact (1,4,8) false, Bracket.fact (4,7,9) true, Bracket.fact (5,8,9) true,
   Bracket.fact (1,5,7) false, Bracket.fact (1,5,8) false, Bracket.fact (1,4,7) false,
   Bracket.fact (4,8,9) true, Bracket.fact (5,7,9) false, Bracket.fact (3,5,8) true]

def seeds : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(34991276109/50000000000)⟩, ⟨areaIndex (3,4,5),false,(67035309141/125000000000)⟩, ⟨areaIndex (2,4,9),false,(390100341443/500000000000)⟩,
   ⟨areaIndex (2,3,4),false,(41786909039/50000000000)⟩, ⟨areaIndex (1,5,9),false,(932444728729/1000000000000)⟩, ⟨areaIndex (1,4,9),false,(890303/1000000)⟩,
   ⟨areaIndex (1,3,4),false,(890303/1000000)⟩, ⟨areaIndex (1,2,4),false,(30433/40000)⟩, ⟨areaIndex (0,5,9),false,(842513/1000000)⟩,
   ⟨areaIndex (0,4,9),false,(439013492119/500000000000)⟩, ⟨areaIndex (0,4,5),false,(465918956643/1000000000000)⟩, ⟨areaIndex (0,3,5),false,(842513/1000000)⟩,
   ⟨areaIndex (0,3,4),false,(422793035517/500000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩,
   ⟨areaIndex (4,7,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(279/1000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,8,9),true,(93/1000)⟩, ⟨areaIndex (3,7,9),true,(93/1000)⟩,
   ⟨areaIndex (3,7,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(279/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩,
   ⟨areaIndex (2,5,8),true,(93/1000)⟩, ⟨areaIndex (2,5,7),true,(279/1000)⟩, ⟨areaIndex (2,4,9),true,(279/1000)⟩,
   ⟨areaIndex (2,4,8),true,(93/1000)⟩, ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(279/1000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(26945353609/62500000000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,9),true,(347/500)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,4,7),true,(279/1000)⟩,
   ⟨areaIndex (1,3,9),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(60292619189/125000000000)⟩, ⟨areaIndex (1,3,4),true,(347/500)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(279/1000)⟩, ⟨areaIndex (0,4,9),true,(347/500)⟩,
   ⟨areaIndex (0,4,7),true,(279/1000)⟩, ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),true,(279/1000)⟩,
   ⟨areaIndex (0,3,4),true,(347/500)⟩, ⟨areaIndex (0,2,4),true,(173802260291/500000000000)⟩, ⟨areaIndex (0,2,3),true,(25389343837/100000000000)⟩,
   ⟨areaIndex (0,1,9),true,(2507147257/25000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(109697/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(77206964483/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (4,5,9) true false
      [((-1),[4, 13]), ((-1),[5, 12]), ((1),[4, 5]), ((1),[12])] (34991276109/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (3,4,5) true false
      [((1),[4, 5]), ((-1),[3, 4]), ((-1),[5]), ((1),[])] (67035309141/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (390100341443/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (41786909039/50000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (932444728729/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (890303/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true false
      [((1),[]), ((-1),[1]), ((-1),[3, 4]), ((1),[1, 3])] (890303/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (30433/40000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (842513/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (439013492119/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (465918956643/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (842513/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,4) true false
      [((1),[]), ((-1),[0]), ((-1),[3, 4]), ((1),[0, 4])] (422793035517/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (26945353609/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (60292619189/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (173802260291/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true true
      [((-1),[2, 3]), ((1),[0, 2]), ((-1),[0])] (25389343837/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,9) true true
      [((-1),[1, 13]), ((1),[0, 1]), ((-1),[0, 12])] (2507147257/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,4) true true
      [((-1),[1]), ((1),[0, 1]), ((-1),[0, 4])] (109697/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (77206964483/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,3,4) 7

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,3,4) 7

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .fan (3,4,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨1,2,3,4,9⟩

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨3,0,2,4,9⟩

def clause4 : Clause := [(relation4.index facts false).getD []]

def relation5 : Relation := .plucker ⟨3,0,4,5,7⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨3,1,4,5,7⟩

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .plucker ⟨3,1,5,7,9⟩

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .plucker ⟨4,0,1,3,8⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨4,0,3,7,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨7,0,3,4,5⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,1,2,3,4⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 0 4 3 5 7 9

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 0 4 3 5 8 9

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 0 8 4 5 7 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 3 5 0 4 7 9

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .six 3 5 1 4 7 9

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 3 5 2 4 7 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 4 9 2 3 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 7 0 3 4 9

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 0 1 3 4

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .six 7 8 0 3 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (0,4,7,9)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (0,5,8,9)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (1,4,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (1,4,7,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (2,3,4,7)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (2,4,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,4,5,7)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (3,4,7,8)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (4,5,7,9)

def clause31 : Clause := [(relation31.index facts false).getD []]

def relation32 : Relation := .affine (4,7,8,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def terms33 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(0,3,4)]), ((-1),[(0,7,8)]), ((-1),[(3,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((-10137/20000),[]), ((-1),[(0,4,9)]), ((-1),[(0,7,8)]), ((-1),[(7,8,9)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 0 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(1,3,4)]), ((-1),[(1,7,8)]), ((-1),[(3,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 3 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,4,9)]), ((-1),[(1,7,8)]), ((-1),[(7,8,9)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 1 9 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation40 : Relation := .fan (0,3,5) 8

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (0,4,7) 8

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (0,5,7) 8

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (1,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (2,3,4) 7

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .fan (2,4,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,5,9) 8

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .fan (4,8,9) 7

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .plucker ⟨1,0,2,4,9⟩

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .plucker ⟨3,1,2,4,9⟩

def clause49 : Clause := [(relation49.index facts false).getD []]

def relation50 : Relation := .plucker ⟨3,2,4,5,7⟩

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .plucker ⟨4,0,1,8,9⟩

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .plucker ⟨7,0,4,8,9⟩

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .six 0 7 1 4 8 9

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .six 1 4 0 3 7 8

def clause54 : Clause := [(relation54.index facts true).getD []]

def relation55 : Relation := .six 1 4 0 7 8 9

def clause55 : Clause := [(relation55.index facts true).getD []]

def relation56 : Relation := .six 1 8 0 3 4 5

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 5 8 0 3 4 9

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 7 8 0 2 3 4

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .affine (1,5,8,9)

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .affine (2,5,7,8)

def clause60 : Clause := [(relation60.index facts false).getD []]

def terms61 : SignedPoly := [((1),[]), ((-1),[(0,1,3)]), ((-1),[(0,3,4)])]

def clause61 : Clause := [(terms61.index facts).getD []]

theorem clause61_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause61).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms61 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms61,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms62 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause62 : Clause := [(terms62.index facts).getD []]

theorem clause62_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause62).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms62 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms62,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation63 : Relation := .fan (0,4,9) 7

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .fan (1,4,9) 7

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .fan (2,4,5) 8

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .fan (3,4,8) 7

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .plucker ⟨0,1,2,3,8⟩

def clause67 : Clause := [(relation67.index facts false).getD []]

def relation68 : Relation := .plucker ⟨3,0,5,7,9⟩

def clause68 : Clause := [(relation68.index facts true).getD []]

def relation69 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause69 : Clause := [(relation69.index facts false).getD []]

def relation70 : Relation := .plucker ⟨8,0,3,4,7⟩

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .plucker ⟨9,0,1,2,4⟩

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (1,5,7,8)

def clause72 : Clause := [(relation72.index facts false).getD []]

def relation73 : Relation := .affine (2,4,5,8)

def clause73 : Clause := [(relation73.index facts true).getD []]

def relation74 : Relation := .fan (0,2,4) 8

def clause74 : Clause := [(relation74.index facts true).getD []]

def relation75 : Relation := .fan (0,5,9) 8

def clause75 : Clause := [(relation75.index facts false).getD []]

def relation76 : Relation := .fan (1,3,5) 8

def clause76 : Clause := [(relation76.index facts true).getD []]

def relation77 : Relation := .plucker ⟨4,0,1,5,9⟩

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨7,0,3,5,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 1 4 3 5 8 9

def clause79 : Clause := [(relation79.index facts false).getD []]

def relation80 : Relation := .six 1 8 0 4 5 9

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .six 4 9 0 3 5 7

def clause81 : Clause := [(relation81.index facts true).getD []]

def relation82 : Relation := .six 4 9 1 3 5 7

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨4,1,3,7,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .plucker ⟨7,0,4,5,9⟩

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .plucker ⟨8,0,1,4,9⟩

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .affine (0,2,4,8)

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,0,3,4,9⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .plucker ⟨7,2,3,5,9⟩

def clause88 : Clause := [(relation88.index facts true).getD []]

def relation89 : Relation := .affine (0,3,4,8)

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .fan (1,3,4) 8

def clause90 : Clause := [(relation90.index facts true).getD []]

def relation91 : Relation := .plucker ⟨0,1,2,3,5⟩

def clause91 : Clause := [(relation91.index facts false).getD []]

def relation92 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .plucker ⟨9,0,3,5,7⟩

def clause93 : Clause := [(relation93.index facts false).getD []]

def relation94 : Relation := .plucker ⟨0,4,7,8,9⟩

def clause94 : Clause := [(relation94.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   clause33_holds S hbox hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   clause37_holds S hs,
   clause38_holds S hs,
   clause39_holds S hs,
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 false (by decide) (by decide +kernel),
   clause61_holds S hbox hs,
   clause62_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation74 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation75 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation76 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation94 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[12, 48, 25],⟨areaIndex (0,3,7),false,(473587/1000000)⟩⟩, .regular ⟨.polynomial 1,[7, 39, 26],⟨areaIndex (1,3,7),false,(518303/1000000)⟩⟩,
   .regular ⟨.polynomial 2,[3, 27, 24],⟨areaIndex (4,5,7),false,(350283/1000000)⟩⟩, .regular ⟨.polynomial 3,[46, 42, 45, 44, 8],⟨areaIndex (1,2,3),true,(50819/500000)⟩⟩,
   .regular ⟨.polynomial 4,[57, 27, 55, 37, 7],⟨areaIndex (0,3,9),true,(2637/25000)⟩⟩, .regular ⟨.polynomial 5,[56, 27, 55, 30, 6],⟨areaIndex (0,3,7),true,(168733/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[47, 28, 46, 31, 7],⟨areaIndex (1,3,7),true,(50999/250000)⟩⟩, .regular ⟨.polynomial 7,[47, 27, 46, 29, 5],⟨areaIndex (3,5,9),true,(51617/500000)⟩⟩,
   .regular ⟨.polynomial 8,[64, 32, 59, 45, 14],⟨areaIndex (0,4,8),true,(10687/100000)⟩⟩, .regular ⟨.polynomial 9,[60, 24, 57, 32, 18],⟨areaIndex (3,4,7),true,(103059/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[58, 32, 56, 0, 9],⟨areaIndex (4,5,7),true,(57751/500000)⟩⟩, .regular ⟨.polynomial 11,[53, 34, 47, 44, 13],⟨areaIndex (1,3,9),true,(9381/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(9381/100000)⟩, ⟨areaIndex (4,5,7),true,(57751/500000)⟩, ⟨areaIndex (3,4,7),true,(103059/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(10687/100000)⟩, ⟨areaIndex (3,5,9),true,(51617/500000)⟩, ⟨areaIndex (1,3,7),true,(50999/250000)⟩,
   ⟨areaIndex (0,3,7),true,(168733/1000000)⟩, ⟨areaIndex (0,3,9),true,(2637/25000)⟩, ⟨areaIndex (1,2,3),true,(50819/500000)⟩,
   ⟨areaIndex (4,5,7),false,(350283/1000000)⟩, ⟨areaIndex (1,3,7),false,(518303/1000000)⟩, ⟨areaIndex (0,3,7),false,(473587/1000000)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 59, 32, 61, 4, 60, 24],⟨areaIndex (5,7,9),true,(60309/500000)⟩⟩, .regular ⟨.polynomial 13,[26, 64, 32, 62, 5, 4, 22],⟨areaIndex (3,5,8),true,(95923/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[1, 5, 29, 59, 31, 58, 11],⟨areaIndex (0,8,9),true,(27113/200000)⟩⟩, .regular ⟨.polynomial 15,[63, 7, 30, 65, 62, 37, 16],⟨areaIndex (0,7,9),true,(222441/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[54, 8, 31, 56, 52, 38, 17],⟨areaIndex (1,7,9),true,(257703/1000000)⟩⟩, .regular ⟨.polynomial 17,[48, 9, 32, 51, 46, 39, 18],⟨areaIndex (2,7,9),true,(141049/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[52, 33, 40, 47, 46, 41, 18],⟨areaIndex (2,3,7),true,(26289/200000)⟩⟩, .regular ⟨.polynomial 19,[42, 65, 66, 41, 14, 8, 31],⟨areaIndex (5,7,9),true,(121421/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[77, 36, 61, 64, 76, 41, 32],⟨areaIndex (1,7,8),true,(843/8000)⟩⟩, .regular ⟨.polynomial 21,[44, 65, 68, 42, 16, 37, 33],⟨areaIndex (7,8,9),true,(98157/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 66, 38],⟨areaIndex (0,4,7),true,(29287/100000)⟩⟩, .regular ⟨.polynomial 23,[32, 7, 38],⟨areaIndex (0,4,7),false,(281293/500000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(281293/500000)⟩, ⟨areaIndex (0,4,7),true,(29287/100000)⟩, ⟨areaIndex (7,8,9),true,(98157/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(843/8000)⟩, ⟨areaIndex (5,7,9),true,(121421/1000000)⟩, ⟨areaIndex (2,3,7),true,(26289/200000)⟩,
   ⟨areaIndex (2,7,9),true,(141049/1000000)⟩, ⟨areaIndex (1,7,9),true,(257703/1000000)⟩, ⟨areaIndex (0,7,9),true,(222441/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(27113/200000)⟩, ⟨areaIndex (3,5,8),true,(95923/1000000)⟩, ⟨areaIndex (5,7,9),true,(60309/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[69, 9, 37],⟨areaIndex (0,5,9),true,(64313/200000)⟩⟩, .regular ⟨.polynomial 25,[62, 4, 41],⟨areaIndex (1,4,7),true,(2331/8000)⟩⟩,
   .regular ⟨.polynomial 26,[31, 9, 41],⟨areaIndex (1,4,7),false,(1349/2500)⟩⟩, .regular ⟨.polynomial 27,[8, 58, 17],⟨areaIndex (2,3,4),true,(20469/62500)⟩⟩,
   .regular ⟨.polynomial 28,[59, 10, 43],⟨areaIndex (2,4,9),true,(327049/1000000)⟩⟩, .regular ⟨.polynomial 29,[19, 51, 18],⟨areaIndex (3,4,5),true,(311561/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[20, 51, 46],⟨areaIndex (3,4,8),true,(289059/1000000)⟩⟩, .regular ⟨.polynomial 31,[20, 46, 11],⟨areaIndex (4,5,9),true,(329923/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[48, 47, 10],⟨areaIndex (4,8,9),true,(284157/1000000)⟩⟩, .regular ⟨.polynomial 33,[65],⟨areaIndex (2,4,9),false,(721/1000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,3,5),false,(688439/1000000)⟩⟩, .regular ⟨.polynomial 35,[67],⟨areaIndex (2,3,4),false,(721/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(721/1000)⟩, ⟨areaIndex (2,3,5),false,(688439/1000000)⟩, ⟨areaIndex (2,4,9),false,(721/1000)⟩,
   ⟨areaIndex (4,8,9),true,(284157/1000000)⟩, ⟨areaIndex (4,5,9),true,(329923/1000000)⟩, ⟨areaIndex (3,4,8),true,(289059/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(311561/1000000)⟩, ⟨areaIndex (2,4,9),true,(327049/1000000)⟩, ⟨areaIndex (2,3,4),true,(20469/62500)⟩,
   ⟨areaIndex (1,4,7),false,(1349/2500)⟩, ⟨areaIndex (1,4,7),true,(2331/8000)⟩, ⟨areaIndex (0,5,9),true,(64313/200000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,3,4), 7,1,2, false⟩,[48, 26, 13, 30, 94, 32, 79],⟨areaIndex (1,2,7),true,(133107/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,0,3, false⟩,[13, 53, 81, 28, 88, 31],⟨areaIndex (0,3,8),true,(18347/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,2, false⟩,[14, 54, 82, 29, 96, 81, 1],⟨areaIndex (1,2,8),true,(65683/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[15, 55, 83, 30, 96, 80, 32],⟨areaIndex (1,3,8),true,(25303/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[16, 56, 84, 31, 94, 76, 23],⟨areaIndex (1,8,9),true,(114167/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,0,5, false⟩,[50, 56, 25, 18, 51, 49],⟨areaIndex (0,5,7),false,(164467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[51, 57, 26, 19, 93, 65],⟨areaIndex (3,4,7),true,(6533/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,4,5, false⟩,[52, 58, 27, 20, 92, 11],⟨areaIndex (4,5,7),true,(119897/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[2, 58, 88, 89, 97, 78, 25],⟨areaIndex (2,3,8),true,(191119/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[3, 59, 89, 90, 40, 37, 65],⟨areaIndex (3,8,9),true,(9621/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,0,4, true⟩,[52, 15, 83, 6, 102, 97],⟨areaIndex (0,4,8),true,(10811/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[53, 16, 84, 7, 89, 80, 18],⟨areaIndex (2,8,9),true,(79759/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(79759/500000)⟩, ⟨areaIndex (0,4,8),true,(10811/100000)⟩, ⟨areaIndex (3,8,9),true,(9621/100000)⟩,
   ⟨areaIndex (2,3,8),true,(191119/1000000)⟩, ⟨areaIndex (4,5,7),true,(119897/1000000)⟩, ⟨areaIndex (3,4,7),true,(6533/62500)⟩,
   ⟨areaIndex (0,5,7),false,(164467/250000)⟩, ⟨areaIndex (1,8,9),true,(114167/500000)⟩, ⟨areaIndex (1,3,8),true,(25303/100000)⟩,
   ⟨areaIndex (1,2,8),true,(65683/500000)⟩, ⟨areaIndex (0,3,8),true,(18347/125000)⟩, ⟨areaIndex (1,2,7),true,(133107/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[54, 17, 85, 8, 54],⟨areaIndex (3,4,8),false,(544273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[22, 65, 28, 86, 104, 98, 95],⟨areaIndex (0,5,8),true,(125057/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[55, 65, 33, 24, 107, 62, 45],⟨areaIndex (0,3,7),false,(214933/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[56, 66, 34, 25, 105, 60],⟨areaIndex (0,7,9),false,(488477/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,1,3, true⟩,[57, 67, 35, 26, 58, 40],⟨areaIndex (1,3,7),false,(475227/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[57, 66, 12, 88, 46, 75, 73],⟨areaIndex (3,7,8),true,(10407/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[19, 40, 81, 9, 112, 111, 109],⟨areaIndex (0,1,8),true,(6331/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,4, false⟩,[56, 11, 77, 12, 67, 104],⟨areaIndex (0,4,7),false,(258003/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[57, 12, 78, 13, 67, 66],⟨areaIndex (0,5,7),false,(61299/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[58, 13, 79, 14, 52, 104, 32],⟨areaIndex (0,7,9),true,(31207/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[59, 14, 80, 15, 30, 92],⟨areaIndex (2,3,7),true,(70413/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[60, 15, 81, 16, 92, 30, 85],⟨areaIndex (2,7,9),true,(169841/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(169841/1000000)⟩, ⟨areaIndex (2,3,7),true,(70413/500000)⟩, ⟨areaIndex (0,7,9),true,(31207/125000)⟩,
   ⟨areaIndex (0,5,7),false,(61299/100000)⟩, ⟨areaIndex (0,4,7),false,(258003/500000)⟩, ⟨areaIndex (0,1,8),true,(6331/62500)⟩,
   ⟨areaIndex (3,7,8),true,(10407/100000)⟩, ⟨areaIndex (1,3,7),false,(475227/1000000)⟩, ⟨areaIndex (0,7,9),false,(488477/1000000)⟩,
   ⟨areaIndex (0,3,7),false,(214933/500000)⟩, ⟨areaIndex (0,5,8),true,(125057/1000000)⟩, ⟨areaIndex (3,4,8),false,(544273/1000000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[61, 16, 82, 17, 14, 27, 73],⟨areaIndex (7,8,9),true,(126867/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[12, 77, 7, 18, 118, 117, 6],⟨areaIndex (0,1,7),true,(55989/500000)⟩⟩,
   .regular ⟨.polynomial 36,[106, 8],⟨areaIndex (0,3,4),true,(8799/12500)⟩⟩, .regular ⟨.polynomial 37,[107, 2],⟨areaIndex (0,4,9),true,(726717/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[43, 10],⟨areaIndex (1,3,4),true,(143259/200000)⟩⟩, .regular ⟨.polynomial 39,[44, 4],⟨areaIndex (1,4,9),true,(184773/250000)⟩⟩,
   .regular ⟨.polynomial 40,[28, 16, 52],⟨areaIndex (0,3,5),true,(91939/250000)⟩⟩, .regular ⟨.polynomial 41,[20, 111, 83],⟨areaIndex (0,4,7),true,(29411/100000)⟩⟩,
   .regular ⟨.polynomial 42,[18, 112, 82],⟨areaIndex (0,5,7),true,(311057/1000000)⟩⟩, .regular ⟨.polynomial 43,[30, 106, 99],⟨areaIndex (1,2,4),true,(158683/500000)⟩⟩,
   .regular ⟨.polynomial 44,[11, 101, 27],⟨areaIndex (2,3,4),true,(169177/500000)⟩⟩, .regular ⟨.polynomial 45,[102, 11, 86],⟨areaIndex (2,4,9),true,(355841/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,9),true,(355841/1000000)⟩, ⟨areaIndex (2,3,4),true,(169177/500000)⟩, ⟨areaIndex (1,2,4),true,(158683/500000)⟩,
   ⟨areaIndex (0,5,7),true,(311057/1000000)⟩, ⟨areaIndex (0,4,7),true,(29411/100000)⟩, ⟨areaIndex (0,3,5),true,(91939/250000)⟩,
   ⟨areaIndex (1,4,9),true,(184773/250000)⟩, ⟨areaIndex (1,3,4),true,(143259/200000)⟩, ⟨areaIndex (0,4,9),true,(726717/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(8799/12500)⟩, ⟨areaIndex (0,1,7),true,(55989/500000)⟩, ⟨areaIndex (7,8,9),true,(126867/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 46,[99, 24, 85],⟨areaIndex (2,5,9),true,(172759/500000)⟩⟩, .regular ⟨.polynomial 2,[30, 95, 29],⟨areaIndex (3,4,5),true,(12697/40000)⟩⟩,
   .regular ⟨.polynomial 47,[90, 89, 13],⟨areaIndex (4,8,9),true,(312867/1000000)⟩⟩, .regular ⟨.polynomial 48,[133, 9, 131, 117, 82],⟨areaIndex (0,1,9),true,(12969/125000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 64, 118, 11, 81],⟨areaIndex (1,2,3),true,(108263/1000000)⟩⟩, .regular ⟨.polynomial 4,[130, 100, 14, 110, 41],⟨areaIndex (0,3,9),true,(24709/200000)⟩⟩,
   .regular ⟨.polynomial 5,[15, 100, 11, 35, 79],⟨areaIndex (0,3,7),true,(193751/1000000)⟩⟩, .regular ⟨.polynomial 49,[2, 102, 14, 112, 43],⟨areaIndex (1,3,9),true,(106357/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[15, 102, 120, 37, 81],⟨areaIndex (1,3,7),true,(218231/1000000)⟩⟩, .regular ⟨.polynomial 7,[121, 101, 1, 103, 28],⟨areaIndex (3,5,9),true,(23041/200000)⟩⟩,
   .regular ⟨.polynomial 50,[11, 104, 116, 39, 83],⟨areaIndex (2,3,7),true,(142707/1000000)⟩⟩, .regular ⟨.polynomial 51,[139, 8, 19, 120, 88],⟨areaIndex (0,4,8),true,(114461/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(114461/1000000)⟩, ⟨areaIndex (2,3,7),true,(142707/1000000)⟩, ⟨areaIndex (3,5,9),true,(23041/200000)⟩,
   ⟨areaIndex (1,3,7),true,(218231/1000000)⟩, ⟨areaIndex (1,3,9),true,(106357/1000000)⟩, ⟨areaIndex (0,3,7),true,(193751/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(24709/200000)⟩, ⟨areaIndex (1,2,3),true,(108263/1000000)⟩, ⟨areaIndex (0,1,9),true,(12969/125000)⟩,
   ⟨areaIndex (4,8,9),true,(312867/1000000)⟩, ⟨areaIndex (3,4,5),true,(12697/40000)⟩, ⟨areaIndex (2,5,9),true,(172759/500000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 9,[21, 99, 16, 107, 93],⟨areaIndex (3,4,7),true,(10571/100000)⟩⟩, .regular ⟨.polynomial 10,[17, 107, 16, 0, 34],⟨areaIndex (4,5,7),true,(70061/500000)⟩⟩,
   .regular ⟨.polynomial 52,[18, 25, 130, 101, 34],⟨areaIndex (4,7,8),true,(23523/250000)⟩⟩, .regular ⟨.polynomial 11,[129, 110, 21, 120, 53],⟨areaIndex (1,3,9),true,(107329/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[125, 30, 13, 26, 22, 132, 32],⟨areaIndex (1,8,9),true,(246097/1000000)⟩⟩, .regular ⟨.polynomial 54,[10, 126, 35, 145, 133, 24, 62],⟨areaIndex (0,3,8),true,(178003/1000000)⟩⟩,
   .regular ⟨.polynomial 55,[134, 24, 29, 146, 32, 127, 63],⟨areaIndex (0,8,9),true,(196201/1000000)⟩⟩, .regular ⟨.polynomial 56,[17, 36, 140, 51, 24, 128, 103],⟨areaIndex (1,5,8),true,(106301/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[24, 10, 107, 25, 28, 114, 93],⟨areaIndex (0,7,9),true,(12649/50000)⟩⟩, .regular ⟨.polynomial 16,[67, 11, 108, 133, 27, 115, 94],⟨areaIndex (1,7,9),true,(274409/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[117, 25, 30, 116, 16, 8, 106],⟨areaIndex (5,7,9),true,(13461/100000)⟩⟩, .regular ⟨.polynomial 57,[32, 108, 118, 45, 17, 113, 104],⟨areaIndex (3,5,8),true,(10089/100000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(10089/100000)⟩, ⟨areaIndex (5,7,9),true,(13461/100000)⟩, ⟨areaIndex (1,7,9),true,(274409/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(12649/50000)⟩, ⟨areaIndex (1,5,8),true,(106301/1000000)⟩, ⟨areaIndex (0,8,9),true,(196201/1000000)⟩,
   ⟨areaIndex (0,3,8),true,(178003/1000000)⟩, ⟨areaIndex (1,8,9),true,(246097/1000000)⟩, ⟨areaIndex (1,3,9),true,(107329/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(23523/250000)⟩, ⟨areaIndex (4,5,7),true,(70061/500000)⟩, ⟨areaIndex (3,4,7),true,(10571/100000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 20,[153, 9, 31, 140, 152, 42, 108],⟨areaIndex (1,7,8),true,(109463/1000000)⟩⟩, .regular ⟨.polynomial 58,[150, 10, 26, 141, 149, 43, 109],⟨areaIndex (2,7,8),true,(54123/500000)⟩⟩,
   .regular ⟨.polynomial 22,[14, 142, 11],⟨areaIndex (0,4,7),true,(301553/1000000)⟩⟩, .regular ⟨.polynomial 24,[49, 8, 112],⟨areaIndex (0,5,9),true,(207129/500000)⟩⟩,
   .regular ⟨.polynomial 25,[137, 3, 13],⟨areaIndex (1,4,7),true,(59311/200000)⟩⟩, .regular ⟨.polynomial 26,[106, 7, 116],⟨areaIndex (1,4,7),false,(261447/500000)⟩⟩,
   .regular ⟨.polynomial 59,[10, 13, 115],⟨areaIndex (1,5,9),true,(222699/500000)⟩⟩, .regular ⟨.polynomial 27,[20, 134, 18],⟨areaIndex (2,3,4),true,(341417/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[131, 6, 118],⟨areaIndex (2,5,7),true,(147123/500000)⟩⟩, .regular ⟨.polynomial 29,[20, 127, 19],⟨areaIndex (3,4,5),true,(21177/62500)⟩⟩,
   .regular ⟨.polynomial 30,[21, 52, 19],⟨areaIndex (3,4,8),true,(4748/15625)⟩⟩, .regular ⟨.polynomial 31,[21, 122, 12],⟨areaIndex (4,5,9),true,(91933/250000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (4,5,9),true,(91933/250000)⟩, ⟨areaIndex (3,4,8),true,(4748/15625)⟩, ⟨areaIndex (3,4,5),true,(21177/62500)⟩,
   ⟨areaIndex (2,5,7),true,(147123/500000)⟩, ⟨areaIndex (2,3,4),true,(341417/1000000)⟩, ⟨areaIndex (1,5,9),true,(222699/500000)⟩,
   ⟨areaIndex (1,4,7),false,(261447/500000)⟩, ⟨areaIndex (1,4,7),true,(59311/200000)⟩, ⟨areaIndex (0,5,9),true,(207129/500000)⟩,
   ⟨areaIndex (0,4,7),true,(301553/1000000)⟩, ⟨areaIndex (2,7,8),true,(54123/500000)⟩, ⟨areaIndex (1,7,8),true,(109463/1000000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 32,[21, 123, 47],⟨areaIndex (4,8,9),true,(313959/1000000)⟩⟩, .regular ⟨.polynomial 61,[46],⟨areaIndex (0,1,3),false,(3701/12500)⟩⟩,
   .regular ⟨.polynomial 62,[2],⟨areaIndex (2,5,9),false,(158067/250000)⟩⟩, .regular ⟨.polynomial 62,[38],⟨areaIndex (4,5,9),false,(327241/500000)⟩⟩,
   .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,5),false,(41323/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[57, 26, 157, 29, 170, 48, 32],⟨areaIndex (1,3,8),true,(269837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[58, 27, 158, 30, 38, 48, 20],⟨areaIndex (1,8,9),true,(128057/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[124, 130, 22, 16, 52, 138],⟨areaIndex (3,4,7),true,(53249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,2,3, false⟩,[59, 130, 160, 66, 169, 150, 33],⟨areaIndex (2,3,8),true,(203333/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[60, 131, 161, 67, 39, 35, 137],⟨areaIndex (3,8,9),true,(50501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,3,4), 8,2,9, false⟩,[124, 11, 155, 4, 160, 151, 46],⟨areaIndex (2,8,9),true,(172663/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[125, 12, 156, 5, 125],⟨areaIndex (3,4,8),false,(263733/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(263733/500000)⟩, ⟨areaIndex (2,8,9),true,(172663/1000000)⟩, ⟨areaIndex (3,8,9),true,(50501/500000)⟩,
   ⟨areaIndex (2,3,8),true,(203333/1000000)⟩, ⟨areaIndex (3,4,7),true,(53249/500000)⟩, ⟨areaIndex (1,8,9),true,(128057/500000)⟩,
   ⟨areaIndex (1,3,8),true,(269837/1000000)⟩, ⟨areaIndex (2,3,5),false,(41323/62500)⟩, ⟨areaIndex (4,5,9),false,(327241/500000)⟩,
   ⟨areaIndex (2,5,9),false,(158067/250000)⟩, ⟨areaIndex (0,1,3),false,(3701/12500)⟩, ⟨areaIndex (4,8,9),true,(313959/1000000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[18, 33, 23, 157, 175, 169, 51],⟨areaIndex (0,5,8),true,(65891/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[126, 136, 27, 20, 178, 133, 43],⟨areaIndex (0,3,7),false,(104579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[127, 13, 7, 159, 179, 134, 44],⟨areaIndex (0,3,8),false,(391709/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[128, 14, 8, 160, 179, 59],⟨areaIndex (0,4,8),true,(22919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[128, 137, 9, 32, 43, 146, 144],⟨areaIndex (3,7,8),true,(10549/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 29, 152, 8, 183, 182, 180],⟨areaIndex (0,1,8),true,(50819/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[15, 139, 7, 153, 158, 18],⟨areaIndex (4,5,8),true,(95127/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[128, 41, 149, 11, 138, 137],⟨areaIndex (0,5,7),false,(121979/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[129, 42, 150, 12, 50, 64, 28],⟨areaIndex (0,7,9),true,(71469/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[130, 43, 151, 13, 41, 63, 26],⟨areaIndex (1,7,9),true,(142011/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,3, false⟩,[131, 44, 152, 14, 26, 164],⟨areaIndex (2,3,7),true,(72411/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[132, 45, 153, 15, 164, 59, 58],⟨areaIndex (2,7,9),true,(188727/1000000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(188727/1000000)⟩, ⟨areaIndex (2,3,7),true,(72411/500000)⟩, ⟨areaIndex (1,7,9),true,(142011/500000)⟩,
   ⟨areaIndex (0,7,9),true,(71469/250000)⟩, ⟨areaIndex (0,5,7),false,(121979/200000)⟩, ⟨areaIndex (4,5,8),true,(95127/1000000)⟩,
   ⟨areaIndex (0,1,8),true,(50819/500000)⟩, ⟨areaIndex (3,7,8),true,(10549/100000)⟩, ⟨areaIndex (0,4,8),true,(22919/200000)⟩,
   ⟨areaIndex (0,3,8),false,(391709/1000000)⟩, ⟨areaIndex (0,3,7),false,(104579/250000)⟩, ⟨areaIndex (0,5,8),true,(65891/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[133, 46, 154, 16, 14, 23, 145],⟨areaIndex (7,8,9),true,(4169/31250)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[13, 46, 8, 17, 190, 189, 7],⟨areaIndex (0,1,7),true,(14083/125000)⟩⟩,
   .regular ⟨.polynomial 36,[178, 9],⟨areaIndex (0,3,4),true,(35267/50000)⟩⟩, .regular ⟨.polynomial 37,[179, 2],⟨areaIndex (0,4,9),true,(366629/500000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 11],⟨areaIndex (1,3,4),true,(721803/1000000)⟩⟩, .regular ⟨.polynomial 39,[40, 4],⟨areaIndex (1,4,9),true,(749721/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 17, 42],⟨areaIndex (0,3,5),true,(16427/40000)⟩⟩, .regular ⟨.polynomial 41,[15, 183, 52],⟨areaIndex (0,4,7),true,(301687/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[149, 11, 155],⟨areaIndex (0,4,7),false,(499151/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 185, 155],⟨areaIndex (0,5,7),true,(158891/500000)⟩⟩,
   .regular ⟨.polynomial 64,[147, 12, 157],⟨areaIndex (1,4,7),false,(513281/1000000)⟩⟩, .regular ⟨.polynomial 44,[12, 174, 27],⟨areaIndex (2,3,4),true,(1076/3125)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,3,4),true,(1076/3125)⟩, ⟨areaIndex (1,4,7),false,(513281/1000000)⟩, ⟨areaIndex (0,5,7),true,(158891/500000)⟩,
   ⟨areaIndex (0,4,7),false,(499151/1000000)⟩, ⟨areaIndex (0,4,7),true,(301687/1000000)⟩, ⟨areaIndex (0,3,5),true,(16427/40000)⟩,
   ⟨areaIndex (1,4,9),true,(749721/1000000)⟩, ⟨areaIndex (1,3,4),true,(721803/1000000)⟩, ⟨areaIndex (0,4,9),true,(366629/500000)⟩,
   ⟨areaIndex (0,3,4),true,(35267/50000)⟩, ⟨areaIndex (0,1,7),true,(14083/125000)⟩, ⟨areaIndex (7,8,9),true,(4169/31250)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 65,[174, 171, 17],⟨areaIndex (2,4,5),true,(281127/1000000)⟩⟩, .regular ⟨.polynomial 45,[176, 13, 160],⟨areaIndex (2,4,9),true,(374727/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[173, 27, 159],⟨areaIndex (2,5,9),true,(358663/1000000)⟩⟩, .regular ⟨.polynomial 2,[31, 169, 61],⟨areaIndex (3,4,5),true,(16981/50000)⟩⟩,
   .regular ⟨.polynomial 66,[32, 23, 61],⟨areaIndex (3,4,8),true,(1913/6250)⟩⟩, .regular ⟨.polynomial 47,[62, 164, 16],⟨areaIndex (4,8,9),true,(641/2000)⟩⟩,
   .regular ⟨.polynomial 67,[208, 60, 24, 203, 40],⟨areaIndex (0,2,8),true,(143067/1000000)⟩⟩, .regular ⟨.polynomial 48,[209, 13, 207, 193, 158],⟨areaIndex (0,1,9),true,(105051/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[205, 175, 17, 185, 116],⟨areaIndex (0,3,9),true,(123729/1000000)⟩⟩, .regular ⟨.polynomial 5,[18, 175, 14, 37, 154],⟨areaIndex (0,3,7),true,(203871/1000000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 174, 1, 176, 32],⟨areaIndex (3,5,9),true,(14851/125000)⟩⟩, .regular ⟨.polynomial 6,[18, 177, 195, 39, 156],⟨areaIndex (1,3,7),true,(110479/500000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,3,7),true,(110479/500000)⟩, ⟨areaIndex (3,5,9),true,(14851/125000)⟩, ⟨areaIndex (0,3,7),true,(203871/1000000)⟩,
   ⟨areaIndex (0,3,9),true,(123729/1000000)⟩, ⟨areaIndex (0,1,9),true,(105051/1000000)⟩, ⟨areaIndex (0,2,8),true,(143067/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(641/2000)⟩, ⟨areaIndex (3,4,8),true,(1913/6250)⟩, ⟨areaIndex (3,4,5),true,(16981/50000)⟩,
   ⟨areaIndex (2,5,9),true,(358663/1000000)⟩, ⟨areaIndex (2,4,9),true,(374727/1000000)⟩, ⟨areaIndex (2,4,5),true,(281127/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 51,[212, 6, 20, 193, 161],⟨areaIndex (0,4,8),true,(23217/200000)⟩⟩, .regular ⟨.polynomial 9,[22, 172, 17, 180, 166],⟨areaIndex (3,4,7),true,(106663/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[13, 171, 185, 50, 47],⟨areaIndex (4,5,8),true,(1193/12500)⟩⟩, .regular ⟨.polynomial 10,[19, 181, 17, 1, 37],⟨areaIndex (4,5,7),true,(148099/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[3, 35, 204, 11, 37],⟨areaIndex (4,7,8),true,(25983/250000)⟩⟩, .regular ⟨.polynomial 71,[9, 15, 25, 203, 166],⟨areaIndex (0,2,9),true,(120811/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[204, 185, 24, 195, 128],⟨areaIndex (1,3,9),true,(1087/10000)⟩⟩, .regular ⟨.polynomial 53,[200, 34, 13, 29, 25, 207, 22],⟨areaIndex (1,8,9),true,(265289/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[10, 201, 39, 220, 208, 27, 21],⟨areaIndex (0,3,8),true,(38053/200000)⟩⟩, .regular ⟨.polynomial 55,[209, 27, 32, 221, 36, 202, 22],⟨areaIndex (0,8,9),true,(54037/250000)⟩⟩,
   .regular ⟨.polynomial 56,[18, 40, 215, 52, 27, 203, 178],⟨areaIndex (1,5,8),true,(57833/500000)⟩⟩, .regular ⟨.polynomial 18,[201, 182, 189, 21, 62, 190, 55],⟨areaIndex (2,3,7),true,(977/6250)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(977/6250)⟩, ⟨areaIndex (1,5,8),true,(57833/500000)⟩, ⟨areaIndex (0,8,9),true,(54037/250000)⟩,
   ⟨areaIndex (0,3,8),true,(38053/200000)⟩, ⟨areaIndex (1,8,9),true,(265289/1000000)⟩, ⟨areaIndex (1,3,9),true,(1087/10000)⟩,
   ⟨areaIndex (0,2,9),true,(120811/1000000)⟩, ⟨areaIndex (4,7,8),true,(25983/250000)⟩, ⟨areaIndex (4,5,7),true,(148099/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1193/12500)⟩, ⟨areaIndex (3,4,7),true,(106663/1000000)⟩, ⟨areaIndex (0,4,8),true,(23217/200000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 19,[191, 26, 32, 190, 15, 8, 180],⟨areaIndex (5,7,9),true,(68633/500000)⟩⟩, .regular ⟨.polynomial 57,[34, 182, 192, 48, 16, 10, 178],⟨areaIndex (3,5,8),true,(25529/250000)⟩⟩,
   .regular ⟨.polynomial 20,[227, 9, 33, 214, 226, 45, 182],⟨areaIndex (1,7,8),true,(2241/20000)⟩⟩, .regular ⟨.polynomial 58,[224, 10, 27, 215, 223, 46, 183],⟨areaIndex (2,7,8),true,(2811/25000)⟩⟩,
   .regular ⟨.polynomial 22,[15, 216, 11],⟨areaIndex (0,4,7),true,(313017/1000000)⟩⟩, .regular ⟨.polynomial 24,[52, 7, 186],⟨areaIndex (0,5,9),true,(44093/100000)⟩⟩,
   .regular ⟨.polynomial 25,[211, 3, 13],⟨areaIndex (1,4,7),true,(154491/500000)⟩⟩, .regular ⟨.polynomial 72,[8, 4, 189],⟨areaIndex (1,5,7),true,(80179/250000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 12, 189],⟨areaIndex (1,5,9),true,(94791/200000)⟩⟩, .regular ⟨.polynomial 27,[9, 208, 19],⟨areaIndex (2,3,4),true,(355983/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[208, 205, 19],⟨areaIndex (2,4,5),true,(1759/6250)⟩⟩, .regular ⟨.polynomial 60,[206, 7, 193],⟨areaIndex (2,5,7),true,(7461/25000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(7461/25000)⟩, ⟨areaIndex (2,4,5),true,(1759/6250)⟩, ⟨areaIndex (2,3,4),true,(355983/1000000)⟩,
   ⟨areaIndex (1,5,9),true,(94791/200000)⟩, ⟨areaIndex (1,5,7),true,(80179/250000)⟩, ⟨areaIndex (1,4,7),true,(154491/500000)⟩,
   ⟨areaIndex (0,5,9),true,(44093/100000)⟩, ⟨areaIndex (0,4,7),true,(313017/1000000)⟩, ⟨areaIndex (2,7,8),true,(2811/25000)⟩,
   ⟨areaIndex (1,7,8),true,(2241/20000)⟩, ⟨areaIndex (3,5,8),true,(25529/250000)⟩, ⟨areaIndex (5,7,9),true,(68633/500000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 29,[22, 202, 20],⟨areaIndex (3,4,5),true,(173881/500000)⟩⟩, .regular ⟨.polynomial 30,[23, 56, 20],⟨areaIndex (3,4,8),true,(63217/200000)⟩⟩,
   .regular ⟨.polynomial 31,[22, 197, 13],⟨areaIndex (4,5,9),true,(75673/200000)⟩⟩, .regular ⟨.polynomial 32,[22, 198, 50],⟨areaIndex (4,8,9),true,(16517/50000)⟩⟩,
   .regular ⟨.polynomial 61,[49],⟨areaIndex (0,1,3),false,(14733/50000)⟩⟩, .regular ⟨.polynomial 33,[6],⟨areaIndex (2,4,9),false,(4491/6250)⟩⟩,
   .regular ⟨.polynomial 62,[3],⟨areaIndex (2,5,9),false,(124327/200000)⟩⟩, .regular ⟨.polynomial 62,[40],⟨areaIndex (4,5,9),false,(641337/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[7],⟨areaIndex (2,3,5),false,(326119/500000)⟩⟩, .regular ⟨.polynomial 35,[10],⟨areaIndex (2,3,4),false,(4491/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[49, 29, 234, 33, 247, 53, 34],⟨areaIndex (1,3,8),true,(275603/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,9, false⟩,[50, 30, 235, 34, 39, 53, 61],⟨areaIndex (1,8,9),true,(53357/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(53357/200000)⟩, ⟨areaIndex (1,3,8),true,(275603/1000000)⟩, ⟨areaIndex (2,3,4),false,(4491/6250)⟩,
   ⟨areaIndex (2,3,5),false,(326119/500000)⟩, ⟨areaIndex (4,5,9),false,(641337/1000000)⟩, ⟨areaIndex (2,5,9),false,(124327/200000)⟩,
   ⟨areaIndex (2,4,9),false,(4491/6250)⟩, ⟨areaIndex (0,1,3),false,(14733/50000)⟩, ⟨areaIndex (4,8,9),true,(16517/50000)⟩,
   ⟨areaIndex (4,5,9),true,(75673/200000)⟩, ⟨areaIndex (3,4,8),true,(63217/200000)⟩, ⟨areaIndex (3,4,5),true,(173881/500000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[51, 31, 236, 35, 245, 14, 24],⟨areaIndex (2,3,8),true,(53459/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[52, 32, 237, 36, 31, 47, 61],⟨areaIndex (2,8,9),true,(91957/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[203, 209, 65, 21, 250, 199],⟨areaIndex (1,4,7),false,(494511/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[204, 210, 66, 22, 60, 218],⟨areaIndex (3,4,7),true,(107863/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[68, 210, 240, 75, 43, 41, 216],⟨areaIndex (3,8,9),true,(101621/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[203, 15, 234, 6, 203],⟨areaIndex (3,4,8),false,(5217/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 37, 27, 235, 253, 247, 56],⟨areaIndex (0,5,8),true,(135273/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[204, 214, 69, 24, 256, 211, 46],⟨areaIndex (0,3,7),false,(101181/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[205, 16, 8, 237, 257, 212, 47],⟨areaIndex (0,3,8),false,(373291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[206, 17, 9, 238, 257, 65],⟨areaIndex (0,4,8),true,(117297/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[206, 215, 10, 35, 46, 224, 222],⟨areaIndex (3,7,8),true,(52881/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 33, 230, 10, 261, 260, 258],⟨areaIndex (0,1,8),true,(25439/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(25439/250000)⟩, ⟨areaIndex (3,7,8),true,(52881/500000)⟩, ⟨areaIndex (0,4,8),true,(117297/1000000)⟩,
   ⟨areaIndex (0,3,8),false,(373291/1000000)⟩, ⟨areaIndex (0,3,7),false,(101181/250000)⟩, ⟨areaIndex (0,5,8),true,(135273/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(5217/10000)⟩, ⟨areaIndex (3,8,9),true,(101621/1000000)⟩, ⟨areaIndex (3,4,7),true,(107863/1000000)⟩,
   ⟨areaIndex (1,4,7),false,(494511/1000000)⟩, ⟨areaIndex (2,8,9),true,(91957/500000)⟩, ⟨areaIndex (2,3,8),true,(53459/250000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[17, 217, 10, 231, 25, 21],⟨areaIndex (4,5,8),true,(9871/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[206, 45, 227, 9, 216, 215],⟨areaIndex (0,5,7),false,(607751/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[207, 46, 228, 10, 53, 70, 32],⟨areaIndex (0,7,9),true,(29323/100000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[208, 47, 229, 11, 44, 69, 30],⟨areaIndex (1,7,9),true,(293327/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[209, 48, 230, 12, 241, 62, 61],⟨areaIndex (2,7,9),true,(195289/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[210, 49, 231, 13, 12, 25, 222],⟨areaIndex (7,8,9),true,(136539/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[12, 49, 7, 14, 267, 266, 6],⟨areaIndex (0,1,7),true,(1779/15625)⟩⟩, .regular ⟨.polynomial 36,[255, 8],⟨areaIndex (0,3,4),true,(176403/250000)⟩⟩,
   .regular ⟨.polynomial 37,[256, 2],⟨areaIndex (0,4,9),true,(736389/1000000)⟩⟩, .regular ⟨.polynomial 38,[42, 10],⟨areaIndex (1,3,4),true,(362331/500000)⟩⟩,
   .regular ⟨.polynomial 39,[43, 4],⟨areaIndex (1,4,9),true,(755439/1000000)⟩⟩, .regular ⟨.polynomial 74,[64, 13, 245],⟨areaIndex (0,2,4),true,(88341/250000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,4),true,(88341/250000)⟩, ⟨areaIndex (1,4,9),true,(755439/1000000)⟩, ⟨areaIndex (1,3,4),true,(362331/500000)⟩,
   ⟨areaIndex (0,4,9),true,(736389/1000000)⟩, ⟨areaIndex (0,3,4),true,(176403/250000)⟩, ⟨areaIndex (0,1,7),true,(1779/15625)⟩,
   ⟨areaIndex (7,8,9),true,(136539/1000000)⟩, ⟨areaIndex (2,7,9),true,(195289/1000000)⟩, ⟨areaIndex (1,7,9),true,(293327/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(29323/100000)⟩, ⟨areaIndex (0,5,7),false,(607751/1000000)⟩, ⟨areaIndex (4,5,8),true,(9871/100000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 40,[51, 17, 46],⟨areaIndex (0,3,5),true,(213827/500000)⟩⟩, .regular ⟨.polynomial 41,[15, 261, 56],⟨areaIndex (0,4,7),true,(314229/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[227, 11, 233],⟨areaIndex (0,4,7),false,(491797/1000000)⟩⟩, .regular ⟨.polynomial 42,[20, 263, 233],⟨areaIndex (0,5,7),true,(321273/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[21, 54, 233],⟨areaIndex (0,5,9),true,(444421/1000000)⟩⟩, .regular ⟨.polynomial 76,[30, 54, 51],⟨areaIndex (1,3,5),true,(98677/200000)⟩⟩,
   .regular ⟨.polynomial 44,[54, 253, 26],⟨areaIndex (2,3,4),true,(357183/1000000)⟩⟩, .regular ⟨.polynomial 65,[253, 250, 18],⟨areaIndex (2,4,5),true,(28471/100000)⟩⟩,
   .regular ⟨.polynomial 45,[255, 15, 239],⟨areaIndex (2,4,9),true,(381289/1000000)⟩⟩, .regular ⟨.polynomial 46,[252, 31, 238],⟨areaIndex (2,5,9),true,(184957/500000)⟩⟩,
   .regular ⟨.polynomial 66,[30, 23, 65],⟨areaIndex (3,4,8),true,(317557/1000000)⟩⟩, .regular ⟨.polynomial 47,[66, 242, 17],⟨areaIndex (4,8,9),true,(333471/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(333471/1000000)⟩, ⟨areaIndex (3,4,8),true,(317557/1000000)⟩, ⟨areaIndex (2,5,9),true,(184957/500000)⟩,
   ⟨areaIndex (2,4,9),true,(381289/1000000)⟩, ⟨areaIndex (2,4,5),true,(28471/100000)⟩, ⟨areaIndex (2,3,4),true,(357183/1000000)⟩,
   ⟨areaIndex (1,3,5),true,(98677/200000)⟩, ⟨areaIndex (0,5,9),true,(444421/1000000)⟩, ⟨areaIndex (0,5,7),true,(321273/1000000)⟩,
   ⟨areaIndex (0,4,7),false,(491797/1000000)⟩, ⟨areaIndex (0,4,7),true,(314229/1000000)⟩, ⟨areaIndex (0,3,5),true,(213827/500000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 67,[286, 63, 24, 281, 43],⟨areaIndex (0,2,8),true,(9233/62500)⟩⟩, .regular ⟨.polynomial 48,[287, 14, 285, 271, 236],⟨areaIndex (0,1,9),true,(423/4000)⟩⟩,
   .regular ⟨.polynomial 4,[283, 253, 18, 263, 40],⟨areaIndex (0,3,9),true,(15523/125000)⟩⟩, .regular ⟨.polynomial 5,[19, 253, 14, 35, 232],⟨areaIndex (0,3,7),true,(104189/500000)⟩⟩,
   .regular ⟨.polynomial 68,[15, 252, 1, 254, 32],⟨areaIndex (3,5,9),true,(31701/250000)⟩⟩, .regular ⟨.polynomial 77,[289, 50, 282, 18, 242],⟨areaIndex (1,4,5),true,(63643/500000)⟩⟩,
   .regular ⟨.polynomial 51,[290, 6, 21, 271, 239],⟨areaIndex (0,4,8),true,(11801/100000)⟩⟩, .regular ⟨.polynomial 9,[23, 250, 17, 258, 244],⟨areaIndex (3,4,7),true,(5401/50000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 249, 263, 53, 49],⟨areaIndex (4,5,8),true,(99199/1000000)⟩⟩, .regular ⟨.polynomial 10,[19, 259, 17, 1, 37],⟨areaIndex (4,5,7),true,(2468/15625)⟩⟩,
   .regular ⟨.polynomial 78,[18, 258, 31, 260, 38],⟨areaIndex (5,7,9),true,(35301/250000)⟩⟩, .regular ⟨.polynomial 70,[4, 36, 283, 12, 38],⟨areaIndex (4,7,8),true,(112549/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(112549/1000000)⟩, ⟨areaIndex (5,7,9),true,(35301/250000)⟩, ⟨areaIndex (4,5,7),true,(2468/15625)⟩,
   ⟨areaIndex (4,5,8),true,(99199/1000000)⟩, ⟨areaIndex (3,4,7),true,(5401/50000)⟩, ⟨areaIndex (0,4,8),true,(11801/100000)⟩,
   ⟨areaIndex (1,4,5),true,(63643/500000)⟩, ⟨areaIndex (3,5,9),true,(31701/250000)⟩, ⟨areaIndex (0,3,7),true,(104189/500000)⟩,
   ⟨areaIndex (0,3,9),true,(15523/125000)⟩, ⟨areaIndex (0,1,9),true,(423/4000)⟩, ⟨areaIndex (0,2,8),true,(9233/62500)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 71,[10, 15, 27, 282, 245],⟨areaIndex (0,2,9),true,(122211/1000000)⟩⟩, .regular ⟨.polynomial 11,[283, 264, 26, 274, 55],⟨areaIndex (1,3,9),true,(109809/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[279, 35, 14, 31, 27, 286, 23],⟨areaIndex (1,8,9),true,(275507/1000000)⟩⟩, .regular ⟨.polynomial 54,[11, 280, 40, 299, 287, 29, 48],⟨areaIndex (0,3,8),true,(49733/250000)⟩⟩,
   .regular ⟨.polynomial 55,[288, 29, 34, 300, 37, 281, 49],⟨areaIndex (0,8,9),true,(45501/200000)⟩⟩, .regular ⟨.polynomial 79,[258, 31, 48, 11, 12, 282, 250],⟨areaIndex (3,5,8),true,(103471/1000000)⟩⟩,
   .regular ⟨.polynomial 80,[295, 3, 63, 42, 25, 283, 255],⟨areaIndex (1,5,8),true,(120103/1000000)⟩⟩, .regular ⟨.polynomial 81,[30, 262, 269, 34, 27, 270, 59],⟨areaIndex (0,3,7),true,(43077/200000)⟩⟩,
   .regular ⟨.polynomial 82,[26, 263, 270, 33, 72, 271, 60],⟨areaIndex (1,3,7),true,(113799/500000)⟩⟩, .regular ⟨.polynomial 18,[283, 264, 271, 24, 69, 272, 61],⟨areaIndex (2,3,7),true,(40271/250000)⟩⟩,
   .regular ⟨.polynomial 20,[307, 10, 36, 294, 306, 47, 262],⟨areaIndex (1,7,8),true,(113973/1000000)⟩⟩, .regular ⟨.polynomial 58,[304, 11, 28, 295, 35, 48, 263],⟨areaIndex (2,7,8),true,(58637/500000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,8),true,(58637/500000)⟩, ⟨areaIndex (1,7,8),true,(113973/1000000)⟩, ⟨areaIndex (2,3,7),true,(40271/250000)⟩,
   ⟨areaIndex (1,3,7),true,(113799/500000)⟩, ⟨areaIndex (0,3,7),true,(43077/200000)⟩, ⟨areaIndex (1,5,8),true,(120103/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(103471/1000000)⟩, ⟨areaIndex (0,8,9),true,(45501/200000)⟩, ⟨areaIndex (0,3,8),true,(49733/250000)⟩,
   ⟨areaIndex (1,8,9),true,(275507/1000000)⟩, ⟨areaIndex (1,3,9),true,(109809/1000000)⟩, ⟨areaIndex (0,2,9),true,(122211/1000000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 22,[17, 296, 12],⟨areaIndex (0,4,7),true,(323559/1000000)⟩⟩, .regular ⟨.polynomial 24,[54, 8, 266],⟨areaIndex (0,5,9),true,(227889/500000)⟩⟩,
   .regular ⟨.polynomial 25,[291, 3, 14],⟨areaIndex (1,4,7),true,(159761/500000)⟩⟩, .regular ⟨.polynomial 72,[8, 4, 269],⟨areaIndex (1,5,7),true,(81769/250000)⟩⟩,
   .regular ⟨.polynomial 59,[9, 13, 269],⟨areaIndex (1,5,9),true,(48861/100000)⟩⟩, .regular ⟨.polynomial 27,[7, 288, 21],⟨areaIndex (2,3,4),true,(45263/125000)⟩⟩,
   .regular ⟨.polynomial 73,[288, 285, 21],⟨areaIndex (2,4,5),true,(285199/1000000)⟩⟩, .regular ⟨.polynomial 60,[286, 7, 273],⟨areaIndex (2,5,7),true,(151637/500000)⟩⟩,
   .regular ⟨.polynomial 29,[24, 282, 22],⟨areaIndex (3,4,5),true,(89743/250000)⟩⟩, .regular ⟨.polynomial 30,[25, 58, 21],⟨areaIndex (3,4,8),true,(326331/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[24, 277, 23],⟨areaIndex (4,5,9),true,(98039/250000)⟩⟩, .regular ⟨.polynomial 32,[23, 278, 53],⟨areaIndex (4,8,9),true,(42761/125000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(42761/125000)⟩, ⟨areaIndex (4,5,9),true,(98039/250000)⟩, ⟨areaIndex (3,4,8),true,(326331/1000000)⟩,
   ⟨areaIndex (3,4,5),true,(89743/250000)⟩, ⟨areaIndex (2,5,7),true,(151637/500000)⟩, ⟨areaIndex (2,4,5),true,(285199/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(45263/125000)⟩, ⟨areaIndex (1,5,9),true,(48861/100000)⟩, ⟨areaIndex (1,5,7),true,(81769/250000)⟩,
   ⟨areaIndex (1,4,7),true,(159761/500000)⟩, ⟨areaIndex (0,5,9),true,(227889/500000)⟩, ⟨areaIndex (0,4,7),true,(323559/1000000)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 61,[52],⟨areaIndex (0,1,3),false,(73597/250000)⟩⟩, .regular ⟨.polynomial 62,[2],⟨areaIndex (2,5,9),false,(151961/250000)⟩⟩,
   .regular ⟨.polynomial 62,[40],⟨areaIndex (4,5,9),false,(315043/500000)⟩⟩, .regular ⟨.polynomial 34,[6],⟨areaIndex (2,3,5),false,(160257/250000)⟩⟩,
   .regular ⟨.polynomial 35,[9],⟨areaIndex (2,3,4),false,(714801/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[50, 29, 313, 34, 326, 55, 20],⟨areaIndex (1,3,8),true,(27981/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[51, 30, 314, 35, 323, 12, 20],⟨areaIndex (2,3,8),true,(220337/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[52, 31, 315, 36, 30, 46, 62],⟨areaIndex (2,8,9),true,(94369/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[281, 287, 65, 19, 328, 277],⟨areaIndex (1,4,7),false,(243527/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[67, 287, 317, 74, 42, 40, 293],⟨areaIndex (3,8,9),true,(3217/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,7, false⟩,[282, 287, 29, 75, 26, 296, 294],⟨areaIndex (3,7,8),true,(106509/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[281, 13, 312, 5, 281],⟨areaIndex (3,4,8),false,(517493/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (3,4,8),false,(517493/1000000)⟩, ⟨areaIndex (3,7,8),true,(106509/1000000)⟩, ⟨areaIndex (3,8,9),true,(3217/31250)⟩,
   ⟨areaIndex (1,4,7),false,(243527/500000)⟩, ⟨areaIndex (2,8,9),true,(94369/500000)⟩, ⟨areaIndex (2,3,8),true,(220337/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(27981/100000)⟩, ⟨areaIndex (2,3,4),false,(714801/1000000)⟩, ⟨areaIndex (2,3,5),false,(160257/250000)⟩,
   ⟨areaIndex (4,5,9),false,(315043/500000)⟩, ⟨areaIndex (2,5,9),false,(151961/250000)⟩, ⟨areaIndex (0,1,3),false,(73597/250000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 36, 25, 313, 331, 325, 56],⟨areaIndex (0,5,8),true,(136587/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[282, 292, 69, 22, 334, 289, 46],⟨areaIndex (0,3,7),false,(196543/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 7,0,9, true⟩,[283, 293, 70, 23, 48, 287],⟨areaIndex (0,7,9),false,(460147/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,3,4, false⟩,[284, 294, 71, 24, 65, 302],⟨areaIndex (3,4,7),true,(54537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[285, 16, 37, 317, 337, 292, 49],⟨areaIndex (0,3,8),false,(22503/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,4, true⟩,[286, 17, 38, 318, 337, 68],⟨areaIndex (0,4,8),true,(3721/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[287, 18, 39, 319, 287],⟨areaIndex (1,8,9),false,(91043/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[15, 37, 310, 12, 341, 340, 338],⟨areaIndex (0,1,8),true,(101909/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,4,5, false⟩,[18, 297, 12, 311, 25, 21],⟨areaIndex (4,5,8),true,(20727/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[286, 47, 307, 5, 296, 295],⟨areaIndex (0,5,7),false,(75731/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[287, 48, 308, 6, 55, 73, 32],⟨areaIndex (0,7,9),true,(4653/15625)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,1,9, false⟩,[288, 49, 309, 7, 45, 72, 30],⟨areaIndex (1,7,9),true,(59763/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(59763/200000)⟩, ⟨areaIndex (0,7,9),true,(4653/15625)⟩, ⟨areaIndex (0,5,7),false,(75731/125000)⟩,
   ⟨areaIndex (4,5,8),true,(20727/200000)⟩, ⟨areaIndex (0,1,8),true,(101909/1000000)⟩, ⟨areaIndex (1,8,9),false,(91043/200000)⟩,
   ⟨areaIndex (0,4,8),true,(3721/31250)⟩, ⟨areaIndex (0,3,8),false,(22503/62500)⟩, ⟨areaIndex (3,4,7),true,(54537/500000)⟩,
   ⟨areaIndex (0,7,9),false,(460147/1000000)⟩, ⟨areaIndex (0,3,7),false,(196543/500000)⟩, ⟨areaIndex (0,5,8),true,(136587/1000000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[289, 50, 310, 8, 321, 63, 62],⟨areaIndex (2,7,9),true,(39863/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[290, 51, 311, 9, 15, 25, 302],⟨areaIndex (7,8,9),true,(34781/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[14, 50, 15, 10, 347, 346, 6],⟨areaIndex (0,1,7),true,(114931/1000000)⟩⟩, .regular ⟨.polynomial 36,[335, 16],⟨areaIndex (0,3,4),true,(706359/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[336, 2],⟨areaIndex (0,4,9),true,(369487/500000)⟩⟩, .regular ⟨.polynomial 38,[42, 18],⟨areaIndex (1,3,4),true,(181833/250000)⟩⟩,
   .regular ⟨.polynomial 39,[43, 4],⟨areaIndex (1,4,9),true,(759947/1000000)⟩⟩, .regular ⟨.polynomial 74,[66, 13, 325],⟨areaIndex (0,2,4),true,(1799/5000)⟩⟩,
   .regular ⟨.polynomial 40,[52, 19, 50],⟨areaIndex (0,3,5),true,(43899/100000)⟩⟩, .regular ⟨.polynomial 41,[15, 341, 57],⟨areaIndex (0,4,7),true,(324621/1000000)⟩⟩,
   .regular ⟨.polynomial 63,[307, 11, 313],⟨areaIndex (0,4,7),false,(97447/200000)⟩⟩, .regular ⟨.polynomial 42,[22, 343, 313],⟨areaIndex (0,5,7),true,(322587/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (0,5,7),true,(322587/1000000)⟩, ⟨areaIndex (0,4,7),false,(97447/200000)⟩, ⟨areaIndex (0,4,7),true,(324621/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(43899/100000)⟩, ⟨areaIndex (0,2,4),true,(1799/5000)⟩, ⟨areaIndex (1,4,9),true,(759947/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(181833/250000)⟩, ⟨areaIndex (0,4,9),true,(369487/500000)⟩, ⟨areaIndex (0,3,4),true,(706359/1000000)⟩,
   ⟨areaIndex (0,1,7),true,(114931/1000000)⟩, ⟨areaIndex (7,8,9),true,(34781/250000)⟩, ⟨areaIndex (2,7,9),true,(39863/200000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 75,[23, 55, 313],⟨areaIndex (0,5,9),true,(114273/250000)⟩⟩, .regular ⟨.polynomial 76,[31, 54, 55],⟨areaIndex (1,3,5),true,(62923/125000)⟩⟩,
   .regular ⟨.polynomial 44,[52, 333, 22],⟨areaIndex (2,3,4),true,(181579/500000)⟩⟩, .regular ⟨.polynomial 65,[333, 330, 18],⟨areaIndex (2,4,5),true,(57927/200000)⟩⟩,
   .regular ⟨.polynomial 45,[335, 15, 319],⟨areaIndex (2,4,9),true,(77063/200000)⟩⟩, .regular ⟨.polynomial 46,[332, 33, 318],⟨areaIndex (2,5,9),true,(187369/500000)⟩⟩,
   .regular ⟨.polynomial 66,[26, 31, 66],⟨areaIndex (3,4,8),true,(82033/250000)⟩⟩, .regular ⟨.polynomial 47,[67, 322, 17],⟨areaIndex (4,8,9),true,(344673/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[366, 64, 24, 361, 43],⟨areaIndex (0,2,8),true,(30147/200000)⟩⟩, .regular ⟨.polynomial 48,[367, 14, 365, 351, 316],⟨areaIndex (0,1,9),true,(106301/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[363, 333, 18, 343, 41],⟨areaIndex (0,3,9),true,(62467/500000)⟩⟩, .regular ⟨.polynomial 68,[14, 331, 0, 333, 33],⟨areaIndex (3,5,9),true,(66709/500000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(66709/500000)⟩, ⟨areaIndex (0,3,9),true,(62467/500000)⟩, ⟨areaIndex (0,1,9),true,(106301/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(30147/200000)⟩, ⟨areaIndex (4,8,9),true,(344673/1000000)⟩, ⟨areaIndex (3,4,8),true,(82033/250000)⟩,
   ⟨areaIndex (2,5,9),true,(187369/500000)⟩, ⟨areaIndex (2,4,9),true,(77063/200000)⟩, ⟨areaIndex (2,4,5),true,(57927/200000)⟩,
   ⟨areaIndex (2,3,4),true,(181579/500000)⟩, ⟨areaIndex (1,3,5),true,(62923/125000)⟩, ⟨areaIndex (0,5,9),true,(114273/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 77,[368, 49, 361, 17, 321],⟨areaIndex (1,4,5),true,(129487/1000000)⟩⟩, .regular ⟨.polynomial 83,[19, 328, 58, 336, 318],⟨areaIndex (3,4,7),true,(109353/1000000)⟩⟩,
   .regular ⟨.polynomial 69,[10, 327, 341, 51, 48],⟨areaIndex (4,5,8),true,(104313/1000000)⟩⟩, .regular ⟨.polynomial 78,[15, 335, 28, 337, 37],⟨areaIndex (5,7,9),true,(5871/40000)⟩⟩,
   .regular ⟨.polynomial 84,[18, 0, 16, 331, 37],⟨areaIndex (4,5,7),true,(168743/1000000)⟩⟩, .regular ⟨.polynomial 85,[33, 9, 72, 354, 34],⟨areaIndex (0,4,8),true,(123641/1000000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 43, 362, 11, 37],⟨areaIndex (4,7,8),true,(121331/1000000)⟩⟩, .regular ⟨.polynomial 71,[9, 14, 26, 361, 324],⟨areaIndex (0,2,9),true,(61599/500000)⟩⟩,
   .regular ⟨.polynomial 53,[357, 33, 12, 29, 25, 364, 21],⟨areaIndex (1,8,9),true,(70799/250000)⟩⟩, .regular ⟨.polynomial 54,[73, 358, 46, 377, 365, 27, 48],⟨areaIndex (0,3,8),true,(101997/500000)⟩⟩,
   .regular ⟨.polynomial 55,[366, 27, 32, 378, 35, 359, 49],⟨areaIndex (0,8,9),true,(233303/1000000)⟩⟩, .regular ⟨.polynomial 79,[336, 29, 49, 10, 11, 360, 328],⟨areaIndex (3,5,8),true,(20977/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(20977/200000)⟩, ⟨areaIndex (0,8,9),true,(233303/1000000)⟩, ⟨areaIndex (0,3,8),true,(101997/500000)⟩,
   ⟨areaIndex (1,8,9),true,(70799/250000)⟩, ⟨areaIndex (0,2,9),true,(61599/500000)⟩, ⟨areaIndex (4,7,8),true,(121331/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(123641/1000000)⟩, ⟨areaIndex (4,5,7),true,(168743/1000000)⟩, ⟨areaIndex (5,7,9),true,(5871/40000)⟩,
   ⟨areaIndex (4,5,8),true,(104313/1000000)⟩, ⟨areaIndex (3,4,7),true,(109353/1000000)⟩, ⟨areaIndex (1,4,5),true,(129487/1000000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 80,[373, 3, 61, 40, 23, 361, 333],⟨areaIndex (1,5,8),true,(61963/500000)⟩⟩, .regular ⟨.polynomial 81,[28, 340, 347, 32, 25, 348, 58],⟨areaIndex (0,3,7),true,(221479/1000000)⟩⟩,
   .regular ⟨.polynomial 82,[24, 341, 348, 31, 70, 349, 59],⟨areaIndex (1,3,7),true,(117371/500000)⟩⟩, .regular ⟨.polynomial 18,[361, 342, 349, 22, 67, 350, 60],⟨areaIndex (2,3,7),true,(41317/250000)⟩⟩,
   .regular ⟨.polynomial 20,[385, 9, 34, 372, 384, 53, 340],⟨areaIndex (1,7,8),true,(115967/1000000)⟩⟩, .regular ⟨.polynomial 58,[382, 10, 26, 373, 33, 54, 341],⟨areaIndex (2,7,8),true,(121691/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[21, 12, 360],⟨areaIndex (0,2,4),true,(22961/62500)⟩⟩, .regular ⟨.polynomial 22,[13, 375, 12],⟨areaIndex (0,4,7),true,(84493/250000)⟩⟩,
   .regular ⟨.polynomial 23,[0, 341, 347],⟨areaIndex (0,7,9),false,(89411/200000)⟩⟩, .regular ⟨.polynomial 24,[56, 10, 346],⟨areaIndex (0,5,9),true,(46289/100000)⟩⟩,
   .regular ⟨.polynomial 25,[371, 5, 15],⟨areaIndex (1,4,7),true,(165149/500000)⟩⟩, .regular ⟨.polynomial 72,[10, 6, 349],⟨areaIndex (1,5,7),true,(332893/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,5,7),true,(332893/1000000)⟩, ⟨areaIndex (1,4,7),true,(165149/500000)⟩, ⟨areaIndex (0,5,9),true,(46289/100000)⟩,
   ⟨areaIndex (0,7,9),false,(89411/200000)⟩, ⟨areaIndex (0,4,7),true,(84493/250000)⟩, ⟨areaIndex (0,2,4),true,(22961/62500)⟩,
   ⟨areaIndex (2,7,8),true,(121691/1000000)⟩, ⟨areaIndex (1,7,8),true,(115967/1000000)⟩, ⟨areaIndex (2,3,7),true,(41317/250000)⟩,
   ⟨areaIndex (1,3,7),true,(117371/500000)⟩, ⟨areaIndex (0,3,7),true,(221479/1000000)⟩, ⟨areaIndex (1,5,8),true,(61963/500000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[8, 367, 22],⟨areaIndex (2,3,4),true,(367621/1000000)⟩⟩, .regular ⟨.polynomial 73,[367, 364, 22],⟨areaIndex (2,4,5),true,(290313/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[365, 8, 352],⟨areaIndex (2,5,7),true,(307691/1000000)⟩⟩, .regular ⟨.polynomial 29,[25, 361, 22],⟨areaIndex (3,4,5),true,(46387/125000)⟩⟩,
   .regular ⟨.polynomial 30,[26, 65, 21],⟨areaIndex (3,4,8),true,(337193/1000000)⟩⟩, .regular ⟨.polynomial 31,[24, 356, 25],⟨areaIndex (4,5,9),true,(204259/500000)⟩⟩,
   .regular ⟨.polynomial 32,[23, 357, 52],⟨areaIndex (4,8,9),true,(70691/200000)⟩⟩, .regular ⟨.polynomial 61,[51],⟨areaIndex (0,1,3),false,(293641/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[38],⟨areaIndex (4,5,9),false,(312631/500000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,5),false,(78613/125000)⟩⟩,
   .regular ⟨.polynomial 35,[8],⟨areaIndex (2,3,4),false,(709687/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[48, 28, 391, 29, 404, 53, 20],⟨areaIndex (1,3,8),true,(35519/125000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(35519/125000)⟩, ⟨areaIndex (2,3,4),false,(709687/1000000)⟩, ⟨areaIndex (2,3,5),false,(78613/125000)⟩,
   ⟨areaIndex (4,5,9),false,(312631/500000)⟩, ⟨areaIndex (0,1,3),false,(293641/1000000)⟩, ⟨areaIndex (4,8,9),true,(70691/200000)⟩,
   ⟨areaIndex (4,5,9),true,(204259/500000)⟩, ⟨areaIndex (3,4,8),true,(337193/1000000)⟩, ⟨areaIndex (3,4,5),true,(46387/125000)⟩,
   ⟨areaIndex (2,5,7),true,(307691/1000000)⟩, ⟨areaIndex (2,4,5),true,(290313/1000000)⟩, ⟨areaIndex (2,3,4),true,(367621/1000000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[49, 29, 392, 30, 401, 11, 20],⟨areaIndex (2,3,8),true,(225961/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[50, 30, 393, 31, 29, 44, 60],⟨areaIndex (2,8,9),true,(6017/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[359, 365, 63, 18, 406, 355],⟨areaIndex (1,4,7),false,(482429/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,3,4, false⟩,[360, 366, 64, 19, 59, 374],⟨areaIndex (3,4,7),true,(55307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[361, 367, 65, 20, 18, 7],⟨areaIndex (5,7,9),false,(269329/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[67, 367, 397, 76, 42, 41, 373],⟨areaIndex (3,8,9),true,(52053/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,5), 8,3,7, false⟩,[362, 367, 31, 77, 28, 376, 374],⟨areaIndex (3,7,8),true,(53591/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,3,4), 8,3,4, true⟩,[361, 14, 392, 7, 361],⟨areaIndex (3,4,8),false,(513151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[5, 37, 27, 393, 411, 405, 56],⟨areaIndex (0,5,8),true,(68629/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,3, true⟩,[362, 372, 69, 22, 414, 369, 46],⟨areaIndex (0,3,7),false,(38107/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[363, 15, 37, 395, 415, 370, 47],⟨areaIndex (0,3,8),false,(173601/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[364, 16, 38, 396, 364],⟨areaIndex (1,8,9),false,(55481/125000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(55481/125000)⟩, ⟨areaIndex (0,3,8),false,(173601/500000)⟩, ⟨areaIndex (0,3,7),false,(38107/100000)⟩,
   ⟨areaIndex (0,5,8),true,(68629/500000)⟩, ⟨areaIndex (3,4,8),false,(513151/1000000)⟩, ⟨areaIndex (3,7,8),true,(53591/500000)⟩,
   ⟨areaIndex (3,8,9),true,(52053/500000)⟩, ⟨areaIndex (5,7,9),false,(269329/1000000)⟩, ⟨areaIndex (3,4,7),true,(55307/500000)⟩,
   ⟨areaIndex (1,4,7),false,(482429/1000000)⟩, ⟨areaIndex (2,8,9),true,(6017/31250)⟩, ⟨areaIndex (2,3,8),true,(225961/1000000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[14, 36, 387, 11, 418, 417, 415],⟨areaIndex (0,1,8),true,(102081/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,0,5, false⟩,[362, 44, 383, 9, 372, 371],⟨areaIndex (0,5,7),false,(603429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[363, 45, 384, 10, 51, 69, 28],⟨areaIndex (0,7,9),true,(2409/8000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[364, 46, 385, 11, 396, 58, 57],⟨areaIndex (2,7,9),true,(201803/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[365, 47, 386, 12, 10, 21, 377],⟨areaIndex (7,8,9),true,(141661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[9, 46, 10, 13, 422, 421, 4],⟨areaIndex (0,1,7),true,(23209/200000)⟩⟩,
   .regular ⟨.polynomial 36,[410, 11],⟨areaIndex (0,3,4),true,(88379/125000)⟩⟩, .regular ⟨.polynomial 37,[411, 2],⟨areaIndex (0,4,9),true,(741511/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[39, 13],⟨areaIndex (1,3,4),true,(729999/1000000)⟩⟩, .regular ⟨.polynomial 39,[40, 4],⟨areaIndex (1,4,9),true,(382239/500000)⟩⟩,
   .regular ⟨.polynomial 40,[48, 13, 46],⟨areaIndex (0,3,5),true,(446137/1000000)⟩⟩, .regular ⟨.polynomial 63,[380, 8, 386],⟨areaIndex (0,4,7),false,(241951/500000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,4,7),false,(241951/500000)⟩, ⟨areaIndex (0,3,5),true,(446137/1000000)⟩, ⟨areaIndex (1,4,9),true,(382239/500000)⟩,
   ⟨areaIndex (1,3,4),true,(729999/1000000)⟩, ⟨areaIndex (0,4,9),true,(741511/1000000)⟩, ⟨areaIndex (0,3,4),true,(88379/125000)⟩,
   ⟨areaIndex (0,1,7),true,(23209/200000)⟩, ⟨areaIndex (7,8,9),true,(141661/1000000)⟩, ⟨areaIndex (2,7,9),true,(201803/1000000)⟩,
   ⟨areaIndex (0,7,9),true,(2409/8000)⟩, ⟨areaIndex (0,5,7),false,(603429/1000000)⟩, ⟨areaIndex (0,1,8),true,(102081/1000000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 42,[15, 416, 386],⟨areaIndex (0,5,7),true,(161629/500000)⟩⟩, .regular ⟨.polynomial 75,[16, 50, 386],⟨areaIndex (0,5,9),true,(463561/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[26, 49, 50],⟨areaIndex (1,3,5),true,(512963/1000000)⟩⟩, .regular ⟨.polynomial 44,[47, 406, 23],⟨areaIndex (2,3,4),true,(184441/500000)⟩⟩,
   .regular ⟨.polynomial 45,[407, 12, 391],⟨areaIndex (2,4,9),true,(387803/1000000)⟩⟩, .regular ⟨.polynomial 46,[404, 27, 390],⟨areaIndex (2,5,9),true,(23659/62500)⟩⟩,
   .regular ⟨.polynomial 66,[26, 23, 59],⟨areaIndex (3,4,8),true,(339127/1000000)⟩⟩, .regular ⟨.polynomial 47,[60, 394, 14],⟨areaIndex (4,8,9),true,(44499/125000)⟩⟩,
   .regular ⟨.polynomial 67,[438, 58, 19, 433, 36],⟨areaIndex (0,2,8),true,(15287/100000)⟩⟩, .regular ⟨.polynomial 48,[439, 11, 437, 423, 388],⟨areaIndex (0,1,9),true,(21371/200000)⟩⟩,
   .regular ⟨.polynomial 4,[435, 405, 15, 415, 35],⟨areaIndex (0,3,9),true,(125923/1000000)⟩⟩, .regular ⟨.polynomial 68,[12, 403, 0, 405, 25],⟨areaIndex (3,5,9),true,(139611/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(139611/1000000)⟩, ⟨areaIndex (0,3,9),true,(125923/1000000)⟩, ⟨areaIndex (0,1,9),true,(21371/200000)⟩,
   ⟨areaIndex (0,2,8),true,(15287/100000)⟩, ⟨areaIndex (4,8,9),true,(44499/125000)⟩, ⟨areaIndex (3,4,8),true,(339127/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(23659/62500)⟩, ⟨areaIndex (2,4,9),true,(387803/1000000)⟩, ⟨areaIndex (2,3,4),true,(184441/500000)⟩,
   ⟨areaIndex (1,3,5),true,(512963/1000000)⟩, ⟨areaIndex (0,5,9),true,(463561/1000000)⟩, ⟨areaIndex (0,5,7),true,(161629/500000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 87,[58, 399, 52, 404, 51],⟨areaIndex (3,4,7),true,(116381/1000000)⟩⟩, .regular ⟨.polynomial 78,[12, 405, 22, 407, 27],⟨areaIndex (5,7,9),true,(7619/50000)⟩⟩,
   .regular ⟨.polynomial 84,[54, 0, 13, 401, 53],⟨areaIndex (4,5,7),true,(36489/200000)⟩⟩, .regular ⟨.polynomial 88,[48, 407, 23, 409, 34],⟨areaIndex (2,3,7),true,(175929/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[27, 8, 65, 425, 28],⟨areaIndex (0,4,8),true,(130759/1000000)⟩⟩, .regular ⟨.polynomial 70,[0, 34, 433, 10, 30],⟨areaIndex (4,7,8),true,(65601/500000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 13, 22, 432, 395],⟨areaIndex (0,2,9),true,(124001/1000000)⟩⟩, .regular ⟨.polynomial 13,[404, 24, 37, 440, 7, 2, 400],⟨areaIndex (3,5,8),true,(53353/500000)⟩⟩,
   .regular ⟨.polynomial 53,[429, 29, 12, 26, 22, 436, 20],⟨areaIndex (1,8,9),true,(145083/500000)⟩⟩, .regular ⟨.polynomial 54,[67, 430, 38, 449, 437, 24, 42],⟨areaIndex (0,3,8),true,(12987/62500)⟩⟩,
   .regular ⟨.polynomial 55,[438, 24, 29, 450, 31, 431, 43],⟨areaIndex (0,8,9),true,(3713/15625)⟩⟩, .regular ⟨.polynomial 80,[444, 2, 53, 34, 21, 432, 404],⟨areaIndex (1,5,8),true,(127329/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(127329/1000000)⟩, ⟨areaIndex (0,8,9),true,(3713/15625)⟩, ⟨areaIndex (0,3,8),true,(12987/62500)⟩,
   ⟨areaIndex (1,8,9),true,(145083/500000)⟩, ⟨areaIndex (3,5,8),true,(53353/500000)⟩, ⟨areaIndex (0,2,9),true,(124001/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(65601/500000)⟩, ⟨areaIndex (0,4,8),true,(130759/1000000)⟩, ⟨areaIndex (2,3,7),true,(175929/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(36489/200000)⟩, ⟨areaIndex (5,7,9),true,(7619/50000)⟩, ⟨areaIndex (3,4,7),true,(116381/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.polynomial 81,[25, 411, 418, 28, 23, 419, 51],⟨areaIndex (0,3,7),true,(28091/125000)⟩⟩, .regular ⟨.polynomial 82,[22, 412, 419, 27, 61, 420, 52],⟨areaIndex (1,3,7),true,(239517/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[455, 8, 29, 442, 454, 43, 410],⟨areaIndex (1,7,8),true,(118151/1000000)⟩⟩, .regular ⟨.polynomial 58,[452, 9, 23, 443, 68, 44, 411],⟨areaIndex (2,7,8),true,(126531/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[19, 11, 430],⟨areaIndex (0,2,4),true,(376629/1000000)⟩⟩, .regular ⟨.polynomial 89,[413, 7, 12],⟨areaIndex (3,4,8),false,(126759/250000)⟩⟩,
   .regular ⟨.polynomial 22,[13, 446, 12],⟨areaIndex (0,4,7),true,(354961/1000000)⟩⟩, .regular ⟨.polynomial 23,[0, 412, 418],⟨areaIndex (0,7,9),false,(215033/500000)⟩⟩,
   .regular ⟨.polynomial 23,[1, 41, 419],⟨areaIndex (0,4,9),true,(374543/500000)⟩⟩, .regular ⟨.polynomial 24,[48, 10, 418],⟨areaIndex (0,5,9),true,(46789/100000)⟩⟩,
   .regular ⟨.polynomial 27,[18, 437, 21],⟨areaIndex (2,3,4),true,(38531/100000)⟩⟩, .regular ⟨.polynomial 60,[434, 7, 421],⟨areaIndex (2,5,7),true,(312531/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(312531/1000000)⟩, ⟨areaIndex (2,3,4),true,(38531/100000)⟩, ⟨areaIndex (0,5,9),true,(46789/100000)⟩,
   ⟨areaIndex (0,4,9),true,(374543/500000)⟩, ⟨areaIndex (0,7,9),false,(215033/500000)⟩, ⟨areaIndex (0,4,7),true,(354961/1000000)⟩,
   ⟨areaIndex (3,4,8),false,(126759/250000)⟩, ⟨areaIndex (0,2,4),true,(376629/1000000)⟩, ⟨areaIndex (2,7,8),true,(126531/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(118151/1000000)⟩, ⟨areaIndex (1,3,7),true,(239517/1000000)⟩, ⟨areaIndex (0,3,7),true,(28091/125000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 29,[23, 430, 21],⟨areaIndex (3,4,5),true,(195913/500000)⟩⟩, .regular ⟨.polynomial 30,[24, 54, 19],⟨areaIndex (3,4,8),true,(70953/200000)⟩⟩,
   .regular ⟨.polynomial 31,[23, 425, 24],⟨areaIndex (4,5,9),true,(17113/40000)⟩⟩, .regular ⟨.polynomial 32,[21, 426, 46],⟨areaIndex (4,8,9),true,(365863/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[45],⟨areaIndex (0,1,3),false,(36621/125000)⟩⟩, .regular ⟨.polynomial 62,[35],⟨areaIndex (4,5,9),false,(38841/62500)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,5),false,(304087/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,1,3, false⟩,[43, 25, 459, 26, 472, 46, 17],⟨areaIndex (1,3,8),true,(28803/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[44, 26, 460, 27, 469, 9, 28],⟨areaIndex (2,3,8),true,(59327/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[45, 27, 461, 28, 26, 40, 53],⟨areaIndex (2,8,9),true,(195723/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[427, 433, 55, 15, 430, 35],⟨areaIndex (0,3,7),false,(36327/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[428, 434, 56, 16, 475, 424],⟨areaIndex (1,4,7),false,(479049/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(479049/1000000)⟩, ⟨areaIndex (0,3,7),false,(36327/100000)⟩, ⟨areaIndex (2,8,9),true,(195723/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(59327/250000)⟩, ⟨areaIndex (1,3,8),true,(28803/100000)⟩, ⟨areaIndex (2,3,5),false,(304087/500000)⟩,
   ⟨areaIndex (4,5,9),false,(38841/62500)⟩, ⟨areaIndex (0,1,3),false,(36621/125000)⟩, ⟨areaIndex (4,8,9),true,(365863/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(17113/40000)⟩, ⟨areaIndex (3,4,8),true,(70953/200000)⟩, ⟨areaIndex (3,4,5),true,(195913/500000)⟩] ++ state33

theorem steps34_checked : replay facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,4,5, false⟩,[429, 435, 57, 17, 469, 9],⟨areaIndex (4,5,7),true,(182807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[430, 436, 58, 18, 15, 7],⟨areaIndex (5,7,9),false,(254837/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,5), 8,3,9, true⟩,[60, 436, 466, 65, 39, 38, 442],⟨areaIndex (3,8,9),true,(105257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[3, 33, 24, 460, 478, 472, 50],⟨areaIndex (0,5,8),true,(137701/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[429, 12, 31, 461, 481, 436, 41],⟨areaIndex (0,3,8),false,(166581/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[430, 13, 32, 462, 430],⟨areaIndex (1,8,9),false,(5393/12500)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 8,3,7, false⟩,[430, 439, 33, 30, 28, 448, 446],⟨areaIndex (3,7,8),true,(107613/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[12, 35, 454, 10, 485, 484, 482],⟨areaIndex (0,1,8),true,(102391/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[429, 7, 450, 43, 45, 23, 22],⟨areaIndex (0,7,9),true,(308201/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,2,9, false⟩,[430, 8, 451, 44, 462, 52, 51],⟨areaIndex (2,7,9),true,(20609/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[431, 9, 452, 45, 7, 18, 443],⟨areaIndex (7,8,9),true,(9031/62500)⟩⟩, .regular ⟨.barycentric ⟨(3,4,8), 7,0,1, false⟩,[29, 41, 4, 46, 488, 487, 3],⟨areaIndex (0,1,7),true,(117403/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(117403/1000000)⟩, ⟨areaIndex (7,8,9),true,(9031/62500)⟩, ⟨areaIndex (2,7,9),true,(20609/100000)⟩,
   ⟨areaIndex (0,7,9),true,(308201/1000000)⟩, ⟨areaIndex (0,1,8),true,(102391/1000000)⟩, ⟨areaIndex (3,7,8),true,(107613/1000000)⟩,
   ⟨areaIndex (1,8,9),false,(5393/12500)⟩, ⟨areaIndex (0,3,8),false,(166581/500000)⟩, ⟨areaIndex (0,5,8),true,(137701/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(105257/1000000)⟩, ⟨areaIndex (5,7,9),false,(254837/1000000)⟩, ⟨areaIndex (4,5,7),true,(182807/1000000)⟩] ++ state34

theorem steps35_checked : replay facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 36,[476, 5],⟨areaIndex (0,3,4),true,(707463/1000000)⟩⟩, .regular ⟨.polynomial 39,[34, 2],⟨areaIndex (1,4,9),true,(769497/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[40, 10, 42],⟨areaIndex (0,3,5),true,(452199/1000000)⟩⟩, .regular ⟨.polynomial 63,[32, 6, 450],⟨areaIndex (0,4,9),true,(378081/500000)⟩⟩,
   .regular ⟨.polynomial 63,[445, 7, 451],⟨areaIndex (0,4,7),false,(238413/500000)⟩⟩, .regular ⟨.polynomial 42,[13, 481, 451],⟨areaIndex (0,5,7),true,(323701/1000000)⟩⟩,
   .regular ⟨.polynomial 75,[14, 43, 451],⟨areaIndex (0,5,9),true,(468333/1000000)⟩⟩, .regular ⟨.polynomial 90,[23, 476, 29],⟨areaIndex (1,3,4),true,(147159/200000)⟩⟩,
   .regular ⟨.polynomial 45,[471, 10, 455],⟨areaIndex (2,4,9),true,(39209/100000)⟩⟩, .regular ⟨.polynomial 46,[468, 23, 454],⟨areaIndex (2,5,9),true,(381723/1000000)⟩⟩,
   .regular ⟨.polynomial 66,[57, 15, 52],⟨areaIndex (3,4,8),true,(88799/250000)⟩⟩, .regular ⟨.polynomial 47,[53, 458, 12],⟨areaIndex (4,8,9),true,(184349/500000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (4,8,9),true,(184349/500000)⟩, ⟨areaIndex (3,4,8),true,(88799/250000)⟩, ⟨areaIndex (2,5,9),true,(381723/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(39209/100000)⟩, ⟨areaIndex (1,3,4),true,(147159/200000)⟩, ⟨areaIndex (0,5,9),true,(468333/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(323701/1000000)⟩, ⟨areaIndex (0,4,7),false,(238413/500000)⟩, ⟨areaIndex (0,4,9),true,(378081/500000)⟩,
   ⟨areaIndex (0,3,5),true,(452199/1000000)⟩, ⟨areaIndex (1,4,9),true,(769497/1000000)⟩, ⟨areaIndex (0,3,4),true,(707463/1000000)⟩] ++ state35

theorem steps36_checked : replay facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 91,[502, 9, 499, 497, 31],⟨areaIndex (0,2,5),true,(112071/500000)⟩⟩, .regular ⟨.polynomial 48,[503, 11, 501, 487, 452],⟨areaIndex (0,1,9),true,(26867/250000)⟩⟩,
   .regular ⟨.polynomial 92,[499, 62, 11, 479, 31],⟨areaIndex (0,3,9),true,(127431/1000000)⟩⟩, .regular ⟨.polynomial 87,[50, 462, 44, 467, 43],⟨areaIndex (3,4,7),true,(25071/200000)⟩⟩,
   .regular ⟨.polynomial 78,[10, 468, 19, 470, 26],⟨areaIndex (0,3,7),true,(46121/200000)⟩⟩, .regular ⟨.polynomial 78,[11, 469, 20, 471, 30],⟨areaIndex (5,7,9),true,(161771/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[47, 0, 12, 465, 46],⟨areaIndex (4,5,7),true,(101759/500000)⟩⟩, .regular ⟨.polynomial 88,[43, 471, 21, 473, 29],⟨areaIndex (2,3,7),true,(37853/200000)⟩⟩,
   .regular ⟨.polynomial 85,[24, 8, 57, 489, 26],⟨areaIndex (0,4,8),true,(34681/250000)⟩⟩, .regular ⟨.polynomial 70,[0, 26, 497, 10, 28],⟨areaIndex (4,7,8),true,(143959/1000000)⟩⟩,
   .regular ⟨.polynomial 71,[8, 13, 18, 496, 459],⟨areaIndex (0,2,9),true,(31579/250000)⟩⟩, .regular ⟨.polynomial 93,[8, 5, 16, 475, 51],⟨areaIndex (3,5,9),true,(18651/125000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (3,5,9),true,(18651/125000)⟩, ⟨areaIndex (0,2,9),true,(31579/250000)⟩, ⟨areaIndex (4,7,8),true,(143959/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(34681/250000)⟩, ⟨areaIndex (2,3,7),true,(37853/200000)⟩, ⟨areaIndex (4,5,7),true,(101759/500000)⟩,
   ⟨areaIndex (5,7,9),true,(161771/1000000)⟩, ⟨areaIndex (0,3,7),true,(46121/200000)⟩, ⟨areaIndex (3,4,7),true,(25071/200000)⟩,
   ⟨areaIndex (0,3,9),true,(127431/1000000)⟩, ⟨areaIndex (0,1,9),true,(26867/250000)⟩, ⟨areaIndex (0,2,5),true,(112071/500000)⟩] ++ state36

theorem steps37_checked : replay facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 13,[469, 23, 33, 505, 0, 3, 465],⟨areaIndex (3,5,8),true,(13707/125000)⟩⟩, .regular ⟨.polynomial 53,[494, 28, 13, 25, 23, 501, 20],⟨areaIndex (1,8,9),true,(300973/1000000)⟩⟩,
   .regular ⟨.polynomial 54,[9, 495, 31, 514, 502, 18, 38],⟨areaIndex (0,3,8),true,(212253/1000000)⟩⟩, .regular ⟨.polynomial 55,[503, 25, 28, 515, 30, 496, 39],⟨areaIndex (0,8,9),true,(121153/500000)⟩⟩,
   .regular ⟨.polynomial 15,[57, 4, 475, 25, 24, 482, 461],⟨areaIndex (0,7,9),true,(77077/250000)⟩⟩, .regular ⟨.polynomial 20,[518, 7, 21, 505, 517, 34, 473],⟨areaIndex (1,7,8),true,(121173/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[515, 8, 55, 506, 61, 35, 474],⟨areaIndex (2,7,8),true,(133533/1000000)⟩⟩, .regular ⟨.polynomial 22,[10, 507, 9],⟨areaIndex (0,4,7),true,(375683/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[473, 3, 479],⟨areaIndex (0,4,7),false,(476719/1000000)⟩⟩, .regular ⟨.polynomial 23,[1, 474, 480],⟨areaIndex (0,7,9),false,(6396/15625)⟩⟩,
   .regular ⟨.polynomial 23,[2, 5, 481],⟨areaIndex (0,4,9),true,(776991/1000000)⟩⟩, .regular ⟨.polynomial 24,[43, 7, 480],⟨areaIndex (0,5,9),true,(473007/1000000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(473007/1000000)⟩, ⟨areaIndex (0,4,9),true,(776991/1000000)⟩, ⟨areaIndex (0,7,9),false,(6396/15625)⟩,
   ⟨areaIndex (0,4,7),false,(476719/1000000)⟩, ⟨areaIndex (0,4,7),true,(375683/1000000)⟩, ⟨areaIndex (2,7,8),true,(133533/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(121173/1000000)⟩, ⟨areaIndex (0,7,9),true,(77077/250000)⟩, ⟨areaIndex (0,8,9),true,(121153/500000)⟩,
   ⟨areaIndex (0,3,8),true,(212253/1000000)⟩, ⟨areaIndex (1,8,9),true,(300973/1000000)⟩, ⟨areaIndex (3,5,8),true,(13707/125000)⟩] ++ state37

theorem steps38_checked : replay facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 27,[16, 499, 20],⟨areaIndex (2,3,4),true,(20381/50000)⟩⟩, .regular ⟨.polynomial 29,[21, 491, 18],⟨areaIndex (3,4,5),true,(421873/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[471, 22, 492],⟨areaIndex (4,5,7),false,(39741/125000)⟩⟩, .regular ⟨.polynomial 31,[20, 486, 21],⟨areaIndex (4,5,9),true,(458289/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[18, 487, 41],⟨areaIndex (4,8,9),true,(76291/200000)⟩⟩, .regular ⟨.polynomial 62,[1],⟨areaIndex (2,5,9),false,(541711/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[32],⟨areaIndex (4,5,9),false,(618277/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,3,5),false,(578127/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[7],⟨areaIndex (2,4,5),false,(29619/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,2,5, false⟩,[489, 29, 13, 28, 32, 1, 0],⟨areaIndex (2,5,7),false,(232501/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,2,3, false⟩,[13, 24, 522, 25, 531, 9, 26],⟨areaIndex (2,3,8),true,(125689/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,7,4), 8,2,9, false⟩,[14, 25, 523, 26, 24, 38, 49],⟨areaIndex (2,8,9),true,(100689/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,8,9),true,(100689/500000)⟩, ⟨areaIndex (2,3,8),true,(125689/500000)⟩, ⟨areaIndex (2,5,7),false,(232501/500000)⟩,
   ⟨areaIndex (2,4,5),false,(29619/50000)⟩, ⟨areaIndex (2,3,5),false,(578127/1000000)⟩, ⟨areaIndex (4,5,9),false,(618277/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(541711/1000000)⟩, ⟨areaIndex (4,8,9),true,(76291/200000)⟩, ⟨areaIndex (4,5,9),true,(458289/1000000)⟩,
   ⟨areaIndex (4,5,7),false,(39741/125000)⟩, ⟨areaIndex (3,4,5),true,(421873/1000000)⟩, ⟨areaIndex (2,3,4),true,(20381/50000)⟩] ++ state38

theorem steps39_checked : replay facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(0,9,4), 7,0,3, true⟩,[489, 495, 19, 16, 492, 33],⟨areaIndex (0,3,7),false,(21231/62500)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,4, false⟩,[490, 496, 20, 17, 537, 486],⟨areaIndex (1,4,7),false,(235883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,4,5, false⟩,[491, 497, 21, 18, 531, 10],⟨areaIndex (4,5,7),true,(205939/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,5,9, true⟩,[492, 498, 22, 19, 15, 8],⟨areaIndex (5,7,9),false,(119073/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,7,4), 8,0,5, true⟩,[2, 30, 22, 521, 539, 533, 46],⟨areaIndex (0,5,8),true,(69239/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 8,0,3, true⟩,[490, 12, 27, 522, 542, 497, 38],⟨areaIndex (0,3,8),false,(315491/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,4), 8,1,9, true⟩,[491, 13, 28, 523, 491],⟨areaIndex (1,8,9),false,(51981/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[11, 30, 514, 8, 545, 544, 542],⟨areaIndex (0,1,8),true,(102879/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,7,5), 8,3,9, true⟩,[10, 502, 25, 515, 521, 32, 508],⟨areaIndex (3,8,9),true,(109141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,7, false⟩,[15, 502, 9, 516, 37, 511, 509],⟨areaIndex (3,7,8),true,(54763/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,4,5), 7,0,9, false⟩,[491, 7, 512, 42, 43, 23, 22],⟨areaIndex (0,7,9),true,(80213/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,4,5), 7,8,9, false⟩,[492, 8, 513, 43, 2, 18, 504],⟨areaIndex (7,8,9),true,(149221/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (7,8,9),true,(149221/1000000)⟩, ⟨areaIndex (0,7,9),true,(80213/250000)⟩, ⟨areaIndex (3,7,8),true,(54763/500000)⟩,
   ⟨areaIndex (3,8,9),true,(109141/1000000)⟩, ⟨areaIndex (0,1,8),true,(102879/1000000)⟩, ⟨areaIndex (1,8,9),false,(51981/125000)⟩,
   ⟨areaIndex (0,3,8),false,(315491/1000000)⟩, ⟨areaIndex (0,5,8),true,(69239/500000)⟩, ⟨areaIndex (5,7,9),false,(119073/500000)⟩,
   ⟨areaIndex (4,5,7),true,(205939/1000000)⟩, ⟨areaIndex (1,4,7),false,(235883/500000)⟩, ⟨areaIndex (0,3,7),false,(21231/62500)⟩] ++ state39

theorem steps40_checked : replay facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 40,[33, 7, 35],⟨areaIndex (0,3,5),true,(460387/1000000)⟩⟩, .regular ⟨.polynomial 63,[29, 2, 508],⟨areaIndex (0,4,9),true,(157907/200000)⟩⟩,
   .regular ⟨.polynomial 63,[503, 3, 509],⟨areaIndex (0,4,7),false,(18567/40000)⟩⟩, .regular ⟨.polynomial 42,[10, 539, 509],⟨areaIndex (0,5,7),true,(162239/500000)⟩⟩,
   .regular ⟨.polynomial 75,[11, 36, 509],⟨areaIndex (0,5,9),true,(59223/125000)⟩⟩, .regular ⟨.polynomial 66,[49, 7, 43],⟨areaIndex (3,4,8),true,(9471/25000)⟩⟩,
   .regular ⟨.polynomial 47,[44, 513, 6],⟨areaIndex (4,8,9),true,(19309/50000)⟩⟩, .regular ⟨.polynomial 94,[46, 8, 5, 543, 4],⟨areaIndex (0,8,9),true,(254077/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[553, 44, 7, 533, 24],⟨areaIndex (0,3,9),true,(69793/500000)⟩⟩, .regular ⟨.polynomial 10,[37, 523, 5, 53, 30],⟨areaIndex (0,3,7),true,(29729/125000)⟩⟩,
   .regular ⟨.polynomial 87,[0, 517, 38, 522, 36],⟨areaIndex (3,4,7),true,(69693/500000)⟩⟩, .regular ⟨.polynomial 78,[7, 523, 12, 525, 19],⟨areaIndex (0,3,7),true,(63003/250000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (0,3,7),true,(63003/250000)⟩, ⟨areaIndex (3,4,7),true,(69693/500000)⟩, ⟨areaIndex (0,3,7),true,(29729/125000)⟩,
   ⟨areaIndex (0,3,9),true,(69793/500000)⟩, ⟨areaIndex (0,8,9),true,(254077/1000000)⟩, ⟨areaIndex (4,8,9),true,(19309/50000)⟩,
   ⟨areaIndex (3,4,8),true,(9471/25000)⟩, ⟨areaIndex (0,5,9),true,(59223/125000)⟩, ⟨areaIndex (0,5,7),true,(162239/500000)⟩,
   ⟨areaIndex (0,4,7),false,(18567/40000)⟩, ⟨areaIndex (0,4,9),true,(157907/200000)⟩, ⟨areaIndex (0,3,5),true,(460387/1000000)⟩] ++ state40

theorem steps41_checked : replay facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 78,[8, 524, 13, 526, 23],⟨areaIndex (5,7,9),true,(88337/500000)⟩⟩, .regular ⟨.polynomial 85,[17, 6, 5, 542, 18],⟨areaIndex (0,4,8),true,(3809/25000)⟩⟩,
   .regular ⟨.polynomial 70,[0, 16, 550, 8, 20],⟨areaIndex (4,7,8),true,(164567/1000000)⟩⟩, .regular ⟨.polynomial 93,[6, 2, 10, 527, 41],⟨areaIndex (3,5,9),true,(83943/500000)⟩⟩,
   .regular ⟨.polynomial 15,[44, 0, 523, 15, 14, 530, 509],⟨areaIndex (0,7,9),true,(167183/500000)⟩⟩, .regular ⟨.polynomial 22,[3, 553, 2],⟨areaIndex (0,4,7),true,(409927/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[519, 1, 525],⟨areaIndex (0,4,7),false,(450661/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,3,4), 7,0,3, true⟩,[523, 8, 1, 7, 523],⟨areaIndex (0,3,7),false,(148137/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,7,4), 8,3,7, true⟩,[1, 5, 556, 6, 0, 9],⟨areaIndex (3,7,8),false,(21241/200000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (3,7,8),false,(21241/200000)⟩, ⟨areaIndex (0,3,7),false,(148137/500000)⟩, ⟨areaIndex (0,4,7),false,(450661/1000000)⟩,
   ⟨areaIndex (0,4,7),true,(409927/1000000)⟩, ⟨areaIndex (0,7,9),true,(167183/500000)⟩, ⟨areaIndex (3,5,9),true,(83943/500000)⟩,
   ⟨areaIndex (4,7,8),true,(164567/1000000)⟩, ⟨areaIndex (0,4,8),true,(3809/25000)⟩, ⟨areaIndex (5,7,9),true,(88337/500000)⟩] ++ state41

theorem steps42_checked : replay facts clauses state41 steps42 = some state42 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  exact false_of_endpoints (l := 23) (u := 0)
    (index := areaIndex (3,7,8)) (low := (54763/500000))
    (high := (21241/200000)) hb43
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.EFHA.RmmmpmmppStage0
