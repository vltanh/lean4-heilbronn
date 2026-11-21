module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmpppppmppm-1 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage1

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((60229/500000),(621251/1000000)), ((13217/125000),(589857/1000000)), ((709417/1000000),(54859/62500)), ((568659/1000000),(907/1000)), ((709417/1000000),(54859/62500)), ((568659/1000000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((19537/50000),(338131/500000)), ((1581/6250),(623177/1000000)), ((5483/40000),(514873/1000000)), ((230327/500000),(894047/1000000)), ((429413/500000),(1)), ((146307/1000000),(129561/250000))]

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
   Bracket.fact (1,3,7) true, Bracket.fact (2,4,7) true, Bracket.fact (3,5,8) true,
   Bracket.fact (0,7,9) false, Bracket.fact (1,4,7) true, Bracket.fact (5,7,9) true,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,7,9) false,
   Bracket.fact (0,8,9) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (1,4,8) true, Bracket.fact (2,4,8) true, Bracket.fact (3,5,7) true]

def seeds : List Endpoint :=
  [⟨areaIndex (3,5,9),false,(386911091/500000000)⟩, ⟨areaIndex (2,8,9),false,(556407666849/1000000000000)⟩, ⟨areaIndex (2,5,9),false,(164558525937/250000000000)⟩,
   ⟨areaIndex (2,4,9),false,(290583/1000000)⟩, ⟨areaIndex (2,4,5),false,(54859/62500)⟩, ⟨areaIndex (2,3,9),false,(221044454019/1000000000000)⟩,
   ⟨areaIndex (2,3,5),false,(934024219/1000000000)⟩, ⟨areaIndex (2,3,4),false,(290583/1000000)⟩, ⟨areaIndex (1,8,9),false,(158985786267/200000000000)⟩,
   ⟨areaIndex (1,5,9),false,(29658157737/31250000000)⟩, ⟨areaIndex (1,4,9),false,(805941243933/1000000000000)⟩, ⟨areaIndex (1,4,5),false,(54859/62500)⟩,
   ⟨areaIndex (1,3,8),false,(781692842007/1000000000000)⟩, ⟨areaIndex (0,4,9),false,(861204279967/1000000000000)⟩, ⟨areaIndex (0,4,5),false,(24125397289/31250000000)⟩,
   ⟨areaIndex (0,2,9),false,(548176083081/1000000000000)⟩, ⟨areaIndex (0,2,4),false,(54859/62500)⟩, ⟨areaIndex (0,1,4),false,(768707086637/1000000000000)⟩,
   ⟨areaIndex (0,1,3),false,(789802047893/1000000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(93/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,7,9),true,(93/1000)⟩,
   ⟨areaIndex (4,5,9),true,(85441474063/250000000000)⟩, ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (4,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,5,9),true,(279/1000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,7),true,(279/1000)⟩,
   ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,7),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(279/1000)⟩, ⟨areaIndex (2,5,8),true,(93/1000)⟩,
   ⟨areaIndex (2,4,9),true,(93/1000)⟩, ⟨areaIndex (2,4,8),true,(279/1000)⟩, ⟨areaIndex (2,4,5),true,(709417/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩, ⟨areaIndex (2,3,4),true,(7641/62500)⟩,
   ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(279/1000)⟩, ⟨areaIndex (1,5,8),true,(93/1000)⟩,
   ⟨areaIndex (1,4,7),true,(93/1000)⟩, ⟨areaIndex (1,4,5),true,(347/500)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(347/500)⟩, ⟨areaIndex (1,3,4),true,(149029491/1000000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,8),true,(93/1000)⟩, ⟨areaIndex (1,2,4),true,(2989/25000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (0,5,9),true,(279/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(279/1000)⟩, ⟨areaIndex (0,3,7),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(7995908109/62500000000)⟩,
   ⟨areaIndex (0,2,4),true,(709417/1000000)⟩, ⟨areaIndex (0,1,7),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (3,5,9) true false
      [((-1),[13]), ((-1),[5, 12]), ((1),[5]), ((1),[3, 12])] (386911091/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,8,9) false false
      [((-1),[10, 13]), ((1),[2, 13]), ((1),[11, 12]), ((-1),[2, 11])] (556407666849/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (164558525937/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (290583/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (54859/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (221044454019/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (934024219/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (290583/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,8,9) false false
      [((-1),[10, 13]), ((1),[1, 13]), ((1),[11, 12]), ((-1),[1, 11])] (158985786267/200000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (29658157737/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (805941243933/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (54859/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,8) true false
      [((1),[11]), ((-1),[1, 11]), ((-1),[3, 10]), ((1),[1, 3])] (781692842007/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,9) false false
      [((-1),[4, 13]), ((1),[0, 4]), ((1),[12]), ((-1),[0, 12])] (861204279967/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,4,5) true false
      [((1),[4, 5]), ((-1),[0, 4])] (24125397289/31250000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (548176083081/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (54859/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (768707086637/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,3) true false
      [((1),[1, 3]), ((-1),[0, 1]), ((1),[0])] (789802047893/1000000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (85441474063/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,5,7) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (709417/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (7641/62500) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (149029491/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,4) true true
      [((-1),[2]), ((1),[1])] (2989/25000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (7995908109/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (709417/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (1,4,5) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (2,4,5) 8

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause2 : Clause := [(relation2.index facts false).getD []]

def relation3 : Relation := .plucker ⟨1,0,2,4,5⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨2,0,1,4,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,1,3,5,9⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨4,2,3,8,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,1,3,8,9⟩

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .plucker ⟨5,2,3,8,9⟩

def clause10 : Clause := [(relation10.index facts true).getD []]

def relation11 : Relation := .plucker ⟨9,2,3,4,8⟩

def clause11 : Clause := [(relation11.index facts true).getD []]

def relation12 : Relation := .six 1 3 2 5 7 8

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .six 1 4 2 3 5 7

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .six 1 4 2 3 5 9

def clause14 : Clause := [(relation14.index facts false).getD []]

def relation15 : Relation := .six 1 4 2 5 7 8

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 2 5 0 3 4 7

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 2 5 1 3 4 7

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 2 8 1 4 5 7

def clause18 : Clause := [(relation18.index facts true).getD []]

def relation19 : Relation := .six 5 9 2 4 7 8

def clause19 : Clause := [(relation19.index facts false).getD []]

def relation20 : Relation := .six 7 8 1 2 4 5

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 7 8 2 3 4 9

def clause21 : Clause := [(relation21.index facts true).getD []]

def relation22 : Relation := .affine (0,1,3,7)

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .affine (1,4,5,8)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (1,4,7,8)

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (2,3,7,8)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (2,4,7,8)

def clause26 : Clause := [(relation26.index facts false).getD []]

def relation27 : Relation := .affine (2,5,7,9)

def clause27 : Clause := [(relation27.index facts true).getD []]

def relation28 : Relation := .affine (3,5,7,8)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (3,5,8,9)

def clause29 : Clause := [(relation29.index facts false).getD []]

def relation30 : Relation := .affine (4,5,7,8)

def clause30 : Clause := [(relation30.index facts true).getD []]

def terms31 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-1),[(2,4,8),(2,8,9)]), ((-1023/1000),[(2,4,8)]), ((1023/1000),[(4,8,9)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 8) (b := 4) (c := 3) (d := 9) (e := 2) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def terms33 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms34 : SignedPoly := [((0),[]), ((1),[(0,2,5)]), ((-1),[(0,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.2.2
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((-10137/20000),[]), ((1),[(1,4,5)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 4 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation37 : Relation := .fan (0,5,9) 7

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,5,9) 7

def clause38 : Clause := [(relation38.index facts false).getD []]

def relation39 : Relation := .fan (2,3,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (2,4,8) 7

def clause40 : Clause := [(relation40.index facts true).getD []]

def relation41 : Relation := .fan (2,5,9) 7

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .fan (2,8,9) 7

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .fan (3,5,9) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (4,5,7) 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .plucker ⟨2,0,1,4,5⟩

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .plucker ⟨5,1,4,8,9⟩

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .plucker ⟨5,2,4,8,9⟩

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .six 1 7 2 4 5 9

def clause48 : Clause := [(relation48.index facts false).getD []]

def relation49 : Relation := .six 4 8 2 3 5 9

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .six 5 9 2 3 7 8

def clause50 : Clause := [(relation50.index facts false).getD []]

def relation51 : Relation := .six 7 9 2 3 4 5

def clause51 : Clause := [(relation51.index facts false).getD []]

def relation52 : Relation := .affine (0,1,4,7)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (4,5,8,9)

def clause53 : Clause := [(relation53.index facts false).getD []]

def terms54 : SignedPoly := [((-1),[(2,8,9),(2,4,8)]), ((1023/1000),[(2,8,9)]), ((-1023/1000),[(2,4,9)])]

def clause54 : Clause := [(terms54.index facts).getD []]

theorem clause54_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause54).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms54 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 2) (b := 9) (c := 3) (d := 4) (e := 8) (sg := true) (by decide) (by decide +kernel)
  norm_num [terms54,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation55 : Relation := .affine (1,4,7,9)

def clause55 : Clause := [(relation55.index facts false).getD []]

def terms56 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause56 : Clause := [(terms56.index facts).getD []]

theorem clause56_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause56).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms56 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms56,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation57 : Relation := .fan (0,4,5) 8

def clause57 : Clause := [(relation57.index facts true).getD []]

def relation58 : Relation := .plucker ⟨4,0,2,3,8⟩

def clause58 : Clause := [(relation58.index facts true).getD []]

def relation59 : Relation := .plucker ⟨4,2,3,5,9⟩

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .plucker ⟨5,0,4,8,9⟩

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .affine (0,4,5,8)

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .affine (2,3,5,8)

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .fan (2,3,5) 8

def clause63 : Clause := [(relation63.index facts true).getD []]

def relation64 : Relation := .six 7 8 0 2 4 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,7,8,9)

def clause65 : Clause := [(relation65.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 true (by decide) (by decide +kernel),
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
   UpperPairSidePair.equation_clause hs relation29 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 true (by decide) (by decide +kernel),
   clause31_holds S hbox hs,
   clause32_holds S hs,
   clause33_holds S hs,
   clause34_holds S hs,
   clause35_holds S hs,
   clause36_holds S hs,
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   clause54_holds S hs,
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   clause56_holds S hbox hs,
   UpperPairSidePair.equation_clause hs relation57 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[11, 47, 25],⟨areaIndex (1,4,8),false,(21617/31250)⟩⟩, .regular ⟨.polynomial 1,[5, 39, 26],⟨areaIndex (2,4,8),false,(21617/31250)⟩⟩,
   .regular ⟨.polynomial 2,[68, 62, 67, 65, 19],⟨areaIndex (0,2,5),true,(119581/1000000)⟩⟩, .regular ⟨.polynomial 3,[69, 52, 68, 58, 20],⟨areaIndex (1,2,5),true,(49213/500000)⟩⟩,
   .regular ⟨.polynomial 4,[70, 43, 67, 57, 19],⟨areaIndex (1,2,4),true,(34033/250000)⟩⟩, .regular ⟨.polynomial 5,[1, 47, 58, 48, 7],⟨areaIndex (1,2,3),true,(111959/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[50, 43, 48, 47, 12],⟨areaIndex (2,4,9),true,(53577/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 33, 55, 48, 18],⟨areaIndex (2,4,7),true,(29609/250000)⟩⟩,
   .regular ⟨.polynomial 8,[48, 38, 1, 39, 15],⟨areaIndex (4,8,9),true,(123587/1000000)⟩⟩, .regular ⟨.polynomial 9,[60, 29, 55, 37, 9],⟨areaIndex (1,5,8),true,(116937/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[53, 30, 47, 38, 10],⟨areaIndex (2,5,8),true,(116937/1000000)⟩⟩, .regular ⟨.polynomial 11,[53, 2, 45, 41, 14],⟨areaIndex (3,8,9),true,(64423/500000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(64423/500000)⟩, ⟨areaIndex (2,5,8),true,(116937/1000000)⟩, ⟨areaIndex (1,5,8),true,(116937/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(123587/1000000)⟩, ⟨areaIndex (2,4,7),true,(29609/250000)⟩, ⟨areaIndex (2,4,9),true,(53577/500000)⟩,
   ⟨areaIndex (1,2,3),true,(111959/1000000)⟩, ⟨areaIndex (1,2,4),true,(34033/250000)⟩, ⟨areaIndex (1,2,5),true,(49213/500000)⟩,
   ⟨areaIndex (0,2,5),true,(119581/1000000)⟩, ⟨areaIndex (2,4,8),false,(21617/31250)⟩, ⟨areaIndex (1,4,8),false,(21617/31250)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[34, 6, 48, 63, 1, 62, 24],⟨areaIndex (2,5,7),true,(109799/1000000)⟩⟩, .regular ⟨.polynomial 13,[56, 61, 42, 8, 0, 65, 24],⟨areaIndex (2,3,7),true,(27089/200000)⟩⟩,
   .regular ⟨.polynomial 14,[41, 9, 51, 66, 56, 63, 20],⟨areaIndex (1,4,9),true,(3857/25000)⟩⟩, .regular ⟨.polynomial 15,[37, 10, 51, 64, 4, 63, 14],⟨areaIndex (2,5,7),true,(63663/500000)⟩⟩,
   .regular ⟨.polynomial 16,[78, 0, 48, 13, 77, 57, 22],⟨areaIndex (0,4,7),true,(49991/500000)⟩⟩, .regular ⟨.polynomial 17,[69, 1, 49, 13, 65, 60, 21],⟨areaIndex (1,3,7),true,(52789/500000)⟩⟩,
   .regular ⟨.polynomial 18,[67, 54, 44, 72, 66, 7, 16],⟨areaIndex (1,5,7),true,(73267/500000)⟩⟩, .regular ⟨.polynomial 19,[11, 39, 55, 43, 59, 40, 21],⟨areaIndex (4,7,8),true,(104439/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[15, 42, 69, 56, 16, 0, 24],⟨areaIndex (1,7,8),true,(49833/500000)⟩⟩, .regular ⟨.polynomial 21,[65, 40, 51, 57, 63, 1, 24],⟨areaIndex (3,7,8),true,(102317/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[86, 83, 4],⟨areaIndex (0,1,3),true,(145789/500000)⟩⟩, .regular ⟨.polynomial 23,[34, 13, 48],⟨areaIndex (1,4,8),false,(667807/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(667807/1000000)⟩, ⟨areaIndex (0,1,3),true,(145789/500000)⟩, ⟨areaIndex (3,7,8),true,(102317/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(49833/500000)⟩, ⟨areaIndex (4,7,8),true,(104439/1000000)⟩, ⟨areaIndex (1,5,7),true,(73267/500000)⟩,
   ⟨areaIndex (1,3,7),true,(52789/500000)⟩, ⟨areaIndex (0,4,7),true,(49991/500000)⟩, ⟨areaIndex (2,5,7),true,(63663/500000)⟩,
   ⟨areaIndex (1,4,9),true,(3857/25000)⟩, ⟨areaIndex (2,3,7),true,(27089/200000)⟩, ⟨areaIndex (2,5,7),true,(109799/1000000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[72, 3, 4],⟨areaIndex (1,4,8),true,(59421/200000)⟩⟩, .regular ⟨.polynomial 25,[11, 61, 3],⟨areaIndex (2,3,8),true,(165381/500000)⟩⟩,
   .regular ⟨.polynomial 26,[18, 62, 6],⟨areaIndex (2,4,8),true,(2527/8000)⟩⟩, .regular ⟨.polynomial 27,[11, 62, 48],⟨areaIndex (2,5,9),true,(156663/500000)⟩⟩,
   .regular ⟨.polynomial 28,[56, 6, 50],⟨areaIndex (3,5,7),true,(288317/1000000)⟩⟩, .regular ⟨.polynomial 29,[57, 17, 49],⟨areaIndex (3,5,9),true,(157423/500000)⟩⟩,
   .regular ⟨.polynomial 30,[55, 10, 52],⟨areaIndex (4,5,7),true,(290439/1000000)⟩⟩, .regular ⟨.polynomial 31,[3],⟨areaIndex (4,5,9),false,(343337/500000)⟩⟩,
   .support 32 ⟨areaIndex (2,4,8), areaIndex (2,8,9), areaIndex (4,8,9), (1023/1000)⟩ [5, 33] ⟨areaIndex (4,8,9),true,(144071/1000000)⟩, .regular ⟨.polynomial 33,[27],⟨areaIndex (1,2,5),true,(111959/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[94],⟨areaIndex (0,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 35,[68],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (0,2,5),true,(279/1000)⟩, ⟨areaIndex (1,2,5),true,(111959/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(144071/1000000)⟩, ⟨areaIndex (4,5,9),false,(343337/500000)⟩, ⟨areaIndex (4,5,7),true,(290439/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(157423/500000)⟩, ⟨areaIndex (3,5,7),true,(288317/1000000)⟩, ⟨areaIndex (2,5,9),true,(156663/500000)⟩,
   ⟨areaIndex (2,4,8),true,(2527/8000)⟩, ⟨areaIndex (2,3,8),true,(165381/500000)⟩, ⟨areaIndex (1,4,8),true,(59421/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[54, 18, 97, 100, 95, 11, 67],⟨areaIndex (4,7,8),true,(117033/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,4,5), 8,3,7, true⟩,[51, 62, 95, 96, 98, 69, 8],⟨areaIndex (3,7,8),true,(7283/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[51, 61, 94, 21, 104, 33, 91],⟨areaIndex (1,2,7),true,(97657/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[50, 8, 20, 87, 33, 83, 82],⟨areaIndex (2,3,7),true,(175347/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[51, 9, 21, 88, 35, 81],⟨areaIndex (2,4,7),true,(12021/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[17, 4, 20, 89, 94, 34, 75],⟨areaIndex (2,7,9),true,(24203/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[50, 61, 87, 21, 94, 73, 72],⟨areaIndex (3,4,7),true,(49777/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[7, 71, 32, 17, 109, 20, 108],⟨areaIndex (0,1,8),true,(59301/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[8, 72, 33, 18, 8],⟨areaIndex (2,3,8),false,(697063/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,2,4, true⟩,[9, 73, 34, 19, 89, 49],⟨areaIndex (2,4,8),false,(658817/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[10, 74, 35, 20, 51, 48],⟨areaIndex (2,8,9),false,(66797/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,8), 7,0,1, false⟩,[2, 9, 83, 7, 113, 24, 3],⟨areaIndex (0,1,7),true,(125933/1000000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (0,1,7),true,(125933/1000000)⟩, ⟨areaIndex (2,8,9),false,(66797/125000)⟩, ⟨areaIndex (2,4,8),false,(658817/1000000)⟩,
   ⟨areaIndex (2,3,8),false,(697063/1000000)⟩, ⟨areaIndex (0,1,8),true,(59301/500000)⟩, ⟨areaIndex (3,4,7),true,(49777/500000)⟩,
   ⟨areaIndex (2,7,9),true,(24203/200000)⟩, ⟨areaIndex (2,4,7),true,(12021/100000)⟩, ⟨areaIndex (2,3,7),true,(175347/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(97657/1000000)⟩, ⟨areaIndex (3,7,8),true,(7283/62500)⟩, ⟨areaIndex (4,7,8),true,(117033/1000000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[52, 17, 32, 7, 90, 78, 18],⟨areaIndex (3,7,9),true,(61691/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[53, 74, 38, 22, 91, 79, 19],⟨areaIndex (3,8,9),true,(43209/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[4, 13, 86, 9, 16, 99, 40],⟨areaIndex (1,5,7),true,(195029/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[4, 70, 9, 87, 16, 109, 108],⟨areaIndex (0,5,7),true,(7887/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[20, 72, 19, 77, 63, 37],⟨areaIndex (1,4,8),false,(309547/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[21, 73, 20, 78, 57, 46],⟨areaIndex (2,4,8),false,(625477/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[33, 76],⟨areaIndex (1,4,5),true,(174879/250000)⟩⟩, .regular ⟨.polynomial 37,[3, 111, 76],⟨areaIndex (0,5,9),true,(17187/50000)⟩⟩,
   .regular ⟨.polynomial 38,[5, 101, 77],⟨areaIndex (1,5,9),true,(381029/1000000)⟩⟩, .regular ⟨.polynomial 39,[17, 93, 19],⟨areaIndex (2,3,8),true,(3079/8000)⟩⟩,
   .regular ⟨.polynomial 40,[17, 94, 21],⟨areaIndex (2,4,8),true,(330243/1000000)⟩⟩, .regular ⟨.polynomial 41,[43, 17, 80],⟨areaIndex (2,5,9),true,(341341/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(341341/1000000)⟩, ⟨areaIndex (2,4,8),true,(330243/1000000)⟩, ⟨areaIndex (2,3,8),true,(3079/8000)⟩,
   ⟨areaIndex (1,5,9),true,(381029/1000000)⟩, ⟨areaIndex (0,5,9),true,(17187/50000)⟩, ⟨areaIndex (1,4,5),true,(174879/250000)⟩,
   ⟨areaIndex (2,4,8),false,(625477/1000000)⟩, ⟨areaIndex (1,4,8),false,(309547/500000)⟩, ⟨areaIndex (0,5,7),true,(7887/50000)⟩,
   ⟨areaIndex (1,5,7),true,(195029/1000000)⟩, ⟨areaIndex (3,8,9),true,(43209/250000)⟩, ⟨areaIndex (3,7,9),true,(61691/500000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 42,[96, 18, 79],⟨areaIndex (2,8,9),true,(61403/200000)⟩⟩, .regular ⟨.polynomial 43,[89, 11, 81],⟨areaIndex (3,5,9),true,(89709/250000)⟩⟩,
   .regular ⟨.polynomial 44,[87, 25, 84],⟨areaIndex (4,5,7),true,(303033/1000000)⟩⟩, .regular ⟨.polynomial 45,[129, 104, 28, 58, 79],⟨areaIndex (1,2,5),true,(29609/250000)⟩⟩,
   .regular ⟨.polynomial 4,[130, 57, 127, 117, 79],⟨areaIndex (1,2,4),true,(69267/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 107, 118, 108, 67],⟨areaIndex (1,2,3),true,(57393/500000)⟩⟩,
   .regular ⟨.polynomial 6,[110, 6, 108, 107, 30],⟨areaIndex (2,4,9),true,(19/160)⟩⟩, .regular ⟨.polynomial 7,[2, 4, 115, 108, 78],⟨areaIndex (2,4,7),true,(7687/62500)⟩⟩,
   .regular ⟨.polynomial 46,[13, 88, 11, 93, 36],⟨areaIndex (1,5,8),true,(18293/125000)⟩⟩, .regular ⟨.polynomial 47,[110, 89, 9, 94, 37],⟨areaIndex (2,5,8),true,(142309/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 5, 10, 122, 112, 15, 34],⟨areaIndex (1,4,9),true,(182619/1000000)⟩⟩, .regular ⟨.polynomial 15,[93, 6, 107, 16, 1, 119, 18],⟨areaIndex (2,5,7),true,(147269/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(147269/1000000)⟩, ⟨areaIndex (1,4,9),true,(182619/1000000)⟩, ⟨areaIndex (2,5,8),true,(142309/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(18293/125000)⟩, ⟨areaIndex (2,4,7),true,(7687/62500)⟩, ⟨areaIndex (2,4,9),true,(19/160)⟩,
   ⟨areaIndex (1,2,3),true,(57393/500000)⟩, ⟨areaIndex (1,2,4),true,(69267/500000)⟩, ⟨areaIndex (1,2,5),true,(29609/250000)⟩,
   ⟨areaIndex (4,5,7),true,(303033/1000000)⟩, ⟨areaIndex (3,5,9),true,(89709/250000)⟩, ⟨areaIndex (2,8,9),true,(61403/200000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[96, 33, 12, 120, 5, 21, 76],⟨areaIndex (1,7,9),true,(3143/31250)⟩⟩, .regular ⟨.polynomial 16,[135, 1, 30, 38, 134, 114, 37],⟨areaIndex (0,4,7),true,(15517/125000)⟩⟩,
   .regular ⟨.polynomial 17,[126, 2, 31, 10, 122, 117, 78],⟨areaIndex (1,3,7),true,(111969/1000000)⟩⟩, .regular ⟨.polynomial 49,[13, 16, 15, 106, 117, 100, 39],⟨areaIndex (4,8,9),true,(175189/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[36, 96, 112, 14, 18, 97, 78],⟨areaIndex (3,7,8),true,(129851/1000000)⟩⟩, .regular ⟨.polynomial 20,[12, 99, 22, 113, 13, 40, 81],⟨areaIndex (1,7,8),true,(20917/200000)⟩⟩,
   .regular ⟨.polynomial 51,[122, 99, 111, 36, 119, 29, 42],⟨areaIndex (4,7,9),true,(15181/125000)⟩⟩, .regular ⟨.polynomial 52,[31, 5, 127],⟨areaIndex (0,1,4),true,(343069/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[128, 2, 43],⟨areaIndex (1,4,8),true,(157309/500000)⟩⟩, .regular ⟨.polynomial 25,[41, 117, 4],⟨areaIndex (2,3,8),true,(199099/500000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 118, 45],⟨areaIndex (2,4,8),true,(13321/40000)⟩⟩, .regular ⟨.polynomial 27,[11, 41, 104],⟨areaIndex (2,5,9),true,(90321/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(90321/250000)⟩, ⟨areaIndex (2,4,8),true,(13321/40000)⟩, ⟨areaIndex (2,3,8),true,(199099/500000)⟩,
   ⟨areaIndex (1,4,8),true,(157309/500000)⟩, ⟨areaIndex (0,1,4),true,(343069/1000000)⟩, ⟨areaIndex (4,7,9),true,(15181/125000)⟩,
   ⟨areaIndex (1,7,8),true,(20917/200000)⟩, ⟨areaIndex (3,7,8),true,(129851/1000000)⟩, ⟨areaIndex (4,8,9),true,(175189/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(111969/1000000)⟩, ⟨areaIndex (0,4,7),true,(15517/125000)⟩, ⟨areaIndex (1,7,9),true,(3143/31250)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 53,[109, 8, 104],⟨areaIndex (4,5,9),true,(361189/1000000)⟩⟩, .regular ⟨.polynomial 31,[0],⟨areaIndex (2,5,9),false,(638811/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[2],⟨areaIndex (4,5,9),false,(159679/250000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 33] ⟨areaIndex (2,4,9),true,(119301/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[106, 13, 149, 40, 147, 7, 119],⟨areaIndex (4,7,8),true,(23819/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[102, 10, 145, 15, 155, 24, 142],⟨areaIndex (1,2,7),true,(97917/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[101, 27, 39, 138, 24, 134, 133],⟨areaIndex (2,3,7),true,(35563/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[38, 2, 13, 139, 144, 3, 30],⟨areaIndex (2,7,9),true,(16199/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[56, 120, 22, 10, 97, 6],⟨areaIndex (2,8,9),false,(507763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,4,9, false⟩,[57, 121, 23, 11, 96, 123, 6],⟨areaIndex (4,8,9),false,(244107/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[98, 31, 22, 26, 136, 124, 32],⟨areaIndex (3,7,9),true,(130249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,1, false⟩,[99, 120, 25, 12, 161, 15, 160],⟨areaIndex (0,1,8),true,(133543/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(133543/1000000)⟩, ⟨areaIndex (3,7,9),true,(130249/1000000)⟩, ⟨areaIndex (4,8,9),false,(244107/500000)⟩,
   ⟨areaIndex (2,8,9),false,(507763/1000000)⟩, ⟨areaIndex (2,7,9),true,(16199/125000)⟩, ⟨areaIndex (2,3,7),true,(35563/200000)⟩,
   ⟨areaIndex (1,2,7),true,(97917/1000000)⟩, ⟨areaIndex (4,7,8),true,(23819/200000)⟩, ⟨areaIndex (2,4,9),true,(119301/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(159679/250000)⟩, ⟨areaIndex (2,5,9),false,(638811/1000000)⟩, ⟨areaIndex (4,5,9),true,(361189/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[100, 121, 26, 13, 138, 126, 34],⟨areaIndex (3,8,9),true,(9693/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,0,1, false⟩,[43, 8, 133, 29, 163, 17, 1],⟨areaIndex (0,1,7),true,(69077/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[44, 9, 134, 30, 34, 43, 29],⟨areaIndex (1,5,7),true,(105161/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[6, 118, 7, 135, 64, 157, 43],⟨areaIndex (0,5,7),true,(172991/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,1,9, true⟩,[7, 119, 8, 136, 153, 108],⟨areaIndex (1,7,9),false,(486703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,4,9, false⟩,[8, 120, 9, 137, 104, 7],⟨areaIndex (4,7,9),false,(181299/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[15, 122, 26, 127, 113, 31],⟨areaIndex (1,4,8),false,(595547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[16, 123, 27, 128, 113, 112],⟨areaIndex (1,8,9),false,(158007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[17, 124, 28, 129, 108, 16],⟨areaIndex (2,4,8),false,(604767/1000000)⟩⟩, .regular ⟨.polynomial 36,[27, 127],⟨areaIndex (1,4,5),true,(140887/200000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 162, 127],⟨areaIndex (0,5,9),true,(358991/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 34, 128],⟨areaIndex (1,5,9),true,(201949/500000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(201949/500000)⟩, ⟨areaIndex (0,5,9),true,(358991/1000000)⟩, ⟨areaIndex (1,4,5),true,(140887/200000)⟩,
   ⟨areaIndex (2,4,8),false,(604767/1000000)⟩, ⟨areaIndex (1,8,9),false,(158007/200000)⟩, ⟨areaIndex (1,4,8),false,(595547/1000000)⟩,
   ⟨areaIndex (4,7,9),false,(181299/500000)⟩, ⟨areaIndex (1,7,9),false,(486703/1000000)⟩, ⟨areaIndex (0,5,7),true,(172991/1000000)⟩,
   ⟨areaIndex (1,5,7),true,(105161/500000)⟩, ⟨areaIndex (0,1,7),true,(69077/500000)⟩, ⟨areaIndex (3,8,9),true,(9693/50000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 39,[17, 144, 31],⟨areaIndex (2,3,8),true,(200333/500000)⟩⟩, .regular ⟨.polynomial 40,[41, 145, 20],⟨areaIndex (2,4,8),true,(335087/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[38, 18, 131],⟨areaIndex (2,5,9),true,(369861/1000000)⟩⟩, .regular ⟨.polynomial 42,[147, 19, 130],⟨areaIndex (2,8,9),true,(39449/125000)⟩⟩,
   .regular ⟨.polynomial 43,[140, 15, 132],⟨areaIndex (3,5,9),true,(18993/50000)⟩⟩, .regular ⟨.polynomial 44,[138, 24, 135],⟨areaIndex (4,5,7),true,(61019/200000)⟩⟩,
   .regular ⟨.polynomial 45,[180, 155, 79, 49, 130],⟨areaIndex (1,2,5),true,(119199/1000000)⟩⟩, .regular ⟨.polynomial 4,[181, 27, 178, 168, 130],⟨areaIndex (1,2,4),true,(70297/500000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 158, 169, 159, 30],⟨areaIndex (1,2,3),true,(118387/1000000)⟩⟩, .regular ⟨.polynomial 6,[161, 6, 159, 158, 81],⟨areaIndex (2,4,9),true,(61297/500000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 4, 166, 159, 129],⟨areaIndex (2,4,7),true,(62017/500000)⟩⟩, .regular ⟨.polynomial 46,[13, 139, 11, 144, 32],⟨areaIndex (1,5,8),true,(80689/500000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(80689/500000)⟩, ⟨areaIndex (2,4,7),true,(62017/500000)⟩, ⟨areaIndex (2,4,9),true,(61297/500000)⟩,
   ⟨areaIndex (1,2,3),true,(118387/1000000)⟩, ⟨areaIndex (1,2,4),true,(70297/500000)⟩, ⟨areaIndex (1,2,5),true,(119199/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(61019/200000)⟩, ⟨areaIndex (3,5,9),true,(18993/50000)⟩, ⟨areaIndex (2,8,9),true,(39449/125000)⟩,
   ⟨areaIndex (2,5,9),true,(369861/1000000)⟩, ⟨areaIndex (2,4,8),true,(335087/1000000)⟩, ⟨areaIndex (2,3,8),true,(200333/500000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 47,[161, 140, 9, 145, 33],⟨areaIndex (2,5,8),true,(157147/1000000)⟩⟩, .regular ⟨.polynomial 14,[8, 5, 10, 173, 163, 15, 85],⟨areaIndex (1,4,9),true,(191883/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[144, 6, 158, 16, 1, 170, 19],⟨areaIndex (2,5,7),true,(78249/500000)⟩⟩, .regular ⟨.polynomial 48,[38, 33, 12, 171, 5, 24, 127],⟨areaIndex (1,7,9),true,(13607/125000)⟩⟩,
   .regular ⟨.polynomial 16,[186, 1, 81, 89, 185, 165, 88],⟨areaIndex (0,4,7),true,(62719/500000)⟩⟩, .regular ⟨.polynomial 17,[177, 2, 82, 10, 173, 168, 129],⟨areaIndex (1,3,7),true,(56811/500000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 16, 15, 157, 168, 151, 90],⟨areaIndex (4,8,9),true,(187797/1000000)⟩⟩, .regular ⟨.polynomial 50,[36, 147, 163, 14, 18, 148, 41],⟨areaIndex (3,7,8),true,(69759/500000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 148, 164, 43, 18, 149, 42],⟨areaIndex (4,7,8),true,(119423/1000000)⟩⟩, .regular ⟨.polynomial 20,[13, 151, 23, 165, 14, 0, 133],⟨areaIndex (1,7,8),true,(105751/1000000)⟩⟩,
   .regular ⟨.polynomial 51,[174, 151, 163, 38, 171, 35, 94],⟨areaIndex (4,7,9),true,(63849/500000)⟩⟩, .regular ⟨.polynomial 24,[179, 1, 2],⟨areaIndex (1,4,8),true,(159087/500000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (1,4,8),true,(159087/500000)⟩, ⟨areaIndex (4,7,9),true,(63849/500000)⟩, ⟨areaIndex (1,7,8),true,(105751/1000000)⟩,
   ⟨areaIndex (4,7,8),true,(119423/1000000)⟩, ⟨areaIndex (3,7,8),true,(69759/500000)⟩, ⟨areaIndex (4,8,9),true,(187797/1000000)⟩,
   ⟨areaIndex (1,3,7),true,(56811/500000)⟩, ⟨areaIndex (0,4,7),true,(62719/500000)⟩, ⟨areaIndex (1,7,9),true,(13607/125000)⟩,
   ⟨areaIndex (2,5,7),true,(78249/500000)⟩, ⟨areaIndex (1,4,9),true,(191883/1000000)⟩, ⟨areaIndex (2,5,8),true,(157147/1000000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.polynomial 55,[180, 31, 30],⟨areaIndex (1,4,9),false,(756301/1000000)⟩⟩, .regular ⟨.polynomial 25,[42, 169, 5],⟨areaIndex (2,3,8),true,(410333/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[15, 170, 5],⟨areaIndex (2,4,8),true,(336457/1000000)⟩⟩, .regular ⟨.polynomial 27,[12, 43, 156],⟨areaIndex (2,5,9),true,(37909/100000)⟩⟩,
   .regular ⟨.polynomial 30,[161, 7, 158],⟨areaIndex (4,5,7),true,(305423/1000000)⟩⟩, .regular ⟨.polynomial 53,[162, 10, 157],⟨areaIndex (4,5,9),true,(373797/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[20],⟨areaIndex (2,4,5),false,(438703/500000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(626203/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(62091/100000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [29, 36] ⟨areaIndex (2,4,9),true,(129023/1000000)⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 7,4,8, false⟩,[160, 16, 203, 44, 201, 10, 173],⟨areaIndex (4,7,8),true,(59757/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[156, 12, 199, 18, 209, 27, 196],⟨areaIndex (1,2,7),true,(98139/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (1,2,7),true,(98139/1000000)⟩, ⟨areaIndex (4,7,8),true,(59757/500000)⟩, ⟨areaIndex (2,4,9),true,(129023/1000000)⟩,
   ⟨areaIndex (4,5,9),false,(62091/100000)⟩, ⟨areaIndex (2,5,9),false,(626203/1000000)⟩, ⟨areaIndex (2,4,5),false,(438703/500000)⟩,
   ⟨areaIndex (4,5,9),true,(373797/1000000)⟩, ⟨areaIndex (4,5,7),true,(305423/1000000)⟩, ⟨areaIndex (2,5,9),true,(37909/100000)⟩,
   ⟨areaIndex (2,4,8),true,(336457/1000000)⟩, ⟨areaIndex (2,3,8),true,(410333/1000000)⟩, ⟨areaIndex (1,4,9),false,(756301/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[155, 7, 45, 192, 27, 188, 187],⟨areaIndex (2,3,7),true,(90151/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[156, 8, 46, 193, 29, 186],⟨areaIndex (2,4,7),true,(62043/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[43, 3, 16, 194, 199, 4, 34],⟨areaIndex (2,7,9),true,(33539/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[43, 166, 23, 17, 199, 178, 177],⟨areaIndex (3,4,7),true,(19919/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,2,9, true⟩,[112, 176, 27, 14, 153, 8],⟨areaIndex (2,8,9),false,(491797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 12, 26, 3, 191, 179, 36],⟨areaIndex (3,7,9),true,(2087/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 175, 29, 15, 192, 180, 37],⟨areaIndex (3,8,9),true,(203001/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[46, 8, 187, 5, 36, 45, 31],⟨areaIndex (1,5,7),true,(217849/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[3, 171, 5, 188, 117, 210, 45],⟨areaIndex (0,5,7),true,(22309/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 173, 26, 178, 213, 46],⟨areaIndex (0,5,8),true,(47779/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 174, 27, 179, 165, 32],⟨areaIndex (1,4,8),false,(586067/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,9, true⟩,[14, 175, 28, 180, 22, 164],⟨areaIndex (1,8,9),false,(778039/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (1,8,9),false,(778039/1000000)⟩, ⟨areaIndex (1,4,8),false,(586067/1000000)⟩, ⟨areaIndex (0,5,8),true,(47779/500000)⟩,
   ⟨areaIndex (0,5,7),true,(22309/125000)⟩, ⟨areaIndex (1,5,7),true,(217849/1000000)⟩, ⟨areaIndex (3,8,9),true,(203001/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(2087/15625)⟩, ⟨areaIndex (2,8,9),false,(491797/1000000)⟩, ⟨areaIndex (3,4,7),true,(19919/200000)⟩,
   ⟨areaIndex (2,7,9),true,(33539/250000)⟩, ⟨areaIndex (2,4,7),true,(62043/500000)⟩, ⟨areaIndex (2,3,7),true,(90151/500000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[15, 176, 29, 181, 17, 14],⟨areaIndex (2,4,8),false,(119049/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[16, 177, 30, 182, 160, 17],⟨areaIndex (2,8,9),false,(482141/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[28, 180],⟨areaIndex (1,4,5),true,(705601/1000000)⟩⟩, .regular ⟨.polynomial 57,[218, 5, 184],⟨areaIndex (0,4,5),true,(140779/500000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 216, 181],⟨areaIndex (0,5,9),true,(45559/125000)⟩⟩, .regular ⟨.polynomial 38,[9, 37, 182],⟨areaIndex (1,5,9),true,(83941/200000)⟩⟩,
   .regular ⟨.polynomial 39,[17, 198, 34],⟨areaIndex (2,3,8),true,(20641/50000)⟩⟩, .regular ⟨.polynomial 40,[17, 199, 20],⟨areaIndex (2,4,8),true,(1683/5000)⟩⟩,
   .regular ⟨.polynomial 41,[41, 17, 185],⟨areaIndex (2,5,9),true,(191827/500000)⟩⟩, .regular ⟨.polynomial 42,[201, 18, 184],⟨areaIndex (2,8,9),true,(80039/250000)⟩⟩,
   .regular ⟨.polynomial 43,[194, 15, 186],⟨areaIndex (3,5,9),true,(389001/1000000)⟩⟩, .regular ⟨.polynomial 44,[192, 24, 189],⟨areaIndex (4,5,7),true,(152757/500000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(152757/500000)⟩, ⟨areaIndex (3,5,9),true,(389001/1000000)⟩, ⟨areaIndex (2,8,9),true,(80039/250000)⟩,
   ⟨areaIndex (2,5,9),true,(191827/500000)⟩, ⟨areaIndex (2,4,8),true,(1683/5000)⟩, ⟨areaIndex (2,3,8),true,(20641/50000)⟩,
   ⟨areaIndex (1,5,9),true,(83941/200000)⟩, ⟨areaIndex (0,5,9),true,(45559/125000)⟩, ⟨areaIndex (0,4,5),true,(140779/500000)⟩,
   ⟨areaIndex (1,4,5),true,(705601/1000000)⟩, ⟨areaIndex (2,8,9),false,(482141/1000000)⟩, ⟨areaIndex (2,4,8),false,(119049/200000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 45,[234, 209, 133, 52, 184],⟨areaIndex (1,2,5),true,(59927/500000)⟩⟩, .regular ⟨.polynomial 4,[235, 27, 232, 222, 184],⟨areaIndex (1,2,4),true,(35561/250000)⟩⟩,
   .regular ⟨.polynomial 5,[1, 212, 223, 213, 30],⟨areaIndex (1,2,3),true,(30217/250000)⟩⟩, .regular ⟨.polynomial 58,[234, 202, 230, 215, 14],⟨areaIndex (0,3,4),true,(129939/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[2, 4, 220, 213, 183],⟨areaIndex (2,4,7),true,(4987/40000)⟩⟩, .regular ⟨.polynomial 59,[214, 203, 31, 206, 32],⟨areaIndex (2,3,4),true,(125581/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[14, 194, 13, 199, 33],⟨areaIndex (0,5,8),true,(48381/500000)⟩⟩, .regular ⟨.polynomial 46,[16, 195, 13, 200, 34],⟨areaIndex (1,5,8),true,(42137/250000)⟩⟩,
   .regular ⟨.polynomial 47,[217, 196, 11, 201, 35],⟨areaIndex (2,5,8),true,(4093/25000)⟩⟩, .regular ⟨.polynomial 14,[10, 7, 12, 229, 219, 18, 141],⟨areaIndex (1,4,9),true,(98197/500000)⟩⟩,
   .regular ⟨.polynomial 15,[200, 8, 214, 19, 1, 226, 23],⟨areaIndex (2,5,7),true,(4013/25000)⟩⟩, .regular ⟨.polynomial 48,[41, 35, 14, 227, 37, 27, 40],⟨areaIndex (1,7,9),true,(114509/1000000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (1,7,9),true,(114509/1000000)⟩, ⟨areaIndex (2,5,7),true,(4013/25000)⟩, ⟨areaIndex (1,4,9),true,(98197/500000)⟩,
   ⟨areaIndex (2,5,8),true,(4093/25000)⟩, ⟨areaIndex (1,5,8),true,(42137/250000)⟩, ⟨areaIndex (0,5,8),true,(48381/500000)⟩,
   ⟨areaIndex (2,3,4),true,(125581/1000000)⟩, ⟨areaIndex (2,4,7),true,(4987/40000)⟩, ⟨areaIndex (0,3,4),true,(129939/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(30217/250000)⟩, ⟨areaIndex (1,2,4),true,(35561/250000)⟩, ⟨areaIndex (1,2,5),true,(59927/500000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 16,[8, 1, 32, 145, 241, 221, 144],⟨areaIndex (0,4,7),true,(126373/1000000)⟩⟩, .regular ⟨.polynomial 49,[14, 17, 16, 212, 223, 206, 145],⟨areaIndex (4,8,9),true,(193237/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[37, 202, 218, 15, 19, 203, 42],⟨areaIndex (3,7,8),true,(145859/1000000)⟩⟩, .regular ⟨.polynomial 19,[10, 203, 219, 45, 19, 204, 43],⟨areaIndex (4,7,8),true,(124019/1000000)⟩⟩,
   .regular ⟨.polynomial 20,[14, 206, 25, 220, 15, 0, 45],⟨areaIndex (1,7,8),true,(106807/1000000)⟩⟩, .regular ⟨.polynomial 51,[11, 206, 218, 38, 226, 35, 149],⟨areaIndex (4,7,9),true,(131103/1000000)⟩⟩,
   .regular ⟨.polynomial 61,[245, 11, 211],⟨areaIndex (0,4,5),true,(141381/500000)⟩⟩, .regular ⟨.polynomial 26,[14, 223, 3],⟨areaIndex (2,4,8),true,(170847/500000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 41, 209],⟨areaIndex (2,5,9),true,(96919/250000)⟩⟩, .regular ⟨.polynomial 30,[214, 5, 211],⟨areaIndex (4,5,7),true,(310019/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[215, 8, 210],⟨areaIndex (4,5,9),true,(379237/1000000)⟩⟩, .regular ⟨.polynomial 56,[49],⟨areaIndex (2,4,5),false,(870977/1000000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (2,4,5),false,(870977/1000000)⟩, ⟨areaIndex (4,5,9),true,(379237/1000000)⟩, ⟨areaIndex (4,5,7),true,(310019/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(96919/250000)⟩, ⟨areaIndex (2,4,8),true,(170847/500000)⟩, ⟨areaIndex (0,4,5),true,(141381/500000)⟩,
   ⟨areaIndex (4,7,9),true,(131103/1000000)⟩, ⟨areaIndex (1,7,8),true,(106807/1000000)⟩, ⟨areaIndex (4,7,8),true,(124019/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(145859/1000000)⟩, ⟨areaIndex (4,8,9),true,(193237/1000000)⟩, ⟨areaIndex (0,4,7),true,(126373/1000000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(620763/1000000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(153081/250000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [28, 37] ⟨areaIndex (2,4,9),true,(133869/1000000)⟩, .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(30217/250000)⟩⟩,
   .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(141381/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[210, 11, 253, 16, 263, 27, 250],⟨areaIndex (1,2,7),true,(98317/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[209, 8, 46, 246, 27, 24, 241],⟨areaIndex (2,3,7),true,(182763/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[210, 9, 47, 247, 29, 240],⟨areaIndex (2,4,7),true,(25081/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[45, 16, 15, 248, 253, 5, 34],⟨areaIndex (2,7,9),true,(68247/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,8), 7,3,4, false⟩,[45, 220, 21, 16, 253, 232, 231],⟨areaIndex (3,4,7),true,(99697/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[10, 12, 23, 2, 244, 232, 35],⟨areaIndex (3,7,9),true,(67809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[11, 228, 26, 15, 245, 233, 36],⟨areaIndex (3,8,9),true,(52281/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(52281/250000)⟩, ⟨areaIndex (3,7,9),true,(67809/500000)⟩, ⟨areaIndex (3,4,7),true,(99697/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(68247/500000)⟩, ⟨areaIndex (2,4,7),true,(25081/200000)⟩, ⟨areaIndex (2,3,7),true,(182763/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(98317/1000000)⟩, ⟨areaIndex (0,2,5),true,(141381/500000)⟩, ⟨areaIndex (1,2,5),true,(30217/250000)⟩,
   ⟨areaIndex (2,4,9),true,(133869/1000000)⟩, ⟨areaIndex (4,5,9),false,(153081/250000)⟩, ⟨areaIndex (2,5,9),false,(620763/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[47, 20, 240, 4, 8, 45, 28],⟨areaIndex (1,5,7),true,(22227/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[47, 224, 4, 241, 8, 30, 44],⟨areaIndex (0,5,7),true,(184277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 226, 24, 231, 19, 45],⟨areaIndex (0,5,8),true,(49151/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 227, 25, 232, 218, 29],⟨areaIndex (1,4,8),false,(145323/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 228, 26, 233, 16, 13],⟨areaIndex (2,4,8),false,(586077/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 229, 27, 234, 212, 16],⟨areaIndex (2,8,9),false,(238167/500000)⟩⟩,
   .regular ⟨.polynomial 36,[25, 232],⟨areaIndex (1,4,5),true,(706657/1000000)⟩⟩, .regular ⟨.polynomial 57,[270, 4, 236],⟨areaIndex (0,4,5),true,(142151/500000)⟩⟩,
   .regular ⟨.polynomial 37,[6, 268, 233],⟨areaIndex (0,5,9),true,(370277/1000000)⟩⟩, .regular ⟨.polynomial 38,[8, 33, 234],⟨areaIndex (1,5,9),true,(429779/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[15, 250, 31],⟨areaIndex (2,3,8),true,(210811/500000)⟩⟩, .regular ⟨.polynomial 40,[15, 251, 31],⟨areaIndex (2,4,8),true,(42803/125000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(42803/125000)⟩, ⟨areaIndex (2,3,8),true,(210811/500000)⟩, ⟨areaIndex (1,5,9),true,(429779/1000000)⟩,
   ⟨areaIndex (0,5,9),true,(370277/1000000)⟩, ⟨areaIndex (0,4,5),true,(142151/500000)⟩, ⟨areaIndex (1,4,5),true,(706657/1000000)⟩,
   ⟨areaIndex (2,8,9),false,(238167/500000)⟩, ⟨areaIndex (2,4,8),false,(586077/1000000)⟩, ⟨areaIndex (1,4,8),false,(145323/250000)⟩,
   ⟨areaIndex (0,5,8),true,(49151/500000)⟩, ⟨areaIndex (0,5,7),true,(184277/1000000)⟩, ⟨areaIndex (1,5,7),true,(22227/100000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 41,[37, 15, 237],⟨areaIndex (2,5,9),true,(195007/500000)⟩⟩, .regular ⟨.polynomial 42,[253, 16, 236],⟨areaIndex (2,8,9),true,(161247/500000)⟩⟩,
   .regular ⟨.polynomial 43,[246, 14, 238],⟨areaIndex (3,5,9),true,(98781/250000)⟩⟩, .regular ⟨.polynomial 45,[285, 260, 22, 49, 235],⟨areaIndex (1,2,5),true,(30247/250000)⟩⟩,
   .regular ⟨.polynomial 4,[286, 25, 283, 273, 235],⟨areaIndex (1,2,4),true,(71533/500000)⟩⟩, .regular ⟨.polynomial 5,[1, 263, 274, 264, 28],⟨areaIndex (1,2,3),true,(122097/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[285, 253, 281, 48, 13],⟨areaIndex (0,3,4),true,(132499/1000000)⟩⟩, .regular ⟨.polynomial 7,[2, 33, 271, 264, 234],⟨areaIndex (2,4,7),true,(1964/15625)⟩⟩,
   .regular ⟨.polynomial 59,[265, 254, 29, 257, 30],⟨areaIndex (2,3,4),true,(64039/500000)⟩⟩, .regular ⟨.polynomial 60,[13, 245, 12, 250, 31],⟨areaIndex (0,5,8),true,(99417/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[15, 246, 12, 251, 32],⟨areaIndex (1,5,8),true,(86301/500000)⟩⟩, .regular ⟨.polynomial 47,[268, 247, 10, 252, 33],⟨areaIndex (2,5,8),true,(166981/1000000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(166981/1000000)⟩, ⟨areaIndex (1,5,8),true,(86301/500000)⟩, ⟨areaIndex (0,5,8),true,(99417/1000000)⟩,
   ⟨areaIndex (2,3,4),true,(64039/500000)⟩, ⟨areaIndex (2,4,7),true,(1964/15625)⟩, ⟨areaIndex (0,3,4),true,(132499/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(122097/1000000)⟩, ⟨areaIndex (1,2,4),true,(71533/500000)⟩, ⟨areaIndex (1,2,5),true,(30247/250000)⟩,
   ⟨areaIndex (3,5,9),true,(98781/250000)⟩, ⟨areaIndex (2,8,9),true,(161247/500000)⟩, ⟨areaIndex (2,5,9),true,(195007/500000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 14,[9, 7, 11, 280, 270, 17, 192],⟨areaIndex (1,4,9),true,(99433/500000)⟩⟩, .regular ⟨.polynomial 15,[251, 8, 265, 18, 1, 277, 21],⟨areaIndex (2,5,7),true,(8133/50000)⟩⟩,
   .regular ⟨.polynomial 48,[39, 32, 13, 278, 35, 25, 38],⟨areaIndex (1,7,9),true,(14827/125000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 29, 34, 292, 272, 195],⟨areaIndex (0,4,7),true,(127583/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[13, 16, 15, 263, 274, 257, 196],⟨areaIndex (4,8,9),true,(198699/1000000)⟩⟩, .regular ⟨.polynomial 50,[34, 253, 269, 14, 18, 254, 40],⟨areaIndex (3,7,8),true,(74871/500000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 254, 270, 43, 18, 255, 41],⟨areaIndex (4,7,8),true,(126947/1000000)⟩⟩, .regular ⟨.polynomial 20,[14, 257, 24, 271, 15, 0, 43],⟨areaIndex (1,7,8),true,(27091/250000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 257, 269, 35, 277, 33, 200],⟨areaIndex (4,7,9),true,(66601/500000)⟩⟩, .regular ⟨.polynomial 61,[296, 11, 262],⟨areaIndex (0,4,5),true,(285417/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[14, 274, 3],⟨areaIndex (2,4,8),true,(345643/1000000)⟩⟩, .regular ⟨.polynomial 27,[9, 38, 260],⟨areaIndex (2,5,9),true,(196077/500000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(196077/500000)⟩, ⟨areaIndex (2,4,8),true,(345643/1000000)⟩, ⟨areaIndex (0,4,5),true,(285417/1000000)⟩,
   ⟨areaIndex (4,7,9),true,(66601/500000)⟩, ⟨areaIndex (1,7,8),true,(27091/250000)⟩, ⟨areaIndex (4,7,8),true,(126947/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(74871/500000)⟩, ⟨areaIndex (4,8,9),true,(198699/1000000)⟩, ⟨areaIndex (0,4,7),true,(127583/1000000)⟩,
   ⟨areaIndex (1,7,9),true,(14827/125000)⟩, ⟨areaIndex (2,5,7),true,(8133/50000)⟩, ⟨areaIndex (1,4,9),true,(99433/500000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 30,[265, 5, 262],⟨areaIndex (4,5,7),true,(312947/1000000)⟩⟩, .regular ⟨.polynomial 53,[266, 8, 261],⟨areaIndex (4,5,9),true,(384699/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[47],⟨areaIndex (2,4,5),false,(866131/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(615301/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(303923/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [27, 36] ⟨areaIndex (2,4,9),true,(137737/1000000)⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(122097/1000000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(285417/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[261, 11, 304, 16, 314, 27, 301],⟨areaIndex (1,2,7),true,(49203/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[260, 8, 44, 297, 27, 24, 292],⟨areaIndex (2,3,7),true,(92103/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[261, 9, 45, 298, 29, 291],⟨areaIndex (2,4,7),true,(126173/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[43, 16, 15, 299, 304, 5, 33],⟨areaIndex (2,7,9),true,(17257/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(17257/125000)⟩, ⟨areaIndex (2,4,7),true,(126173/1000000)⟩, ⟨areaIndex (2,3,7),true,(92103/500000)⟩,
   ⟨areaIndex (1,2,7),true,(49203/500000)⟩, ⟨areaIndex (0,2,5),true,(285417/1000000)⟩, ⟨areaIndex (1,2,5),true,(122097/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(137737/1000000)⟩, ⟨areaIndex (4,5,9),false,(303923/500000)⟩, ⟨areaIndex (2,5,9),false,(615301/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(866131/1000000)⟩, ⟨areaIndex (4,5,9),true,(384699/1000000)⟩, ⟨areaIndex (4,5,7),true,(312947/1000000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 7,3,9, true⟩,[9, 11, 22, 1, 294, 282, 33],⟨areaIndex (3,7,9),true,(137011/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[10, 278, 25, 14, 295, 283, 34],⟨areaIndex (3,8,9),true,(213567/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[45, 19, 290, 3, 7, 43, 27],⟨areaIndex (1,5,7),true,(225729/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[45, 274, 3, 291, 7, 29, 42],⟨areaIndex (0,5,7),true,(94307/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,3,4, false⟩,[46, 275, 4, 292, 31, 287, 286],⟨areaIndex (3,4,7),true,(12481/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[12, 277, 24, 282, 19, 44],⟨areaIndex (0,5,8),true,(627/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[13, 278, 25, 283, 269, 29],⟨areaIndex (1,4,8),false,(57873/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[14, 279, 26, 284, 16, 13],⟨areaIndex (2,4,8),false,(580023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[15, 280, 27, 285, 263, 16],⟨areaIndex (2,8,9),false,(471479/1000000)⟩⟩, .regular ⟨.polynomial 36,[25, 283],⟨areaIndex (1,4,5),true,(354107/500000)⟩⟩,
   .regular ⟨.polynomial 57,[321, 4, 287],⟨areaIndex (0,4,5),true,(3579/12500)⟩⟩, .regular ⟨.polynomial 37,[7, 319, 284],⟨areaIndex (0,5,9),true,(187307/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(187307/500000)⟩, ⟨areaIndex (0,4,5),true,(3579/12500)⟩, ⟨areaIndex (1,4,5),true,(354107/500000)⟩,
   ⟨areaIndex (2,8,9),false,(471479/1000000)⟩, ⟨areaIndex (2,4,8),false,(580023/1000000)⟩, ⟨areaIndex (1,4,8),false,(57873/100000)⟩,
   ⟨areaIndex (0,5,8),true,(627/6250)⟩, ⟨areaIndex (3,4,7),true,(12481/125000)⟩, ⟨areaIndex (0,5,7),true,(94307/500000)⟩,
   ⟨areaIndex (1,5,7),true,(225729/1000000)⟩, ⟨areaIndex (3,8,9),true,(213567/1000000)⟩, ⟨areaIndex (3,7,9),true,(137011/1000000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 38,[9, 33, 285],⟨areaIndex (1,5,9),true,(87469/200000)⟩⟩, .regular ⟨.polynomial 39,[15, 301, 31],⟨areaIndex (2,3,8),true,(106737/250000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 302, 31],⟨areaIndex (2,4,8),true,(8653/25000)⟩⟩, .regular ⟨.polynomial 41,[37, 15, 288],⟨areaIndex (2,5,9),true,(98429/250000)⟩⟩,
   .regular ⟨.polynomial 42,[304, 16, 287],⟨areaIndex (2,8,9),true,(40507/125000)⟩⟩, .regular ⟨.polynomial 43,[297, 15, 289],⟨areaIndex (3,5,9),true,(399567/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[336, 24, 333, 323, 285],⟨areaIndex (1,2,4),true,(71861/500000)⟩⟩, .regular ⟨.polynomial 5,[24, 313, 324, 314, 27],⟨areaIndex (1,2,3),true,(123349/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[335, 303, 331, 47, 12],⟨areaIndex (0,3,4),true,(67141/500000)⟩⟩, .regular ⟨.polynomial 7,[2, 32, 321, 314, 284],⟨areaIndex (2,4,7),true,(126407/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[315, 304, 28, 307, 29],⟨areaIndex (2,3,4),true,(129613/1000000)⟩⟩, .regular ⟨.polynomial 60,[12, 295, 11, 300, 30],⟨areaIndex (0,5,8),true,(50561/500000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (0,5,8),true,(50561/500000)⟩, ⟨areaIndex (2,3,4),true,(129613/1000000)⟩, ⟨areaIndex (2,4,7),true,(126407/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(67141/500000)⟩, ⟨areaIndex (1,2,3),true,(123349/1000000)⟩, ⟨areaIndex (1,2,4),true,(71861/500000)⟩,
   ⟨areaIndex (3,5,9),true,(399567/1000000)⟩, ⟨areaIndex (2,8,9),true,(40507/125000)⟩, ⟨areaIndex (2,5,9),true,(98429/250000)⟩,
   ⟨areaIndex (2,4,8),true,(8653/25000)⟩, ⟨areaIndex (2,3,8),true,(106737/250000)⟩, ⟨areaIndex (1,5,9),true,(87469/200000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 46,[14, 296, 11, 301, 31],⟨areaIndex (1,5,8),true,(175269/1000000)⟩⟩, .regular ⟨.polynomial 47,[318, 297, 9, 302, 32],⟨areaIndex (2,5,8),true,(84389/500000)⟩⟩,
   .regular ⟨.polynomial 14,[8, 7, 10, 330, 320, 16, 242],⟨areaIndex (1,4,9),true,(200623/1000000)⟩⟩, .regular ⟨.polynomial 15,[301, 8, 315, 17, 1, 327, 20],⟨areaIndex (2,5,7),true,(6561/40000)⟩⟩,
   .regular ⟨.polynomial 48,[38, 31, 12, 328, 34, 25, 37],⟨areaIndex (1,7,9),true,(121879/1000000)⟩⟩, .regular ⟨.polynomial 16,[8, 1, 24, 33, 342, 322, 245],⟨areaIndex (0,4,7),true,(25689/200000)⟩⟩,
   .regular ⟨.polynomial 49,[12, 15, 14, 313, 324, 307, 246],⟨areaIndex (4,8,9),true,(12649/62500)⟩⟩, .regular ⟨.polynomial 50,[33, 303, 319, 13, 17, 304, 39],⟨areaIndex (3,7,8),true,(30553/200000)⟩⟩,
   .regular ⟨.polynomial 19,[10, 304, 320, 42, 17, 305, 40],⟨areaIndex (4,7,8),true,(25913/200000)⟩⟩, .regular ⟨.polynomial 20,[14, 307, 23, 321, 38, 0, 42],⟨areaIndex (1,7,8),true,(5487/50000)⟩⟩,
   .regular ⟨.polynomial 51,[11, 307, 319, 34, 327, 33, 250],⟨areaIndex (4,7,9),true,(134609/1000000)⟩⟩, .regular ⟨.polynomial 61,[346, 11, 312],⟨areaIndex (0,4,5),true,(143561/500000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,4,5),true,(143561/500000)⟩, ⟨areaIndex (4,7,9),true,(134609/1000000)⟩, ⟨areaIndex (1,7,8),true,(5487/50000)⟩,
   ⟨areaIndex (4,7,8),true,(25913/200000)⟩, ⟨areaIndex (3,7,8),true,(30553/200000)⟩, ⟨areaIndex (4,8,9),true,(12649/62500)⟩,
   ⟨areaIndex (0,4,7),true,(25689/200000)⟩, ⟨areaIndex (1,7,9),true,(121879/1000000)⟩, ⟨areaIndex (2,5,7),true,(6561/40000)⟩,
   ⟨areaIndex (1,4,9),true,(200623/1000000)⟩, ⟨areaIndex (2,5,8),true,(84389/500000)⟩, ⟨areaIndex (1,5,8),true,(175269/1000000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 26,[14, 324, 3],⟨areaIndex (2,4,8),true,(87243/250000)⟩⟩, .regular ⟨.polynomial 27,[9, 37, 310],⟨areaIndex (2,5,9),true,(395081/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[315, 5, 312],⟨areaIndex (4,5,7),true,(63113/200000)⟩⟩, .regular ⟨.polynomial 53,[316, 8, 311],⟨areaIndex (4,5,9),true,(12137/31250)⟩⟩,
   .regular ⟨.polynomial 56,[46],⟨areaIndex (2,4,5),false,(862263/1000000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(19113/31250)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(604919/1000000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [26, 35] ⟨areaIndex (2,4,9),true,(140321/1000000)⟩,
   .regular ⟨.polynomial 33,[24],⟨areaIndex (1,2,5),true,(123349/1000000)⟩⟩, .regular ⟨.polynomial 34,[9],⟨areaIndex (0,2,5),true,(143561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,9,4), 7,1,2, false⟩,[311, 11, 354, 16, 364, 27, 351],⟨areaIndex (1,2,7),true,(98477/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[310, 8, 44, 347, 27, 24, 342],⟨areaIndex (2,3,7),true,(92711/500000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(92711/500000)⟩, ⟨areaIndex (1,2,7),true,(98477/1000000)⟩, ⟨areaIndex (0,2,5),true,(143561/500000)⟩,
   ⟨areaIndex (1,2,5),true,(123349/1000000)⟩, ⟨areaIndex (2,4,9),true,(140321/1000000)⟩, ⟨areaIndex (4,5,9),false,(604919/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(19113/31250)⟩, ⟨areaIndex (2,4,5),false,(862263/1000000)⟩, ⟨areaIndex (4,5,9),true,(12137/31250)⟩,
   ⟨areaIndex (4,5,7),true,(63113/200000)⟩, ⟨areaIndex (2,5,9),true,(395081/1000000)⟩, ⟨areaIndex (2,4,8),true,(87243/250000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[311, 9, 45, 348, 29, 341],⟨areaIndex (2,4,7),true,(25367/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[42, 16, 15, 349, 354, 5, 32],⟨areaIndex (2,7,9),true,(139103/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[9, 327, 24, 13, 344, 332, 32],⟨areaIndex (3,8,9),true,(13567/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[43, 18, 339, 2, 6, 41, 26],⟨areaIndex (1,5,7),true,(114239/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[43, 323, 2, 340, 6, 28, 40],⟨areaIndex (0,5,7),true,(191757/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[10, 325, 22, 330, 17, 41],⟨areaIndex (0,5,8),true,(20347/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[11, 326, 23, 331, 317, 27],⟨areaIndex (1,4,8),false,(577013/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[12, 327, 24, 332, 14, 11],⟨areaIndex (2,4,8),false,(575563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 328, 25, 333, 311, 14],⟨areaIndex (2,8,9),false,(468231/1000000)⟩⟩, .regular ⟨.polynomial 36,[23, 331],⟨areaIndex (1,4,5),true,(70959/100000)⟩⟩,
   .regular ⟨.polynomial 57,[369, 4, 335],⟨areaIndex (0,4,5),true,(57547/200000)⟩⟩, .regular ⟨.polynomial 37,[6, 367, 332],⟨areaIndex (0,5,9),true,(377757/1000000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (0,5,9),true,(377757/1000000)⟩, ⟨areaIndex (0,4,5),true,(57547/200000)⟩, ⟨areaIndex (1,4,5),true,(70959/100000)⟩,
   ⟨areaIndex (2,8,9),false,(468231/1000000)⟩, ⟨areaIndex (2,4,8),false,(575563/1000000)⟩, ⟨areaIndex (1,4,8),false,(577013/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(20347/200000)⟩, ⟨areaIndex (0,5,7),true,(191757/1000000)⟩, ⟨areaIndex (1,5,7),true,(114239/500000)⟩,
   ⟨areaIndex (3,8,9),true,(13567/62500)⟩, ⟨areaIndex (2,7,9),true,(139103/1000000)⟩, ⟨areaIndex (2,4,7),true,(25367/200000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 38,[8, 31, 333],⟨areaIndex (1,5,9),true,(443357/1000000)⟩⟩, .regular ⟨.polynomial 39,[13, 349, 29],⟨areaIndex (2,3,8),true,(431187/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[13, 350, 29],⟨areaIndex (2,4,8),true,(1747/5000)⟩⟩, .regular ⟨.polynomial 41,[35, 13, 336],⟨areaIndex (2,5,9),true,(12379/31250)⟩⟩,
   .regular ⟨.polynomial 42,[352, 14, 335],⟨areaIndex (2,8,9),true,(325103/1000000)⟩⟩, .regular ⟨.polynomial 43,[345, 14, 337],⟨areaIndex (3,5,9),true,(6298/15625)⟩⟩,
   .regular ⟨.polynomial 4,[384, 22, 381, 371, 333],⟨areaIndex (1,2,4),true,(144161/1000000)⟩⟩, .regular ⟨.polynomial 5,[22, 361, 372, 362, 25],⟨areaIndex (1,2,3),true,(62141/500000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 29, 368, 361, 331],⟨areaIndex (2,4,7),true,(126993/1000000)⟩⟩, .regular ⟨.polynomial 59,[362, 351, 25, 354, 26],⟨areaIndex (2,3,4),true,(65319/500000)⟩⟩,
   .regular ⟨.polynomial 60,[11, 342, 10, 347, 27],⟨areaIndex (0,5,8),true,(12789/125000)⟩⟩, .regular ⟨.polynomial 46,[13, 343, 10, 348, 28],⟨areaIndex (1,5,8),true,(177253/1000000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(177253/1000000)⟩, ⟨areaIndex (0,5,8),true,(12789/125000)⟩, ⟨areaIndex (2,3,4),true,(65319/500000)⟩,
   ⟨areaIndex (2,4,7),true,(126993/1000000)⟩, ⟨areaIndex (1,2,3),true,(62141/500000)⟩, ⟨areaIndex (1,2,4),true,(144161/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(6298/15625)⟩, ⟨areaIndex (2,8,9),true,(325103/1000000)⟩, ⟨areaIndex (2,5,9),true,(12379/31250)⟩,
   ⟨areaIndex (2,4,8),true,(1747/5000)⟩, ⟨areaIndex (2,3,8),true,(431187/1000000)⟩, ⟨areaIndex (1,5,9),true,(443357/1000000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[365, 344, 8, 349, 29],⟨areaIndex (2,5,8),true,(84983/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 9, 377, 367, 15, 289],⟨areaIndex (1,4,9),true,(201911/1000000)⟩⟩,
   .regular ⟨.polynomial 15,[348, 7, 362, 16, 1, 374, 19],⟨areaIndex (2,5,7),true,(164997/1000000)⟩⟩, .regular ⟨.polynomial 48,[35, 28, 11, 375, 31, 23, 34],⟨areaIndex (1,7,9),true,(62131/500000)⟩⟩,
   .regular ⟨.polynomial 49,[10, 13, 12, 359, 370, 353, 292],⟨areaIndex (4,8,9),true,(102713/500000)⟩⟩, .regular ⟨.polynomial 50,[29, 349, 365, 11, 15, 350, 35],⟨areaIndex (3,7,8),true,(19381/125000)⟩⟩,
   .regular ⟨.polynomial 19,[9, 350, 366, 38, 15, 351, 36],⟨areaIndex (4,7,8),true,(65747/500000)⟩⟩, .regular ⟨.polynomial 20,[12, 353, 21, 367, 34, 0, 38],⟨areaIndex (1,7,8),true,(27723/250000)⟩⟩,
   .regular ⟨.polynomial 61,[391, 9, 357],⟨areaIndex (0,4,5),true,(36039/125000)⟩⟩, .regular ⟨.polynomial 62,[19, 8, 361],⟨areaIndex (2,3,5),true,(694153/1000000)⟩⟩,
   .regular ⟨.polynomial 25,[34, 370, 4],⟨areaIndex (2,3,8),true,(43347/100000)⟩⟩, .regular ⟨.polynomial 26,[14, 371, 4],⟨areaIndex (2,4,8),true,(351487/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(351487/1000000)⟩, ⟨areaIndex (2,3,8),true,(43347/100000)⟩, ⟨areaIndex (2,3,5),true,(694153/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(36039/125000)⟩, ⟨areaIndex (1,7,8),true,(27723/250000)⟩, ⟨areaIndex (4,7,8),true,(65747/500000)⟩,
   ⟨areaIndex (3,7,8),true,(19381/125000)⟩, ⟨areaIndex (4,8,9),true,(102713/500000)⟩, ⟨areaIndex (1,7,9),true,(62131/500000)⟩,
   ⟨areaIndex (2,5,7),true,(164997/1000000)⟩, ⟨areaIndex (1,4,9),true,(201911/1000000)⟩, ⟨areaIndex (2,5,8),true,(84983/500000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 27,[9, 34, 357],⟨areaIndex (2,5,9),true,(3971/10000)⟩⟩, .regular ⟨.polynomial 30,[362, 6, 359],⟨areaIndex (4,5,7),true,(158747/500000)⟩⟩,
   .regular ⟨.polynomial 53,[363, 9, 358],⟨areaIndex (4,5,9),true,(195713/500000)⟩⟩, .regular ⟨.polynomial 56,[43],⟨areaIndex (2,4,5),false,(859679/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(304287/500000)⟩⟩, .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(6029/10000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [25, 34] ⟨areaIndex (2,4,9),true,(8887/62500)⟩, .regular ⟨.polynomial 33,[23],⟨areaIndex (1,2,5),true,(62141/500000)⟩⟩,
   .regular ⟨.polynomial 34,[11],⟨areaIndex (0,2,5),true,(36039/125000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[356, 7, 41, 393, 25, 23, 11],⟨areaIndex (2,3,7),true,(46579/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[357, 8, 42, 394, 27, 387],⟨areaIndex (2,4,7),true,(12731/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[40, 16, 15, 395, 400, 4, 30],⟨areaIndex (2,7,9),true,(139863/1000000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(139863/1000000)⟩, ⟨areaIndex (2,4,7),true,(12731/100000)⟩, ⟨areaIndex (2,3,7),true,(46579/250000)⟩,
   ⟨areaIndex (0,2,5),true,(36039/125000)⟩, ⟨areaIndex (1,2,5),true,(62141/500000)⟩, ⟨areaIndex (2,4,9),true,(8887/62500)⟩,
   ⟨areaIndex (4,5,9),false,(6029/10000)⟩, ⟨areaIndex (2,5,9),false,(304287/500000)⟩, ⟨areaIndex (2,4,5),false,(859679/1000000)⟩,
   ⟨areaIndex (4,5,9),true,(195713/500000)⟩, ⟨areaIndex (4,5,7),true,(158747/500000)⟩, ⟨areaIndex (2,5,9),true,(3971/10000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 373, 23, 12, 390, 378, 30],⟨areaIndex (3,8,9),true,(8791/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[41, 18, 385, 2, 5, 39, 25],⟨areaIndex (1,5,7),true,(230573/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[41, 369, 2, 386, 5, 27, 38],⟨areaIndex (0,5,7),true,(48491/250000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 371, 22, 376, 18, 39],⟨areaIndex (0,5,8),true,(12843/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[10, 372, 23, 377, 363, 26],⟨areaIndex (1,4,8),false,(575807/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 373, 24, 378, 13, 10],⟨areaIndex (2,4,8),false,(572527/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 374, 25, 379, 395, 17],⟨areaIndex (2,5,8),true,(34137/200000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 375, 26, 380, 358, 14],⟨areaIndex (2,8,9),false,(29103/62500)⟩⟩,
   .regular ⟨.polynomial 36,[24, 378],⟨areaIndex (1,4,5),true,(355371/500000)⟩⟩, .regular ⟨.polynomial 57,[416, 5, 382],⟨areaIndex (0,4,5),true,(36093/125000)⟩⟩,
   .regular ⟨.polynomial 37,[7, 414, 379],⟨areaIndex (0,5,9),true,(94991/250000)⟩⟩, .regular ⟨.polynomial 38,[9, 31, 380],⟨areaIndex (1,5,9),true,(89567/200000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,5,9),true,(89567/200000)⟩, ⟨areaIndex (0,5,9),true,(94991/250000)⟩, ⟨areaIndex (0,4,5),true,(36093/125000)⟩,
   ⟨areaIndex (1,4,5),true,(355371/500000)⟩, ⟨areaIndex (2,8,9),false,(29103/62500)⟩, ⟨areaIndex (2,5,8),true,(34137/200000)⟩,
   ⟨areaIndex (2,4,8),false,(572527/1000000)⟩, ⟨areaIndex (1,4,8),false,(575807/1000000)⟩, ⟨areaIndex (0,5,8),true,(12843/125000)⟩,
   ⟨areaIndex (0,5,7),true,(48491/250000)⟩, ⟨areaIndex (1,5,7),true,(230573/1000000)⟩, ⟨areaIndex (3,8,9),true,(8791/40000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 63,[25, 5, 388],⟨areaIndex (2,3,5),true,(139431/200000)⟩⟩, .regular ⟨.polynomial 39,[15, 397, 31],⟨areaIndex (2,3,8),true,(108591/250000)⟩⟩,
   .regular ⟨.polynomial 40,[15, 398, 31],⟨areaIndex (2,4,8),true,(87951/250000)⟩⟩, .regular ⟨.polynomial 41,[36, 15, 384],⟨areaIndex (2,5,9),true,(19893/50000)⟩⟩,
   .regular ⟨.polynomial 42,[400, 16, 383],⟨areaIndex (2,8,9),true,(325863/1000000)⟩⟩, .regular ⟨.polynomial 43,[393, 16, 385],⟨areaIndex (3,5,9),true,(16231/40000)⟩⟩,
   .regular ⟨.polynomial 4,[432, 23, 429, 419, 381],⟨areaIndex (1,2,4),true,(72239/500000)⟩⟩, .regular ⟨.polynomial 5,[23, 409, 420, 6, 26],⟨areaIndex (1,2,3),true,(15691/125000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 30, 416, 409, 379],⟨areaIndex (2,4,7),true,(5097/40000)⟩⟩, .regular ⟨.polynomial 59,[410, 399, 26, 402, 27],⟨areaIndex (2,3,4),true,(32841/250000)⟩⟩,
   .regular ⟨.polynomial 60,[12, 390, 11, 395, 28],⟨areaIndex (0,5,8),true,(103151/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 391, 11, 396, 29],⟨areaIndex (1,5,8),true,(35743/200000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,5,8),true,(35743/200000)⟩, ⟨areaIndex (0,5,8),true,(103151/1000000)⟩, ⟨areaIndex (2,3,4),true,(32841/250000)⟩,
   ⟨areaIndex (2,4,7),true,(5097/40000)⟩, ⟨areaIndex (1,2,3),true,(15691/125000)⟩, ⟨areaIndex (1,2,4),true,(72239/500000)⟩,
   ⟨areaIndex (3,5,9),true,(16231/40000)⟩, ⟨areaIndex (2,8,9),true,(325863/1000000)⟩, ⟨areaIndex (2,5,9),true,(19893/50000)⟩,
   ⟨areaIndex (2,4,8),true,(87951/250000)⟩, ⟨areaIndex (2,3,8),true,(108591/250000)⟩, ⟨areaIndex (2,3,5),true,(139431/200000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 47,[413, 392, 8, 397, 30],⟨areaIndex (2,5,8),true,(85401/500000)⟩⟩, .regular ⟨.polynomial 14,[7, 6, 9, 425, 415, 16, 337],⟨areaIndex (1,4,9),true,(40577/200000)⟩⟩,
   .regular ⟨.polynomial 15,[396, 7, 410, 17, 1, 422, 21],⟨areaIndex (2,5,7),true,(33143/200000)⟩⟩, .regular ⟨.polynomial 49,[9, 12, 11, 406, 417, 400, 339],⟨areaIndex (4,8,9),true,(207721/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[30, 396, 412, 10, 14, 397, 35],⟨areaIndex (3,7,8),true,(156859/1000000)⟩⟩, .regular ⟨.polynomial 19,[8, 397, 413, 38, 14, 398, 36],⟨areaIndex (4,7,8),true,(2661/20000)⟩⟩,
   .regular ⟨.polynomial 20,[11, 400, 21, 414, 34, 0, 38],⟨areaIndex (1,7,8),true,(13969/125000)⟩⟩, .regular ⟨.polynomial 61,[438, 8, 404],⟨areaIndex (0,4,5),true,(289151/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[18, 7, 408],⟨areaIndex (2,3,5),true,(349083/500000)⟩⟩, .regular ⟨.polynomial 25,[35, 417, 4],⟨areaIndex (2,3,8),true,(17447/40000)⟩⟩,
   .regular ⟨.polynomial 26,[13, 418, 4],⟨areaIndex (2,4,8),true,(14139/40000)⟩⟩, .regular ⟨.polynomial 27,[8, 35, 404],⟨areaIndex (2,5,9),true,(199289/500000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(199289/500000)⟩, ⟨areaIndex (2,4,8),true,(14139/40000)⟩, ⟨areaIndex (2,3,8),true,(17447/40000)⟩,
   ⟨areaIndex (2,3,5),true,(349083/500000)⟩, ⟨areaIndex (0,4,5),true,(289151/1000000)⟩, ⟨areaIndex (1,7,8),true,(13969/125000)⟩,
   ⟨areaIndex (4,7,8),true,(2661/20000)⟩, ⟨areaIndex (3,7,8),true,(156859/1000000)⟩, ⟨areaIndex (4,8,9),true,(207721/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(33143/200000)⟩, ⟨areaIndex (1,4,9),true,(40577/200000)⟩, ⟨areaIndex (2,5,8),true,(85401/500000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 30,[409, 6, 406],⟨areaIndex (4,5,7),true,(6381/20000)⟩⟩, .regular ⟨.polynomial 53,[410, 9, 405],⟨areaIndex (4,5,9),true,(393721/1000000)⟩⟩,
   .regular ⟨.polynomial 56,[43],⟨areaIndex (2,4,5),false,(53613/62500)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(606279/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(300711/500000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [24, 35] ⟨areaIndex (2,4,9),true,(35873/250000)⟩,
   .regular ⟨.polynomial 33,[22],⟨areaIndex (1,2,5),true,(15691/125000)⟩⟩, .regular ⟨.polynomial 34,[11],⟨areaIndex (0,2,5),true,(289151/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[403, 7, 42, 440, 24, 22, 11],⟨areaIndex (2,3,7),true,(93867/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[404, 8, 43, 441, 26, 434],⟨areaIndex (2,4,7),true,(127681/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[41, 16, 15, 442, 447, 4, 29],⟨areaIndex (2,7,9),true,(140409/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 420, 22, 12, 437, 425, 29],⟨areaIndex (3,8,9),true,(55471/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (3,8,9),true,(55471/250000)⟩, ⟨areaIndex (2,7,9),true,(140409/1000000)⟩, ⟨areaIndex (2,4,7),true,(127681/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(93867/500000)⟩, ⟨areaIndex (0,2,5),true,(289151/1000000)⟩, ⟨areaIndex (1,2,5),true,(15691/125000)⟩,
   ⟨areaIndex (2,4,9),true,(35873/250000)⟩, ⟨areaIndex (4,5,9),false,(300711/500000)⟩, ⟨areaIndex (2,5,9),false,(606279/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(53613/62500)⟩, ⟨areaIndex (4,5,9),true,(393721/1000000)⟩, ⟨areaIndex (4,5,7),true,(6381/20000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,4,8), 7,1,5, true⟩,[42, 18, 432, 2, 5, 39, 24],⟨areaIndex (1,5,7),true,(4649/20000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[41, 416, 2, 433, 5, 26, 38],⟨areaIndex (0,5,7),true,(3056/15625)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[9, 418, 22, 423, 18, 39],⟨areaIndex (0,5,8),true,(103467/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[10, 419, 23, 424, 410, 25],⟨areaIndex (1,4,8),false,(287457/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[11, 420, 24, 425, 13, 10],⟨areaIndex (2,4,8),false,(71291/125000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,5, true⟩,[12, 421, 25, 426, 442, 17],⟨areaIndex (2,5,8),true,(171333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[13, 422, 26, 427, 405, 14],⟨areaIndex (2,8,9),false,(463711/1000000)⟩⟩, .regular ⟨.polynomial 36,[24, 425],⟨areaIndex (1,4,5),true,(355801/500000)⟩⟩,
   .regular ⟨.polynomial 57,[463, 5, 429],⟨areaIndex (0,4,5),true,(289467/1000000)⟩⟩, .regular ⟨.polynomial 37,[7, 461, 426],⟨areaIndex (0,5,9),true,(23849/62500)⟩⟩,
   .regular ⟨.polynomial 63,[24, 4, 434],⟨areaIndex (2,3,5),true,(175127/250000)⟩⟩, .regular ⟨.polynomial 39,[14, 443, 30],⟨areaIndex (2,3,8),true,(437593/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(437593/1000000)⟩, ⟨areaIndex (2,3,5),true,(175127/250000)⟩, ⟨areaIndex (0,5,9),true,(23849/62500)⟩,
   ⟨areaIndex (0,4,5),true,(289467/1000000)⟩, ⟨areaIndex (1,4,5),true,(355801/500000)⟩, ⟨areaIndex (2,8,9),false,(463711/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(171333/1000000)⟩, ⟨areaIndex (2,4,8),false,(71291/125000)⟩, ⟨areaIndex (1,4,8),false,(287457/500000)⟩,
   ⟨areaIndex (0,5,8),true,(103467/1000000)⟩, ⟨areaIndex (0,5,7),true,(3056/15625)⟩, ⟨areaIndex (1,5,7),true,(4649/20000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 40,[14, 444, 30],⟨areaIndex (2,4,8),true,(353731/1000000)⟩⟩, .regular ⟨.polynomial 41,[34, 14, 430],⟨areaIndex (2,5,9),true,(99781/250000)⟩⟩,
   .regular ⟨.polynomial 42,[446, 15, 429],⟨areaIndex (2,8,9),true,(326409/1000000)⟩⟩, .regular ⟨.polynomial 43,[439, 15, 431],⟨areaIndex (3,5,9),true,(101971/250000)⟩⟩,
   .regular ⟨.polynomial 4,[478, 22, 475, 465, 427],⟨areaIndex (1,2,4),true,(144699/1000000)⟩⟩, .regular ⟨.polynomial 5,[22, 455, 466, 6, 25],⟨areaIndex (1,2,3),true,(126709/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[1, 29, 462, 455, 425],⟨areaIndex (2,4,7),true,(127761/1000000)⟩⟩, .regular ⟨.polynomial 59,[456, 445, 25, 448, 26],⟨areaIndex (2,3,4),true,(8243/62500)⟩⟩,
   .regular ⟨.polynomial 60,[11, 436, 10, 441, 27],⟨areaIndex (0,5,8),true,(51883/500000)⟩⟩, .regular ⟨.polynomial 47,[458, 437, 7, 442, 28],⟨areaIndex (2,5,8),true,(171417/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[6, 5, 8, 470, 460, 14, 382],⟨areaIndex (1,4,9),true,(203617/1000000)⟩⟩, .regular ⟨.polynomial 15,[441, 6, 455, 15, 1, 467, 19],⟨areaIndex (2,5,7),true,(166247/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(166247/1000000)⟩, ⟨areaIndex (1,4,9),true,(203617/1000000)⟩, ⟨areaIndex (2,5,8),true,(171417/1000000)⟩,
   ⟨areaIndex (0,5,8),true,(51883/500000)⟩, ⟨areaIndex (2,3,4),true,(8243/62500)⟩, ⟨areaIndex (2,4,7),true,(127761/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(126709/1000000)⟩, ⟨areaIndex (1,2,4),true,(144699/1000000)⟩, ⟨areaIndex (3,5,9),true,(101971/250000)⟩,
   ⟨areaIndex (2,8,9),true,(326409/1000000)⟩, ⟨areaIndex (2,5,9),true,(99781/250000)⟩, ⟨areaIndex (2,4,8),true,(353731/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 49,[8, 11, 10, 451, 462, 445, 384],⟨areaIndex (4,8,9),true,(41907/200000)⟩⟩, .regular ⟨.polynomial 50,[28, 441, 457, 9, 13, 442, 33],⟨areaIndex (3,7,8),true,(158489/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[7, 442, 458, 36, 13, 443, 34],⟨areaIndex (4,7,8),true,(134253/1000000)⟩⟩, .regular ⟨.polynomial 20,[10, 445, 19, 459, 32, 0, 36],⟨areaIndex (1,7,8),true,(56241/500000)⟩⟩,
   .regular ⟨.polynomial 61,[483, 7, 449],⟨areaIndex (0,4,5),true,(144883/500000)⟩⟩, .regular ⟨.polynomial 62,[17, 7, 453],⟨areaIndex (2,3,5),true,(70201/100000)⟩⟩,
   .regular ⟨.polynomial 26,[11, 462, 3],⟨areaIndex (2,4,8),true,(177507/500000)⟩⟩, .regular ⟨.polynomial 27,[7, 32, 448],⟨areaIndex (2,5,9),true,(49957/125000)⟩⟩,
   .regular ⟨.polynomial 30,[453, 5, 450],⟨areaIndex (4,5,7),true,(320253/1000000)⟩⟩, .regular ⟨.polynomial 53,[454, 8, 449],⟨areaIndex (4,5,9),true,(79107/200000)⟩⟩,
   .regular ⟨.polynomial 56,[40],⟨areaIndex (2,4,5),false,(214127/250000)⟩⟩, .regular ⟨.polynomial 31,[1],⟨areaIndex (2,5,9),false,(120893/200000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(120893/200000)⟩, ⟨areaIndex (2,4,5),false,(214127/250000)⟩, ⟨areaIndex (4,5,9),true,(79107/200000)⟩,
   ⟨areaIndex (4,5,7),true,(320253/1000000)⟩, ⟨areaIndex (2,5,9),true,(49957/125000)⟩, ⟨areaIndex (2,4,8),true,(177507/500000)⟩,
   ⟨areaIndex (2,3,5),true,(70201/100000)⟩, ⟨areaIndex (0,4,5),true,(144883/500000)⟩, ⟨areaIndex (1,7,8),true,(56241/500000)⟩,
   ⟨areaIndex (4,7,8),true,(134253/1000000)⟩, ⟨areaIndex (3,7,8),true,(158489/1000000)⟩, ⟨areaIndex (4,8,9),true,(41907/200000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 31,[4],⟨areaIndex (4,5,9),false,(75043/125000)⟩⟩, .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [22, 32] ⟨areaIndex (2,4,9),true,(72217/500000)⟩,
   .regular ⟨.polynomial 33,[20],⟨areaIndex (1,2,5),true,(126709/1000000)⟩⟩, .regular ⟨.polynomial 34,[10],⟨areaIndex (0,2,5),true,(144883/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 7,2,3, false⟩,[447, 7, 39, 484, 22, 20, 10],⟨areaIndex (2,3,7),true,(37807/200000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 7,2,4, false⟩,[448, 8, 40, 485, 24, 478],⟨areaIndex (2,4,7),true,(127959/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[38, 15, 14, 486, 491, 4, 27],⟨areaIndex (2,7,9),true,(7041/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,3,9, true⟩,[8, 464, 21, 12, 481, 469, 27],⟨areaIndex (3,8,9),true,(55879/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,8), 7,0,5, true⟩,[37, 459, 1, 476, 4, 23, 34],⟨areaIndex (0,5,7),true,(196787/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,5, true⟩,[8, 461, 20, 466, 16, 35],⟨areaIndex (0,5,8),true,(103999/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,1,4, true⟩,[9, 462, 21, 467, 453, 23],⟨areaIndex (1,4,8),false,(574257/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[10, 463, 22, 468, 12, 9],⟨areaIndex (2,4,8),false,(568769/1000000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(568769/1000000)⟩, ⟨areaIndex (1,4,8),false,(574257/1000000)⟩, ⟨areaIndex (0,5,8),true,(103999/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(196787/1000000)⟩, ⟨areaIndex (3,8,9),true,(55879/250000)⟩, ⟨areaIndex (2,7,9),true,(7041/50000)⟩,
   ⟨areaIndex (2,4,7),true,(127959/1000000)⟩, ⟨areaIndex (2,3,7),true,(37807/200000)⟩, ⟨areaIndex (0,2,5),true,(144883/500000)⟩,
   ⟨areaIndex (1,2,5),true,(126709/1000000)⟩, ⟨areaIndex (2,4,9),true,(72217/500000)⟩, ⟨areaIndex (4,5,9),false,(75043/125000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,9), 8,2,9, true⟩,[11, 464, 23, 469, 447, 12],⟨areaIndex (2,8,9),false,(462203/1000000)⟩⟩, .regular ⟨.polynomial 36,[21, 467],⟨areaIndex (1,4,5),true,(178083/250000)⟩⟩,
   .regular ⟨.polynomial 57,[505, 4, 471],⟨areaIndex (0,4,5),true,(289999/1000000)⟩⟩, .regular ⟨.polynomial 37,[6, 503, 468],⟨areaIndex (0,5,9),true,(382787/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[11, 484, 26],⟨areaIndex (2,3,8),true,(110131/250000)⟩⟩, .regular ⟨.polynomial 40,[11, 485, 26],⟨areaIndex (2,4,8),true,(88803/250000)⟩⟩,
   .regular ⟨.polynomial 41,[30, 11, 471],⟨areaIndex (2,5,9),true,(400067/1000000)⟩⟩, .regular ⟨.polynomial 42,[487, 12, 470],⟨areaIndex (2,8,9),true,(16341/50000)⟩⟩,
   .regular ⟨.polynomial 43,[480, 12, 472],⟨areaIndex (3,5,9),true,(102379/250000)⟩⟩, .regular ⟨.polynomial 4,[519, 19, 516, 506, 468],⟨areaIndex (1,2,4),true,(72429/500000)⟩⟩,
   .regular ⟨.polynomial 7,[0, 25, 502, 495, 465],⟨areaIndex (2,4,7),true,(128017/1000000)⟩⟩, .regular ⟨.polynomial 47,[496, 475, 4, 480, 22],⟨areaIndex (2,5,8),true,(171871/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(171871/1000000)⟩, ⟨areaIndex (2,4,7),true,(128017/1000000)⟩, ⟨areaIndex (1,2,4),true,(72429/500000)⟩,
   ⟨areaIndex (3,5,9),true,(102379/250000)⟩, ⟨areaIndex (2,8,9),true,(16341/50000)⟩, ⟨areaIndex (2,5,9),true,(400067/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(88803/250000)⟩, ⟨areaIndex (2,3,8),true,(110131/250000)⟩, ⟨areaIndex (0,5,9),true,(382787/1000000)⟩,
   ⟨areaIndex (0,4,5),true,(289999/1000000)⟩, ⟨areaIndex (1,4,5),true,(178083/250000)⟩, ⟨areaIndex (2,8,9),false,(462203/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 15,[478, 2, 492, 10, 0, 504, 13],⟨areaIndex (2,5,7),true,(83327/500000)⟩⟩, .regular ⟨.polynomial 49,[4, 7, 6, 488, 499, 482, 421],⟨areaIndex (4,8,9),true,(210937/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[21, 478, 494, 5, 9, 479, 26],⟨areaIndex (3,7,8),true,(79933/500000)⟩⟩, .regular ⟨.polynomial 19,[4, 479, 495, 29, 9, 480, 27],⟨areaIndex (4,7,8),true,(67601/500000)⟩⟩,
   .regular ⟨.polynomial 64,[523, 482, 13, 496, 24, 0, 29],⟨areaIndex (0,7,8),true,(154257/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 483, 15, 497, 26, 1, 30],⟨areaIndex (1,7,8),true,(4523/40000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 518, 481],⟨areaIndex (0,8,9),true,(340257/1000000)⟩⟩, .regular ⟨.polynomial 24,[511, 1, 3],⟨areaIndex (1,4,8),true,(341277/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[15, 8, 492],⟨areaIndex (2,3,5),true,(141079/200000)⟩⟩, .regular ⟨.polynomial 25,[28, 501, 6],⟨areaIndex (2,3,8),true,(441901/1000000)⟩⟩,
   .regular ⟨.polynomial 27,[9, 27, 487],⟨areaIndex (2,5,9),true,(200237/500000)⟩⟩, .regular ⟨.polynomial 28,[495, 8, 489],⟨areaIndex (3,5,7),true,(172933/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (3,5,7),true,(172933/500000)⟩, ⟨areaIndex (2,5,9),true,(200237/500000)⟩, ⟨areaIndex (2,3,8),true,(441901/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(141079/200000)⟩, ⟨areaIndex (1,4,8),true,(341277/1000000)⟩, ⟨areaIndex (0,8,9),true,(340257/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(4523/40000)⟩, ⟨areaIndex (0,7,8),true,(154257/1000000)⟩, ⟨areaIndex (4,7,8),true,(67601/500000)⟩,
   ⟨areaIndex (3,7,8),true,(79933/500000)⟩, ⟨areaIndex (4,8,9),true,(210937/1000000)⟩, ⟨areaIndex (2,5,7),true,(83327/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.polynomial 56,[34],⟨areaIndex (2,4,5),false,(427783/500000)⟩⟩, .regular ⟨.polynomial 31,[2],⟨areaIndex (4,5,9),false,(299763/500000)⟩⟩,
   .support 54 ⟨areaIndex (2,8,9), areaIndex (2,4,8), areaIndex (2,4,9), (1023/1000)⟩ [18, 26] ⟨areaIndex (2,4,9),true,(72557/500000)⟩, .regular ⟨.polynomial 35,[6],⟨areaIndex (3,4,5),false,(58921/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,8), 7,2,9, false⟩,[29, 12, 10, 520, 525, 1, 20],⟨areaIndex (2,7,9),true,(17641/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,8), 7,2,4, true⟩,[28, 492, 0, 509, 29, 2],⟨areaIndex (2,4,7),false,(310687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,9), 8,2,4, true⟩,[4, 494, 16, 499, 5, 3],⟨areaIndex (2,4,8),false,(567621/1000000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (2,4,8),false,(567621/1000000)⟩, ⟨areaIndex (2,4,7),false,(310687/1000000)⟩, ⟨areaIndex (2,7,9),true,(17641/125000)⟩,
   ⟨areaIndex (3,4,5),false,(58921/200000)⟩, ⟨areaIndex (2,4,9),true,(72557/500000)⟩, ⟨areaIndex (4,5,9),false,(299763/500000)⟩,
   ⟨areaIndex (2,4,5),false,(427783/500000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(382787/1000000)⟩,
   ⟨areaIndex (0,8,9),true,(340257/1000000)⟩, ⟨areaIndex (1,4,5),true,(178083/250000)⟩, ⟨areaIndex (1,4,7),true,(93/1000)⟩,
   ⟨areaIndex (1,4,8),true,(341277/1000000)⟩, ⟨areaIndex (2,3,5),true,(141079/200000)⟩, ⟨areaIndex (2,3,8),true,(441901/1000000)⟩,
   ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,7),false,(310687/1000000)⟩, ⟨areaIndex (2,4,8),false,(567621/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(83327/500000)⟩, ⟨areaIndex (2,5,9),true,(200237/500000)⟩, ⟨areaIndex (3,4,5),false,(58921/200000)⟩,
   ⟨areaIndex (3,5,7),true,(172933/500000)⟩, ⟨areaIndex (3,5,8),true,(93/1000)⟩, ⟨areaIndex (3,5,9),true,(102379/250000)⟩,
   ⟨areaIndex (4,5,9),false,(299763/500000)⟩]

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
  have hb30 := replayFast_sound hs hx hr hb29 steps29_checked
  have hb31 := replayFast_sound hs hx hr hb30 steps30_checked
  have hb32 := replayFast_sound hs hx hr hb31 steps31_checked
  have hb33 := replayFast_sound hs hx hr hb32 steps32_checked
  have hb34 := replayFast_sound hs hx hr hb33 steps33_checked
  have hb35 := replayFast_sound hs hx hr hb34 steps34_checked
  have hb36 := replayFast_sound hs hx hr hb35 steps35_checked
  have hb37 := replayFast_sound hs hx hr hb36 steps36_checked
  have hb38 := replayFast_sound hs hx hr hb37 steps37_checked
  have hb39 := replayFast_sound hs hx hr hb38 steps38_checked
  have hb40 := replayFast_sound hs hx hr hb39 steps39_checked
  have hsub : exported.all (state39.contains) = true := by decide +kernel
  intro e he
  exact hb40 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmpppppmppmStage1
