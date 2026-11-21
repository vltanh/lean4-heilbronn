module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.FastAreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage CS_FH/rmmmmpppmp-0 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmpStage0

open IntervalCertificate Cover SignTrace AreaReplay FastAreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((7791/31250),(7689/10000)), ((61943/500000),(201211/500000)), ((431493/1000000),(440711/500000)), ((317079/500000),(907/1000)), ((47333/125000),(413441/500000)), ((317079/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((247377/500000),(170497/200000)), ((79059/500000),(562921/1000000)), ((181601/1000000),(75347/125000)), ((339777/1000000),(189787/250000)), ((71/100),(1)), ((61383/500000),(286389/500000))]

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
   Bracket.fact (0,3,7) false, Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false,
   Bracket.fact (2,4,7) false, Bracket.fact (2,4,8) true, Bracket.fact (0,7,9) true,
   Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false, Bracket.fact (5,8,9) true,
   Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false, Bracket.fact (3,5,7) true,
   Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false, Bracket.fact (1,3,8) true,
   Bracket.fact (5,7,9) true, Bracket.fact (3,5,8) true, Bracket.fact (0,8,9) false]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,9),false,(407828348777/500000000000)⟩, ⟨areaIndex (2,4,9),false,(299383144481/500000000000)⟩, ⟨areaIndex (2,4,5),false,(21170875567/25000000000)⟩,
   ⟨areaIndex (2,3,9),false,(222921259319/500000000000)⟩, ⟨areaIndex (2,3,5),false,(959871151/1000000000)⟩, ⟨areaIndex (2,3,4),false,(616422903/1000000000)⟩,
   ⟨areaIndex (1,5,9),false,(236768293827/250000000000)⟩, ⟨areaIndex (1,4,9),false,(211208981013/250000000000)⟩, ⟨areaIndex (1,3,9),false,(171769596669/250000000000)⟩,
   ⟨areaIndex (1,3,5),false,(494239301/500000000)⟩, ⟨areaIndex (1,2,9),false,(6779686797/15625000000)⟩, ⟨areaIndex (0,5,9),false,(23459/31250)⟩,
   ⟨areaIndex (0,2,9),false,(342137364927/500000000000)⟩, ⟨areaIndex (0,2,3),false,(4453121891/5000000000)⟩, ⟨areaIndex (0,1,4),false,(364394647/500000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (7,8,9),true,(93/1000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩,
   ⟨areaIndex (5,7,9),true,(279/1000)⟩, ⟨areaIndex (5,7,8),true,(93/1000)⟩, ⟨areaIndex (4,5,9),true,(10110849463/62500000000)⟩,
   ⟨areaIndex (4,5,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,8,9),true,(279/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,9),true,(347/500)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,7),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(47333/125000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩,
   ⟨areaIndex (2,3,8),true,(279/1000)⟩, ⟨areaIndex (2,3,7),true,(93/1000)⟩, ⟨areaIndex (2,3,5),true,(347/500)⟩,
   ⟨areaIndex (2,3,4),true,(279/1000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩, ⟨areaIndex (1,5,9),true,(347/500)⟩,
   ⟨areaIndex (1,4,8),true,(93/1000)⟩, ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩,
   ⟨areaIndex (1,3,5),true,(317079/500000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(93/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,3),true,(279/1000)⟩, ⟨areaIndex (0,8,9),true,(93/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,7,8),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(279/1000)⟩,
   ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,5,7),true,(93/1000)⟩, ⟨areaIndex (0,4,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩, ⟨areaIndex (0,3,7),true,(279/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(584537979/5000000000)⟩, ⟨areaIndex (0,2,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,4),true,(3908727819/10000000000)⟩, ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩,
   ⟨areaIndex (0,1,8),true,(93/1000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,4),true,(279/1000)⟩,
   ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,9) false false
      [((1),[2, 13]), ((1),[5, 12]), ((-1),[2, 5])] (407828348777/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,9) false false
      [((-1),[4, 13]), ((1),[2, 13]), ((1),[12]), ((-1),[2])] (299383144481/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (21170875567/25000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,9) false false
      [((-1),[13]), ((1),[2, 13]), ((1),[3, 12]), ((-1),[2, 3])] (222921259319/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (959871151/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true false
      [((1),[]), ((-1),[2]), ((-1),[3, 4]), ((1),[2, 3])] (616422903/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,5,9) false false
      [((1),[1, 13]), ((1),[5, 12]), ((-1),[1, 5])] (236768293827/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,9) false false
      [((-1),[4, 13]), ((1),[1, 13]), ((1),[12]), ((-1),[1])] (211208981013/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,9) false false
      [((-1),[13]), ((1),[1, 13]), ((1),[3, 12]), ((-1),[1, 3])] (171769596669/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,5) true false
      [((1),[5]), ((-1),[1, 5]), ((1),[1, 3])] (494239301/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,9) true false
      [((1),[2, 13]), ((-1),[1, 13])] (6779686797/15625000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,5,9) false false
      [((1),[5, 12]), ((-1),[0, 12])] (23459/31250) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,9) true false
      [((1),[2, 13]), ((-1),[0, 2]), ((1),[0, 12])] (342137364927/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (4453121891/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (364394647/500000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,9) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (4,5,9) true true
      [((1),[4, 13]), ((1),[5, 12]), ((-1),[4, 5]), ((-1),[12])] (10110849463/62500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,4,5) true true
      [((-1),[4, 5]), ((1),[2, 5]), ((-1),[2])] (47333/125000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,5,9) false [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (317079/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,3) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,7) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (584537979/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,2,4) true true
      [((-1),[2]), ((1),[0, 2]), ((-1),[0, 4])] (3908727819/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,4) true [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .fan (0,2,3) 8

def clause0 : Clause := [(relation0.index facts true).getD []]

def relation1 : Relation := .fan (1,5,9) 7

def clause1 : Clause := [(relation1.index facts false).getD []]

def relation2 : Relation := .fan (2,3,5) 7

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .fan (2,5,9) 7

def clause3 : Clause := [(relation3.index facts false).getD []]

def relation4 : Relation := .plucker ⟨1,3,5,7,9⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨2,0,1,3,4⟩

def clause5 : Clause := [(relation5.index facts false).getD []]

def relation6 : Relation := .plucker ⟨2,0,1,5,9⟩

def clause6 : Clause := [(relation6.index facts true).getD []]

def relation7 : Relation := .plucker ⟨2,0,3,4,7⟩

def clause7 : Clause := [(relation7.index facts false).getD []]

def relation8 : Relation := .plucker ⟨2,4,5,7,9⟩

def clause8 : Clause := [(relation8.index facts true).getD []]

def relation9 : Relation := .plucker ⟨5,0,1,2,9⟩

def clause9 : Clause := [(relation9.index facts false).getD []]

def relation10 : Relation := .plucker ⟨5,1,7,8,9⟩

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .plucker ⟨5,2,7,8,9⟩

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .plucker ⟨8,0,2,3,9⟩

def clause12 : Clause := [(relation12.index facts false).getD []]

def relation13 : Relation := .plucker ⟨9,1,2,5,7⟩

def clause13 : Clause := [(relation13.index facts false).getD []]

def relation14 : Relation := .plucker ⟨9,1,3,4,5⟩

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .plucker ⟨9,1,3,5,7⟩

def clause15 : Clause := [(relation15.index facts true).getD []]

def relation16 : Relation := .plucker ⟨9,2,3,4,5⟩

def clause16 : Clause := [(relation16.index facts true).getD []]

def relation17 : Relation := .six 1 8 2 3 4 5

def clause17 : Clause := [(relation17.index facts false).getD []]

def relation18 : Relation := .six 2 4 0 1 7 9

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 2 4 1 5 7 9

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .six 4 8 0 1 2 3

def clause20 : Clause := [(relation20.index facts false).getD []]

def relation21 : Relation := .six 5 7 0 2 3 8

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .six 5 9 2 3 4 7

def clause22 : Clause := [(relation22.index facts true).getD []]

def relation23 : Relation := .six 7 8 1 2 5 9

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .six 7 9 2 3 4 5

def clause24 : Clause := [(relation24.index facts false).getD []]

def relation25 : Relation := .affine (0,1,7,9)

def clause25 : Clause := [(relation25.index facts false).getD []]

def relation26 : Relation := .affine (0,3,8,9)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (1,2,5,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def relation28 : Relation := .affine (1,3,7,9)

def clause28 : Clause := [(relation28.index facts true).getD []]

def relation29 : Relation := .affine (1,4,5,8)

def clause29 : Clause := [(relation29.index facts true).getD []]

def relation30 : Relation := .affine (1,7,8,9)

def clause30 : Clause := [(relation30.index facts false).getD []]

def relation31 : Relation := .affine (2,3,4,7)

def clause31 : Clause := [(relation31.index facts true).getD []]

def relation32 : Relation := .affine (2,4,7,9)

def clause32 : Clause := [(relation32.index facts true).getD []]

def relation33 : Relation := .affine (2,7,8,9)

def clause33 : Clause := [(relation33.index facts false).getD []]

def terms34 : SignedPoly := [((1),[]), ((1),[(2,4,9)]), ((-1),[(2,4,5)])]

def clause34 : Clause := [(terms34.index facts).getD []]

theorem clause34_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause34).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms34 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms34,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms35 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause35 : Clause := [(terms35.index facts).getD []]

theorem clause35_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause35).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms35 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms35,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms36 : SignedPoly := [((0),[]), ((1),[(1,2,5)]), ((-1),[(1,2,3)])]

def clause36 : Clause := [(terms36.index facts).getD []]

theorem clause36_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause36).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms36 ?_ (by decide +kernel)
  have hc := S.contact_orders.2.1
  norm_num [terms36,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms37 : SignedPoly := [((1),[]), ((-1),[(2,3,5)]), ((-1),[(3,4,5)])]

def clause37 : Clause := [(terms37.index facts).getD []]

theorem clause37_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause37).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms37 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.1
  norm_num [terms37,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms38 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((-1),[(0,7,8)]), ((-1),[(2,7,8)])]

def clause38 : Clause := [(terms38.index facts).getD []]

theorem clause38_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause38).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms38 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 0 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms38,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms39 : SignedPoly := [((-10137/20000),[]), ((-1),[(1,5,9)]), ((-1),[(1,7,8)]), ((-1),[(5,7,8)])]

def clause39 : Clause := [(terms39.index facts).getD []]

theorem clause39_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause39).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms39 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 1 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms39,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms40 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause40 : Clause := [(terms40.index facts).getD []]

theorem clause40_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause40).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms40 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 3 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms40,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms41 : SignedPoly := [((-10137/20000),[]), ((-1),[(2,5,9)]), ((-1),[(2,7,8)]), ((-1),[(5,7,8)])]

def clause41 : Clause := [(terms41.index facts).getD []]

theorem clause41_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause41).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms41 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 9 5 2 7 8 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms41,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation42 : Relation := .fan (0,1,3) 8

def clause42 : Clause := [(relation42.index facts true).getD []]

def relation43 : Relation := .fan (0,2,4) 8

def clause43 : Clause := [(relation43.index facts true).getD []]

def relation44 : Relation := .fan (0,3,9) 8

def clause44 : Clause := [(relation44.index facts false).getD []]

def relation45 : Relation := .fan (1,3,9) 7

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .fan (2,3,4) 7

def clause46 : Clause := [(relation46.index facts true).getD []]

def relation47 : Relation := .fan (2,4,5) 8

def clause47 : Clause := [(relation47.index facts true).getD []]

def relation48 : Relation := .fan (3,5,7) 8

def clause48 : Clause := [(relation48.index facts true).getD []]

def relation49 : Relation := .fan (4,5,7) 8

def clause49 : Clause := [(relation49.index facts true).getD []]

def relation50 : Relation := .plucker ⟨2,1,3,4,5⟩

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨3,0,2,5,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .plucker ⟨3,1,2,4,5⟩

def clause52 : Clause := [(relation52.index facts false).getD []]

def relation53 : Relation := .plucker ⟨5,0,1,7,9⟩

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .plucker ⟨5,0,3,4,9⟩

def clause54 : Clause := [(relation54.index facts false).getD []]

def relation55 : Relation := .plucker ⟨7,1,3,5,9⟩

def clause55 : Clause := [(relation55.index facts false).getD []]

def relation56 : Relation := .six 0 3 1 2 4 8

def clause56 : Clause := [(relation56.index facts true).getD []]

def relation57 : Relation := .six 0 8 2 3 4 5

def clause57 : Clause := [(relation57.index facts false).getD []]

def relation58 : Relation := .six 2 4 3 5 7 8

def clause58 : Clause := [(relation58.index facts false).getD []]

def relation59 : Relation := .six 2 4 5 7 8 9

def clause59 : Clause := [(relation59.index facts true).getD []]

def relation60 : Relation := .six 4 7 1 2 3 5

def clause60 : Clause := [(relation60.index facts true).getD []]

def relation61 : Relation := .six 4 8 1 2 3 5

def clause61 : Clause := [(relation61.index facts true).getD []]

def relation62 : Relation := .six 4 8 1 3 5 9

def clause62 : Clause := [(relation62.index facts true).getD []]

def relation63 : Relation := .six 5 7 0 1 3 8

def clause63 : Clause := [(relation63.index facts false).getD []]

def relation64 : Relation := .six 7 8 0 2 3 5

def clause64 : Clause := [(relation64.index facts false).getD []]

def relation65 : Relation := .affine (0,1,3,8)

def clause65 : Clause := [(relation65.index facts true).getD []]

def relation66 : Relation := .affine (0,1,4,8)

def clause66 : Clause := [(relation66.index facts true).getD []]

def relation67 : Relation := .affine (0,2,4,8)

def clause67 : Clause := [(relation67.index facts true).getD []]

def relation68 : Relation := .affine (0,3,7,8)

def clause68 : Clause := [(relation68.index facts false).getD []]

def relation69 : Relation := .affine (0,4,8,9)

def clause69 : Clause := [(relation69.index facts true).getD []]

def relation70 : Relation := .affine (1,4,5,9)

def clause70 : Clause := [(relation70.index facts false).getD []]

def relation71 : Relation := .affine (1,4,7,9)

def clause71 : Clause := [(relation71.index facts true).getD []]

def relation72 : Relation := .affine (2,4,5,8)

def clause72 : Clause := [(relation72.index facts true).getD []]

def relation73 : Relation := .affine (5,7,8,9)

def clause73 : Clause := [(relation73.index facts false).getD []]

def terms74 : SignedPoly := [((1),[]), ((-1),[(0,1,4)]), ((-1),[(1,3,4)])]

def clause74 : Clause := [(terms74.index facts).getD []]

theorem clause74_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause74).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms74 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).1
  norm_num [terms74,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms75 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause75 : Clause := [(terms75.index facts).getD []]

theorem clause75_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause75).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms75 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms75,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation76 : Relation := .fan (1,8,9) 7

def clause76 : Clause := [(relation76.index facts false).getD []]

def relation77 : Relation := .fan (2,4,9) 7

def clause77 : Clause := [(relation77.index facts false).getD []]

def relation78 : Relation := .plucker ⟨4,0,3,5,9⟩

def clause78 : Clause := [(relation78.index facts true).getD []]

def relation79 : Relation := .six 0 3 1 4 8 9

def clause79 : Clause := [(relation79.index facts true).getD []]

def relation80 : Relation := .fan (1,4,5) 8

def clause80 : Clause := [(relation80.index facts true).getD []]

def relation81 : Relation := .plucker ⟨3,1,4,5,9⟩

def clause81 : Clause := [(relation81.index facts false).getD []]

def relation82 : Relation := .plucker ⟨4,1,2,3,5⟩

def clause82 : Clause := [(relation82.index facts true).getD []]

def relation83 : Relation := .plucker ⟨5,3,4,7,9⟩

def clause83 : Clause := [(relation83.index facts false).getD []]

def relation84 : Relation := .six 2 4 0 5 7 8

def clause84 : Clause := [(relation84.index facts true).getD []]

def relation85 : Relation := .fan (1,3,5) 8

def clause85 : Clause := [(relation85.index facts true).getD []]

def relation86 : Relation := .plucker ⟨4,3,5,7,9⟩

def clause86 : Clause := [(relation86.index facts true).getD []]

def relation87 : Relation := .plucker ⟨7,1,2,3,5⟩

def clause87 : Clause := [(relation87.index facts true).getD []]

def relation88 : Relation := .six 1 4 0 3 8 9

def clause88 : Clause := [(relation88.index facts false).getD []]

def relation89 : Relation := .six 2 4 1 5 7 8

def clause89 : Clause := [(relation89.index facts true).getD []]

def relation90 : Relation := .six 8 9 0 3 4 5

def clause90 : Clause := [(relation90.index facts false).getD []]

def relation91 : Relation := .affine (1,2,3,7)

def clause91 : Clause := [(relation91.index facts true).getD []]

def relation92 : Relation := .affine (1,3,8,9)

def clause92 : Clause := [(relation92.index facts false).getD []]

def relation93 : Relation := .affine (2,3,4,9)

def clause93 : Clause := [(relation93.index facts false).getD []]

def terms94 : SignedPoly := [((1),[(4,5,7),(5,7,9)]), ((-1023/1000),[(4,5,7)]), ((1023/1000),[(4,5,9)])]

def clause94 : Clause := [(terms94.index facts).getD []]

theorem clause94_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause94).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms94 ?_ (by decide +kernel)
  have hc := S.domain.pentagon_support hs (a := 5) (b := 4) (c := 3) (d := 9) (e := 7) (sg := false) (by decide) (by decide +kernel)
  norm_num [terms94,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  nlinarith only [hc]

def relation95 : Relation := .plucker ⟨4,1,3,5,9⟩

def clause95 : Clause := [(relation95.index facts true).getD []]

def relation96 : Relation := .plucker ⟨7,1,2,5,9⟩

def clause96 : Clause := [(relation96.index facts true).getD []]

def relation97 : Relation := .six 1 4 0 3 5 8

def clause97 : Clause := [(relation97.index facts false).getD []]

def relation98 : Relation := .six 5 8 3 4 7 9

def clause98 : Clause := [(relation98.index facts false).getD []]

def relation99 : Relation := .affine (2,3,5,8)

def clause99 : Clause := [(relation99.index facts true).getD []]

def relation100 : Relation := .fan (0,3,7) 8

def clause100 : Clause := [(relation100.index facts false).getD []]

def relation101 : Relation := .fan (2,3,5) 8

def clause101 : Clause := [(relation101.index facts true).getD []]

def relation102 : Relation := .plucker ⟨4,1,2,5,7⟩

def clause102 : Clause := [(relation102.index facts false).getD []]

def relation103 : Relation := .plucker ⟨8,0,4,5,9⟩

def clause103 : Clause := [(relation103.index facts false).getD []]

def relation104 : Relation := .six 0 3 1 4 7 8

def clause104 : Clause := [(relation104.index facts false).getD []]

def relation105 : Relation := .six 2 7 1 3 4 5

def clause105 : Clause := [(relation105.index facts true).getD []]

def relation106 : Relation := .six 5 8 2 3 4 7

def clause106 : Clause := [(relation106.index facts true).getD []]

def relation107 : Relation := .six 5 8 2 4 7 9

def clause107 : Clause := [(relation107.index facts true).getD []]

def relation108 : Relation := .affine (0,2,3,8)

def clause108 : Clause := [(relation108.index facts true).getD []]

def relation109 : Relation := .affine (0,5,8,9)

def clause109 : Clause := [(relation109.index facts true).getD []]

def relation110 : Relation := .affine (1,3,5,8)

def clause110 : Clause := [(relation110.index facts true).getD []]

def relation111 : Relation := .affine (1,5,7,9)

def clause111 : Clause := [(relation111.index facts true).getD []]

def relation112 : Relation := .affine (4,5,7,8)

def clause112 : Clause := [(relation112.index facts true).getD []]

def relation113 : Relation := .fan (1,2,3) 7

def clause113 : Clause := [(relation113.index facts true).getD []]

def relation114 : Relation := .fan (5,7,9) 8

def clause114 : Clause := [(relation114.index facts true).getD []]

def relation115 : Relation := .plucker ⟨2,3,4,5,9⟩

def clause115 : Clause := [(relation115.index facts true).getD []]

def relation116 : Relation := .plucker ⟨3,0,2,5,9⟩

def clause116 : Clause := [(relation116.index facts true).getD []]

def relation117 : Relation := .plucker ⟨4,0,2,3,5⟩

def clause117 : Clause := [(relation117.index facts true).getD []]

def relation118 : Relation := .plucker ⟨7,1,2,4,5⟩

def clause118 : Clause := [(relation118.index facts false).getD []]

def relation119 : Relation := .plucker ⟨7,1,4,5,9⟩

def clause119 : Clause := [(relation119.index facts false).getD []]

def relation120 : Relation := .plucker ⟨7,2,4,5,9⟩

def clause120 : Clause := [(relation120.index facts false).getD []]

def relation121 : Relation := .six 0 3 1 2 5 7

def clause121 : Clause := [(relation121.index facts true).getD []]

def relation122 : Relation := .six 0 3 1 4 7 9

def clause122 : Clause := [(relation122.index facts false).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54, clause55, clause56, clause57, clause58, clause59, clause60, clause61, clause62, clause63, clause64, clause65, clause66, clause67, clause68, clause69, clause70, clause71, clause72, clause73, clause74, clause75, clause76, clause77, clause78, clause79, clause80, clause81, clause82, clause83, clause84, clause85, clause86, clause87, clause88, clause89, clause90, clause91, clause92, clause93, clause94, clause95, clause96, clause97, clause98, clause99, clause100, clause101, clause102, clause103, clause104, clause105, clause106, clause107, clause108, clause109, clause110, clause111, clause112, clause113, clause114, clause115, clause116, clause117, clause118, clause119, clause120, clause121, clause122]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation28 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation29 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation30 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation31 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation32 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation33 false (by decide) (by decide +kernel),
   clause34_holds S hbox hs,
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
   UpperPairSidePair.equation_clause hs relation47 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation49 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation55 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation56 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation57 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation58 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation59 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation60 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation61 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation62 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation63 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation64 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation65 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation66 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation67 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation68 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation69 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation70 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation71 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation72 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation73 false (by decide) (by decide +kernel),
   clause74_holds S hbox hs,
   clause75_holds S hs,
   UpperPairSidePair.equation_clause hs relation76 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation77 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation78 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation79 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation80 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation81 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation82 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation83 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation84 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation85 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation86 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation87 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation88 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation89 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation90 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation91 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation92 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation93 false (by decide) (by decide +kernel),
   clause94_holds S hs,
   UpperPairSidePair.equation_clause hs relation95 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation96 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation97 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation98 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation99 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation100 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation101 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation102 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation103 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation104 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation105 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation106 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation107 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation108 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation109 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation110 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation111 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation112 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation113 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation114 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation115 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation116 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation117 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation118 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation119 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation120 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation121 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation122 false (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[13, 55, 33],⟨areaIndex (0,2,8),false,(4149/8000)⟩⟩, .regular ⟨.polynomial 1,[7, 38, 19],⟨areaIndex (1,5,7),false,(287537/500000)⟩⟩,
   .regular ⟨.polynomial 2,[6, 36, 31],⟨areaIndex (3,5,7),false,(48367/62500)⟩⟩, .regular ⟨.polynomial 3,[3, 32, 29],⟨areaIndex (5,7,9),false,(629657/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[46, 41, 45, 42, 12],⟨areaIndex (1,5,7),true,(179773/1000000)⟩⟩, .regular ⟨.polynomial 5,[71, 41, 65, 51, 18],⟨areaIndex (1,2,4),true,(151579/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[72, 34, 65, 49, 18],⟨areaIndex (1,2,5),true,(106961/1000000)⟩⟩, .regular ⟨.polynomial 7,[68, 37, 67, 41, 12],⟨areaIndex (0,2,7),true,(6547/40000)⟩⟩,
   .regular ⟨.polynomial 8,[39, 34, 38, 36, 9],⟨areaIndex (2,5,7),true,(33321/200000)⟩⟩, .regular ⟨.polynomial 9,[73, 37, 59, 2, 15],⟨areaIndex (0,2,5),true,(49829/500000)⟩⟩,
   .regular ⟨.polynomial 10,[5, 27, 48, 29, 6],⟨areaIndex (1,5,8),true,(25811/200000)⟩⟩, .regular ⟨.polynomial 11,[2, 28, 39, 30, 7],⟨areaIndex (2,5,8),true,(12711/100000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(12711/100000)⟩, ⟨areaIndex (1,5,8),true,(25811/200000)⟩, ⟨areaIndex (0,2,5),true,(49829/500000)⟩,
   ⟨areaIndex (2,5,7),true,(33321/200000)⟩, ⟨areaIndex (0,2,7),true,(6547/40000)⟩, ⟨areaIndex (1,2,5),true,(106961/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(151579/1000000)⟩, ⟨areaIndex (1,5,7),true,(179773/1000000)⟩, ⟨areaIndex (5,7,9),false,(629657/1000000)⟩,
   ⟨areaIndex (3,5,7),false,(48367/62500)⟩, ⟨areaIndex (1,5,7),false,(287537/500000)⟩, ⟨areaIndex (0,2,8),false,(4149/8000)⟩] ++ seeds

theorem steps0_checked : replayFast facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[67, 37, 59, 45, 11],⟨areaIndex (3,8,9),true,(5003/50000)⟩⟩, .regular ⟨.polynomial 13,[56, 31, 50, 41, 19],⟨areaIndex (2,7,9),true,(19109/200000)⟩⟩,
   .regular ⟨.polynomial 14,[54, 34, 52, 36, 21],⟨areaIndex (3,5,9),true,(6491/50000)⟩⟩, .regular ⟨.polynomial 15,[55, 33, 52, 0, 21],⟨areaIndex (3,7,9),true,(94939/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 36, 44, 38, 17],⟨areaIndex (3,5,9),true,(66459/500000)⟩⟩, .regular ⟨.polynomial 17,[53, 6, 41, 61, 52, 56, 19],⟨areaIndex (1,3,8),true,(128947/1000000)⟩⟩,
   .regular ⟨.polynomial 18,[55, 78, 66, 12, 80, 48, 19],⟨areaIndex (0,1,7),true,(127587/1000000)⟩⟩, .regular ⟨.polynomial 19,[37, 13, 56, 50, 57, 49, 20],⟨areaIndex (1,5,7),true,(118617/500000)⟩⟩,
   .regular ⟨.polynomial 20,[86, 43, 66, 73, 81, 59, 35],⟨areaIndex (2,4,8),true,(120243/1000000)⟩⟩, .regular ⟨.polynomial 21,[82, 40, 54, 73, 76, 12, 18],⟨areaIndex (0,2,8),true,(136951/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[58, 40, 52, 5, 56, 42, 22],⟨areaIndex (3,4,7),true,(129033/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 39, 61, 50, 66, 42, 23],⟨areaIndex (1,7,8),true,(12741/125000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(12741/125000)⟩, ⟨areaIndex (3,4,7),true,(129033/1000000)⟩, ⟨areaIndex (0,2,8),true,(136951/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(120243/1000000)⟩, ⟨areaIndex (1,5,7),true,(118617/500000)⟩, ⟨areaIndex (0,1,7),true,(127587/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(128947/1000000)⟩, ⟨areaIndex (3,5,9),true,(66459/500000)⟩, ⟨areaIndex (3,7,9),true,(94939/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(6491/50000)⟩, ⟨areaIndex (2,7,9),true,(19109/200000)⟩, ⟨areaIndex (3,8,9),true,(5003/50000)⟩] ++ state0

theorem steps1_checked : replayFast facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[60, 42, 48, 10, 55, 8, 28],⟨areaIndex (4,7,9),true,(25561/200000)⟩⟩, .regular ⟨.polynomial 25,[6, 73, 62],⟨areaIndex (0,1,9),true,(313587/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[81, 73, 13],⟨areaIndex (0,3,9),true,(14303/50000)⟩⟩, .regular ⟨.polynomial 27,[37, 33, 55],⟨areaIndex (1,2,5),false,(343487/500000)⟩⟩,
   .regular ⟨.polynomial 28,[69, 65, 12],⟨areaIndex (1,3,9),true,(280939/1000000)⟩⟩, .regular ⟨.polynomial 29,[68, 18, 50],⟨areaIndex (1,4,5),true,(63011/200000)⟩⟩,
   .regular ⟨.polynomial 30,[6, 67, 46],⟨areaIndex (1,8,9),true,(35991/125000)⟩⟩, .regular ⟨.polynomial 31,[65, 61, 8],⟨areaIndex (2,3,4),true,(315033/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[62, 18, 7],⟨areaIndex (2,4,9),true,(6327/20000)⟩⟩, .regular ⟨.polynomial 33,[60, 19, 49],⟨areaIndex (2,8,9),true,(56309/200000)⟩⟩,
   .regular ⟨.polynomial 34,[1],⟨areaIndex (2,4,5),false,(13673/20000)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (4,5,9),false,(153/500)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(153/500)⟩, ⟨areaIndex (2,4,5),false,(13673/20000)⟩, ⟨areaIndex (2,8,9),true,(56309/200000)⟩,
   ⟨areaIndex (2,4,9),true,(6327/20000)⟩, ⟨areaIndex (2,3,4),true,(315033/1000000)⟩, ⟨areaIndex (1,8,9),true,(35991/125000)⟩,
   ⟨areaIndex (1,4,5),true,(63011/200000)⟩, ⟨areaIndex (1,3,9),true,(280939/1000000)⟩, ⟨areaIndex (1,2,5),false,(343487/500000)⟩,
   ⟨areaIndex (0,3,9),true,(14303/50000)⟩, ⟨areaIndex (0,1,9),true,(313587/1000000)⟩, ⟨areaIndex (4,7,9),true,(25561/200000)⟩] ++ state1

theorem steps2_checked : replayFast facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.polynomial 36,[82],⟨areaIndex (1,2,5),true,(279/1000)⟩⟩, .regular ⟨.polynomial 36,[9],⟨areaIndex (1,2,3),false,(343487/500000)⟩⟩,
   .regular ⟨.polynomial 37,[62],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[53, 78, 92, 102, 100, 85, 7],⟨areaIndex (2,3,8),true,(67311/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[54, 79, 93, 103, 32, 85, 70],⟨areaIndex (2,7,8),true,(51009/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[55, 80, 94, 104, 97, 82, 18],⟨areaIndex (3,7,8),true,(121333/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[56, 81, 95, 105, 15, 13, 64],⟨areaIndex (3,8,9),true,(70809/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[56, 3, 98, 21, 100, 78],⟨areaIndex (3,5,8),true,(107611/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[57, 4, 99, 22, 98, 75, 68],⟨areaIndex (4,5,8),true,(122829/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,9,5), 8,3,4, false⟩,[56, 62, 92, 96, 103, 69, 67],⟨areaIndex (3,4,8),true,(95961/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[8, 80, 87, 91, 85, 25, 0],⟨areaIndex (4,7,8),true,(1517/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[53, 65, 84, 27, 18, 30],⟨areaIndex (3,7,9),true,(47907/500000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (3,7,9),true,(47907/500000)⟩, ⟨areaIndex (4,7,8),true,(1517/15625)⟩, ⟨areaIndex (3,4,8),true,(95961/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(122829/1000000)⟩, ⟨areaIndex (3,5,8),true,(107611/1000000)⟩, ⟨areaIndex (3,8,9),true,(70809/500000)⟩,
   ⟨areaIndex (3,7,8),true,(121333/1000000)⟩, ⟨areaIndex (2,7,8),true,(51009/500000)⟩, ⟨areaIndex (2,3,8),true,(67311/200000)⟩,
   ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (1,2,3),false,(343487/500000)⟩, ⟨areaIndex (1,2,5),true,(279/1000)⟩] ++ state2

theorem steps3_checked : replayFast facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[53, 25, 78, 82, 9, 72],⟨areaIndex (3,5,7),false,(619291/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,5,9, false⟩,[54, 26, 79, 83, 49, 32, 69],⟨areaIndex (5,7,9),false,(13127/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[11, 6, 38, 10, 96, 13],⟨areaIndex (1,2,8),true,(71313/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,0,1, false⟩,[52, 26, 37, 81, 117, 116, 25],⟨areaIndex (0,1,7),true,(156941/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[53, 27, 38, 82, 15, 22, 90],⟨areaIndex (1,5,7),true,(34921/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[54, 28, 39, 83, 2, 92, 22],⟨areaIndex (1,7,8),true,(33467/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[55, 29, 40, 84, 85, 82],⟨areaIndex (2,5,7),true,(84107/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[55, 73, 41, 0, 23, 79, 77],⟨areaIndex (3,4,7),true,(168947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[56, 73, 22, 44, 24, 80, 78],⟨areaIndex (3,4,8),true,(23663/200000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 76, 15, 13, 118, 47, 49],⟨areaIndex (0,2,8),true,(40007/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 77, 16, 14, 104, 21, 103],⟨areaIndex (1,2,8),true,(157373/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,0,1, false⟩,[9, 75, 76, 78, 123, 7, 33],⟨areaIndex (0,1,8),true,(71697/500000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(71697/500000)⟩, ⟨areaIndex (1,2,8),true,(157373/1000000)⟩, ⟨areaIndex (0,2,8),true,(40007/200000)⟩,
   ⟨areaIndex (3,4,8),true,(23663/200000)⟩, ⟨areaIndex (3,4,7),true,(168947/1000000)⟩, ⟨areaIndex (2,5,7),true,(84107/500000)⟩,
   ⟨areaIndex (1,7,8),true,(33467/250000)⟩, ⟨areaIndex (1,5,7),true,(34921/100000)⟩, ⟨areaIndex (0,1,7),true,(156941/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(71313/500000)⟩, ⟨areaIndex (5,7,9),false,(13127/25000)⟩, ⟨areaIndex (3,5,7),false,(619291/1000000)⟩] ++ state3

theorem steps4_checked : replayFast facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[10, 76, 77, 79, 5, 88],⟨areaIndex (2,5,8),true,(152711/1000000)⟩⟩, .regular ⟨.polynomial 38,[110, 20],⟨areaIndex (0,2,3),true,(175467/250000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 81],⟨areaIndex (1,5,9),true,(366859/500000)⟩⟩, .regular ⟨.polynomial 40,[22, 82],⟨areaIndex (2,3,5),true,(175467/250000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 83],⟨areaIndex (2,5,9),true,(175467/250000)⟩⟩, .regular ⟨.polynomial 42,[5, 120, 47],⟨areaIndex (0,1,3),true,(365341/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 119, 45],⟨areaIndex (0,2,4),true,(206639/500000)⟩⟩, .regular ⟨.polynomial 44,[122, 114, 24],⟨areaIndex (0,3,9),true,(163809/500000)⟩⟩,
   .regular ⟨.polynomial 45,[109, 105, 20],⟨areaIndex (1,3,9),true,(140907/500000)⟩⟩, .regular ⟨.polynomial 1,[75, 16, 106],⟨areaIndex (5,7,9),false,(15777/31250)⟩⟩,
   .regular ⟨.polynomial 46,[104, 100, 14],⟨areaIndex (2,3,4),true,(354947/1000000)⟩⟩, .regular ⟨.polynomial 47,[50, 10, 26],⟨areaIndex (2,4,5),true,(395783/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (2,4,5),true,(395783/1000000)⟩, ⟨areaIndex (2,3,4),true,(354947/1000000)⟩, ⟨areaIndex (5,7,9),false,(15777/31250)⟩,
   ⟨areaIndex (1,3,9),true,(140907/500000)⟩, ⟨areaIndex (0,3,9),true,(163809/500000)⟩, ⟨areaIndex (0,2,4),true,(206639/500000)⟩,
   ⟨areaIndex (0,1,3),true,(365341/1000000)⟩, ⟨areaIndex (2,5,9),true,(175467/250000)⟩, ⟨areaIndex (2,3,5),true,(175467/250000)⟩,
   ⟨areaIndex (1,5,9),true,(366859/500000)⟩, ⟨areaIndex (0,2,3),true,(175467/250000)⟩, ⟨areaIndex (2,5,8),true,(152711/1000000)⟩] ++ state4

theorem steps5_checked : replayFast facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 48,[28, 30, 91],⟨areaIndex (3,5,7),true,(40243/125000)⟩⟩, .regular ⟨.polynomial 49,[28, 26, 92],⟨areaIndex (4,5,7),true,(312917/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[12, 104, 7, 108, 79],⟨areaIndex (0,2,7),true,(84121/500000)⟩⟩, .regular ⟨.polynomial 50,[121, 3, 38, 4, 36],⟨areaIndex (1,2,4),true,(23093/100000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 62, 106, 11, 77],⟨areaIndex (2,5,7),true,(21521/125000)⟩⟩, .regular ⟨.polynomial 51,[134, 37, 132, 13, 90],⟨areaIndex (3,5,8),true,(108433/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[124, 102, 120, 7, 39],⟨areaIndex (1,3,4),true,(13839/50000)⟩⟩, .regular ⟨.polynomial 9,[143, 14, 129, 42, 85],⟨areaIndex (0,2,5),true,(18889/125000)⟩⟩,
   .regular ⟨.polynomial 53,[144, 98, 130, 27, 86],⟨areaIndex (0,5,7),true,(130271/1000000)⟩⟩, .regular ⟨.polynomial 54,[135, 64, 131, 105, 45],⟨areaIndex (0,3,5),true,(12519/100000)⟩⟩,
   .regular ⟨.polynomial 10,[29, 99, 19, 101, 12],⟨areaIndex (1,5,8),true,(49871/250000)⟩⟩, .regular ⟨.polynomial 11,[6, 100, 18, 102, 13],⟨areaIndex (2,5,8),true,(40251/250000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (2,5,8),true,(40251/250000)⟩, ⟨areaIndex (1,5,8),true,(49871/250000)⟩, ⟨areaIndex (0,3,5),true,(12519/100000)⟩,
   ⟨areaIndex (0,5,7),true,(130271/1000000)⟩, ⟨areaIndex (0,2,5),true,(18889/125000)⟩, ⟨areaIndex (1,3,4),true,(13839/50000)⟩,
   ⟨areaIndex (3,5,8),true,(108433/1000000)⟩, ⟨areaIndex (2,5,7),true,(21521/125000)⟩, ⟨areaIndex (1,2,4),true,(23093/100000)⟩,
   ⟨areaIndex (0,2,7),true,(84121/500000)⟩, ⟨areaIndex (4,5,7),true,(312917/1000000)⟩, ⟨areaIndex (3,5,7),true,(40243/125000)⟩] ++ state5

theorem steps6_checked : replayFast facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 55,[125, 102, 121, 11, 82],⟨areaIndex (3,7,9),true,(97183/1000000)⟩⟩, .regular ⟨.polynomial 13,[128, 103, 122, 20, 91],⟨areaIndex (2,7,9),true,(48159/500000)⟩⟩,
   .regular ⟨.polynomial 14,[17, 106, 23, 108, 93],⟨areaIndex (3,5,9),true,(134731/1000000)⟩⟩, .regular ⟨.polynomial 56,[11, 142, 126, 25, 28, 145, 102],⟨areaIndex (2,4,8),true,(127533/1000000)⟩⟩,
   .regular ⟨.polynomial 57,[17, 139, 112, 30, 16, 143, 49],⟨areaIndex (0,4,8),true,(97487/1000000)⟩⟩, .regular ⟨.polynomial 17,[18, 6, 113, 30, 25, 128, 54],⟨areaIndex (1,3,8),true,(220457/1000000)⟩⟩,
   .regular ⟨.polynomial 58,[17, 2, 109, 19, 12, 120, 55],⟨areaIndex (3,7,8),true,(123093/1000000)⟩⟩, .regular ⟨.polynomial 59,[110, 58, 108, 121, 109, 3, 56],⟨areaIndex (7,8,9),true,(26933/250000)⟩⟩,
   .regular ⟨.polynomial 60,[138, 18, 134, 122, 55, 36, 53],⟨areaIndex (1,4,7),true,(3332/15625)⟩⟩, .regular ⟨.polynomial 61,[139, 48, 29, 132, 56, 36, 102],⟨areaIndex (2,4,8),true,(134097/1000000)⟩⟩,
   .regular ⟨.polynomial 62,[7, 133, 31, 37, 25, 49, 103],⟨areaIndex (4,8,9),true,(33879/250000)⟩⟩, .regular ⟨.polynomial 63,[29, 114, 5, 14, 150, 42, 46],⟨areaIndex (0,1,8),true,(153679/1000000)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(153679/1000000)⟩, ⟨areaIndex (4,8,9),true,(33879/250000)⟩, ⟨areaIndex (2,4,8),true,(134097/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(3332/15625)⟩, ⟨areaIndex (7,8,9),true,(26933/250000)⟩, ⟨areaIndex (3,7,8),true,(123093/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(220457/1000000)⟩, ⟨areaIndex (0,4,8),true,(97487/1000000)⟩, ⟨areaIndex (2,4,8),true,(127533/1000000)⟩,
   ⟨areaIndex (3,5,9),true,(134731/1000000)⟩, ⟨areaIndex (2,7,9),true,(48159/500000)⟩, ⟨areaIndex (3,7,9),true,(97183/1000000)⟩] ++ state6

theorem steps7_checked : replayFast facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.polynomial 21,[34, 115, 56, 15, 151, 19, 47],⟨areaIndex (0,2,8),true,(202051/1000000)⟩⟩, .regular ⟨.polynomial 64,[35, 116, 15, 56, 17, 6, 58],⟨areaIndex (0,7,8),true,(21311/200000)⟩⟩,
   .regular ⟨.polynomial 23,[61, 6, 35, 57, 141, 117, 98],⟨areaIndex (1,7,8),true,(139223/1000000)⟩⟩, .regular ⟨.polynomial 24,[28, 117, 123, 13, 27, 14, 60],⟨areaIndex (4,7,9),true,(161467/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[4, 155, 10],⟨areaIndex (0,1,3),true,(7299/15625)⟩⟩, .regular ⟨.polynomial 66,[5, 12, 140],⟨areaIndex (0,1,4),true,(172083/500000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 13, 8],⟨areaIndex (0,2,4),true,(86727/200000)⟩⟩, .regular ⟨.polynomial 68,[158, 5, 12],⟨areaIndex (0,3,7),true,(40331/125000)⟩⟩,
   .regular ⟨.polynomial 69,[15, 151, 9],⟨areaIndex (0,4,9),true,(326003/1000000)⟩⟩, .regular ⟨.polynomial 28,[146, 142, 20],⟨areaIndex (1,3,9),true,(283183/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[145, 23, 61],⟨areaIndex (1,4,5),true,(415313/1000000)⟩⟩, .regular ⟨.polynomial 70,[0, 113, 71],⟨areaIndex (1,4,9),false,(837761/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (1,4,9),false,(837761/1000000)⟩, ⟨areaIndex (1,4,5),true,(415313/1000000)⟩, ⟨areaIndex (1,3,9),true,(283183/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(326003/1000000)⟩, ⟨areaIndex (0,3,7),true,(40331/125000)⟩, ⟨areaIndex (0,2,4),true,(86727/200000)⟩,
   ⟨areaIndex (0,1,4),true,(172083/500000)⟩, ⟨areaIndex (0,1,3),true,(7299/15625)⟩, ⟨areaIndex (4,7,9),true,(161467/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(139223/1000000)⟩, ⟨areaIndex (0,7,8),true,(21311/200000)⟩, ⟨areaIndex (0,2,8),true,(202051/1000000)⟩] ++ state7

theorem steps8_checked : replayFast facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 71,[15, 145, 8],⟨areaIndex (1,4,9),true,(93543/200000)⟩⟩, .regular ⟨.polynomial 30,[10, 146, 17],⟨areaIndex (1,8,9),true,(67991/200000)⟩⟩,
   .regular ⟨.polynomial 72,[16, 26, 65],⟨areaIndex (2,4,5),true,(41793/100000)⟩⟩, .regular ⟨.polynomial 33,[70, 25, 19],⟨areaIndex (2,8,9),true,(76517/250000)⟩⟩,
   .regular ⟨.polynomial 73,[131, 129, 20],⟨areaIndex (5,7,9),true,(73433/250000)⟩⟩, .regular ⟨.polynomial 74,[34],⟨areaIndex (0,1,4),false,(36161/50000)⟩⟩,
   .regular ⟨.polynomial 34,[3],⟨areaIndex (2,4,9),false,(58207/100000)⟩⟩, .regular ⟨.polynomial 35,[50],⟨areaIndex (4,5,9),false,(74533/250000)⟩⟩,
   .regular ⟨.polynomial 75,[45],⟨areaIndex (2,4,5),false,(645053/1000000)⟩⟩, .regular ⟨.polynomial 75,[6],⟨areaIndex (2,3,4),false,(58207/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[133, 28, 173, 22, 172, 11, 142],⟨areaIndex (4,5,8),true,(32339/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[5, 158, 30, 23, 57, 165, 48],⟨areaIndex (2,3,8),true,(69903/200000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (2,3,8),true,(69903/200000)⟩, ⟨areaIndex (4,5,8),true,(32339/250000)⟩, ⟨areaIndex (2,3,4),false,(58207/100000)⟩,
   ⟨areaIndex (2,4,5),false,(645053/1000000)⟩, ⟨areaIndex (4,5,9),false,(74533/250000)⟩, ⟨areaIndex (2,4,9),false,(58207/100000)⟩,
   ⟨areaIndex (0,1,4),false,(36161/50000)⟩, ⟨areaIndex (5,7,9),true,(73433/250000)⟩, ⟨areaIndex (2,8,9),true,(76517/250000)⟩,
   ⟨areaIndex (2,4,5),true,(41793/100000)⟩, ⟨areaIndex (1,8,9),true,(67991/200000)⟩, ⟨areaIndex (1,4,9),true,(93543/200000)⟩] ++ state8

theorem steps9_checked : replayFast facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[6, 159, 31, 24, 45, 165, 150],⟨areaIndex (2,7,8),true,(4107/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[7, 160, 32, 25, 17, 162, 65],⟨areaIndex (3,7,8),true,(34667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 161, 33, 26, 54, 16, 144],⟨areaIndex (3,8,9),true,(29761/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[136, 3, 178, 26, 41, 59],⟨areaIndex (3,5,8),true,(122419/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[132, 39, 161, 165, 163, 67, 29],⟨areaIndex (4,7,8),true,(102181/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,4), 7,0,5, true⟩,[17, 25, 162, 32, 189, 179, 175],⟨areaIndex (0,5,7),true,(28069/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[132, 13, 163, 73, 132],⟨areaIndex (1,5,7),false,(280171/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[133, 14, 164, 74, 170, 62],⟨areaIndex (2,7,9),true,(19553/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[134, 15, 165, 75, 22, 41],⟨areaIndex (3,7,9),true,(50529/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,1, false⟩,[11, 73, 159, 163, 195, 28, 27],⟨areaIndex (0,1,7),true,(192907/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[12, 74, 160, 164, 68, 27],⟨areaIndex (0,2,7),true,(11339/62500)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[13, 75, 161, 165, 92, 155],⟨areaIndex (3,5,7),false,(60231/100000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (3,5,7),false,(60231/100000)⟩, ⟨areaIndex (0,2,7),true,(11339/62500)⟩, ⟨areaIndex (0,1,7),true,(192907/1000000)⟩,
   ⟨areaIndex (3,7,9),true,(50529/500000)⟩, ⟨areaIndex (2,7,9),true,(19553/200000)⟩, ⟨areaIndex (1,5,7),false,(280171/500000)⟩,
   ⟨areaIndex (0,5,7),true,(28069/200000)⟩, ⟨areaIndex (4,7,8),true,(102181/1000000)⟩, ⟨areaIndex (3,5,8),true,(122419/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(29761/200000)⟩, ⟨areaIndex (3,7,8),true,(34667/250000)⟩, ⟨areaIndex (2,7,8),true,(4107/40000)⟩] ++ state9

theorem steps10_checked : replayFast facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[17, 32, 4, 162, 95, 25, 69],⟨areaIndex (1,5,7),true,(374547/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[18, 33, 5, 163, 74, 172, 23],⟨areaIndex (1,7,8),true,(75157/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 34, 6, 164, 23, 69],⟨areaIndex (2,5,7),true,(2849/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[135, 22, 7, 0, 64, 159, 157],⟨areaIndex (3,4,7),true,(187331/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[136, 153, 24, 52, 65, 160, 158],⟨areaIndex (3,4,8),true,(61433/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,1, false⟩,[5, 156, 15, 13, 36, 201, 7],⟨areaIndex (0,1,8),true,(85537/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[6, 157, 16, 14, 76, 58, 7],⟨areaIndex (0,2,8),true,(30289/125000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[7, 158, 17, 15, 185, 102, 184],⟨areaIndex (1,2,8),true,(164541/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[70, 48, 157, 159, 5, 75],⟨areaIndex (2,5,8),true,(162877/1000000)⟩⟩, .regular ⟨.polynomial 38,[43, 20],⟨areaIndex (0,2,3),true,(8951/12500)⟩⟩,
   .regular ⟨.polynomial 40,[21, 161],⟨areaIndex (2,3,5),true,(28101/40000)⟩⟩, .regular ⟨.polynomial 41,[22, 162],⟨areaIndex (2,5,9),true,(28101/40000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(28101/40000)⟩, ⟨areaIndex (2,3,5),true,(28101/40000)⟩, ⟨areaIndex (0,2,3),true,(8951/12500)⟩,
   ⟨areaIndex (2,5,8),true,(162877/1000000)⟩, ⟨areaIndex (1,2,8),true,(164541/1000000)⟩, ⟨areaIndex (0,2,8),true,(30289/125000)⟩,
   ⟨areaIndex (0,1,8),true,(85537/500000)⟩, ⟨areaIndex (3,4,8),true,(61433/500000)⟩, ⟨areaIndex (3,4,7),true,(187331/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(2849/15625)⟩, ⟨areaIndex (1,7,8),true,(75157/500000)⟩, ⟨areaIndex (1,5,7),true,(374547/1000000)⟩] ++ state10

theorem steps11_checked : replayFast facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 42,[6, 199, 54],⟨areaIndex (0,1,3),true,(484531/1000000)⟩⟩, .regular ⟨.polynomial 43,[6, 56, 51],⟨areaIndex (0,2,4),true,(59237/125000)⟩⟩,
   .regular ⟨.polynomial 44,[201, 193, 23],⟨areaIndex (0,3,9),true,(66961/200000)⟩⟩, .regular ⟨.polynomial 45,[188, 184, 18],⟨areaIndex (1,3,9),true,(143529/500000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 185, 35],⟨areaIndex (1,5,9),true,(761279/1000000)⟩⟩, .regular ⟨.polynomial 1,[155, 16, 186],⟨areaIndex (5,7,9),false,(479527/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[16, 187, 58],⟨areaIndex (1,8,9),true,(175523/500000)⟩⟩, .regular ⟨.polynomial 46,[185, 181, 15],⟨areaIndex (2,3,4),true,(373331/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[58, 11, 33],⟨areaIndex (2,4,5),true,(42633/100000)⟩⟩, .regular ⟨.polynomial 77,[183, 25, 53],⟨areaIndex (2,4,9),true,(44029/125000)⟩⟩,
   .regular ⟨.polynomial 48,[30, 32, 173],⟨areaIndex (3,5,7),true,(354087/1000000)⟩⟩, .regular ⟨.polynomial 49,[36, 30, 174],⟨areaIndex (4,5,7),true,(324537/1000000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (4,5,7),true,(324537/1000000)⟩, ⟨areaIndex (3,5,7),true,(354087/1000000)⟩, ⟨areaIndex (2,4,9),true,(44029/125000)⟩,
   ⟨areaIndex (2,4,5),true,(42633/100000)⟩, ⟨areaIndex (2,3,4),true,(373331/1000000)⟩, ⟨areaIndex (1,8,9),true,(175523/500000)⟩,
   ⟨areaIndex (5,7,9),false,(479527/1000000)⟩, ⟨areaIndex (1,5,9),true,(761279/1000000)⟩, ⟨areaIndex (1,3,9),true,(143529/500000)⟩,
   ⟨areaIndex (0,3,9),true,(66961/200000)⟩, ⟨areaIndex (0,2,4),true,(59237/125000)⟩, ⟨areaIndex (0,1,3),true,(484531/1000000)⟩] ++ state11

theorem steps12_checked : replayFast facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 7,[14, 186, 10, 190, 38],⟨areaIndex (0,2,7),true,(190127/1000000)⟩⟩, .regular ⟨.polynomial 50,[203, 4, 120, 5, 118],⟨areaIndex (1,2,4),true,(245981/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 30, 188, 14, 43],⟨areaIndex (2,5,7),true,(45963/250000)⟩⟩, .regular ⟨.polynomial 51,[77, 39, 214, 16, 172],⟨areaIndex (3,5,8),true,(122487/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[206, 184, 202, 8, 121],⟨areaIndex (1,3,4),true,(289633/1000000)⟩⟩, .regular ⟨.polynomial 78,[215, 183, 56, 185, 45],⟨areaIndex (0,3,4),true,(8169/62500)⟩⟩,
   .regular ⟨.polynomial 9,[226, 18, 212, 125, 168],⟨areaIndex (0,2,5),true,(151177/1000000)⟩⟩, .regular ⟨.polynomial 54,[217, 76, 213, 187, 47],⟨areaIndex (0,3,5),true,(6453/50000)⟩⟩,
   .regular ⟨.polynomial 10,[31, 181, 15, 183, 14],⟨areaIndex (1,5,8),true,(220283/1000000)⟩⟩, .regular ⟨.polynomial 11,[6, 182, 21, 184, 15],⟨areaIndex (2,5,8),true,(2686/15625)⟩⟩,
   .regular ⟨.polynomial 55,[207, 53, 203, 11, 39],⟨areaIndex (3,7,9),true,(53759/500000)⟩⟩, .regular ⟨.polynomial 13,[210, 54, 204, 23, 173],⟨areaIndex (2,7,9),true,(97829/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (2,7,9),true,(97829/1000000)⟩, ⟨areaIndex (3,7,9),true,(53759/500000)⟩, ⟨areaIndex (2,5,8),true,(2686/15625)⟩,
   ⟨areaIndex (1,5,8),true,(220283/1000000)⟩, ⟨areaIndex (0,3,5),true,(6453/50000)⟩, ⟨areaIndex (0,2,5),true,(151177/1000000)⟩,
   ⟨areaIndex (0,3,4),true,(8169/62500)⟩, ⟨areaIndex (1,3,4),true,(289633/1000000)⟩, ⟨areaIndex (3,5,8),true,(122487/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(45963/250000)⟩, ⟨areaIndex (1,2,4),true,(245981/1000000)⟩, ⟨areaIndex (0,2,7),true,(190127/1000000)⟩] ++ state12

theorem steps13_checked : replayFast facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.polynomial 14,[20, 188, 19, 190, 60],⟨areaIndex (3,5,9),true,(139941/1000000)⟩⟩, .regular ⟨.polynomial 56,[11, 224, 208, 27, 29, 7, 184],⟨areaIndex (2,4,8),true,(33651/250000)⟩⟩,
   .regular ⟨.polynomial 79,[209, 23, 19, 8, 61, 225, 185],⟨areaIndex (4,8,9),true,(73087/500000)⟩⟩, .regular ⟨.polynomial 57,[19, 222, 195, 32, 18, 226, 132],⟨areaIndex (0,4,8),true,(106839/1000000)⟩⟩,
   .regular ⟨.polynomial 17,[20, 7, 196, 32, 29, 211, 55],⟨areaIndex (1,3,8),true,(252499/1000000)⟩⟩, .regular ⟨.polynomial 58,[18, 3, 192, 21, 13, 203, 56],⟨areaIndex (3,7,8),true,(145371/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[193, 20, 191, 204, 61, 4, 57],⟨areaIndex (7,8,9),true,(31371/250000)⟩⟩, .regular ⟨.polynomial 60,[221, 19, 217, 205, 138, 39, 136],⟨areaIndex (1,4,7),true,(111239/500000)⟩⟩,
   .regular ⟨.polynomial 61,[222, 57, 33, 215, 139, 39, 185],⟨areaIndex (2,4,8),true,(68643/500000)⟩⟩, .regular ⟨.polynomial 63,[32, 196, 4, 51, 232, 44, 45],⟨areaIndex (0,1,8),true,(191481/1000000)⟩⟩,
   .regular ⟨.polynomial 64,[36, 197, 14, 57, 15, 4, 139],⟨areaIndex (0,7,8),true,(112263/1000000)⟩⟩, .regular ⟨.polynomial 24,[27, 66, 203, 11, 26, 12, 140],⟨areaIndex (4,7,9),true,(5671/31250)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (4,7,9),true,(5671/31250)⟩, ⟨areaIndex (0,7,8),true,(112263/1000000)⟩, ⟨areaIndex (0,1,8),true,(191481/1000000)⟩,
   ⟨areaIndex (2,4,8),true,(68643/500000)⟩, ⟨areaIndex (1,4,7),true,(111239/500000)⟩, ⟨areaIndex (7,8,9),true,(31371/250000)⟩,
   ⟨areaIndex (3,7,8),true,(145371/1000000)⟩, ⟨areaIndex (1,3,8),true,(252499/1000000)⟩, ⟨areaIndex (0,4,8),true,(106839/1000000)⟩,
   ⟨areaIndex (4,8,9),true,(73087/500000)⟩, ⟨areaIndex (2,4,8),true,(33651/250000)⟩, ⟨areaIndex (3,5,9),true,(139941/1000000)⟩] ++ state13

theorem steps14_checked : replayFast facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 65,[2, 235, 7],⟨areaIndex (0,1,3),true,(26849/50000)⟩⟩, .regular ⟨.polynomial 66,[3, 9, 220],⟨areaIndex (0,1,4),true,(9783/25000)⟩⟩,
   .regular ⟨.polynomial 67,[43, 10, 5],⟨areaIndex (0,2,4),true,(486437/1000000)⟩⟩, .regular ⟨.polynomial 68,[238, 4, 9],⟨areaIndex (0,3,7),true,(175317/500000)⟩⟩,
   .regular ⟨.polynomial 69,[12, 231, 13],⟨areaIndex (0,4,9),true,(346013/1000000)⟩⟩, .regular ⟨.polynomial 28,[226, 222, 18],⟨areaIndex (1,3,9),true,(146759/500000)⟩⟩,
   .regular ⟨.polynomial 29,[225, 21, 67],⟨areaIndex (1,4,5),true,(442639/1000000)⟩⟩, .regular ⟨.polynomial 71,[11, 224, 7],⟨areaIndex (1,4,9),true,(9939/20000)⟩⟩,
   .regular ⟨.polynomial 30,[54, 225, 13],⟨areaIndex (1,8,9),true,(184399/500000)⟩⟩, .regular ⟨.polynomial 72,[12, 23, 70],⟨areaIndex (2,4,5),true,(219273/500000)⟩⟩,
   .regular ⟨.polynomial 33,[69, 22, 15],⟨areaIndex (2,8,9),true,(81497/250000)⟩⟩, .regular ⟨.polynomial 73,[210, 208, 16],⟨areaIndex (5,7,9),true,(77871/250000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (5,7,9),true,(77871/250000)⟩, ⟨areaIndex (2,8,9),true,(81497/250000)⟩, ⟨areaIndex (2,4,5),true,(219273/500000)⟩,
   ⟨areaIndex (1,8,9),true,(184399/500000)⟩, ⟨areaIndex (1,4,9),true,(9939/20000)⟩, ⟨areaIndex (1,4,5),true,(442639/1000000)⟩,
   ⟨areaIndex (1,3,9),true,(146759/500000)⟩, ⟨areaIndex (0,4,9),true,(346013/1000000)⟩, ⟨areaIndex (0,3,7),true,(175317/500000)⟩,
   ⟨areaIndex (0,2,4),true,(486437/1000000)⟩, ⟨areaIndex (0,1,4),true,(9783/25000)⟩, ⟨areaIndex (0,1,3),true,(26849/50000)⟩] ++ state14

theorem steps15_checked : replayFast facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 74,[31],⟨areaIndex (0,1,4),false,(710367/1000000)⟩⟩, .regular ⟨.polynomial 74,[11],⟨areaIndex (1,3,4),false,(15217/25000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(280727/500000)⟩⟩, .regular ⟨.polynomial 35,[51],⟨areaIndex (4,5,9),false,(11899/40000)⟩⟩,
   .regular ⟨.polynomial 75,[44],⟨areaIndex (2,4,5),false,(626669/1000000)⟩⟩, .regular ⟨.polynomial 75,[7],⟨areaIndex (2,3,4),false,(280727/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[213, 25, 253, 20, 252, 11, 222],⟨areaIndex (4,5,8),true,(66219/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[6, 238, 27, 21, 57, 245, 47],⟨areaIndex (2,3,8),true,(22603/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[7, 239, 28, 22, 43, 245, 230],⟨areaIndex (2,7,8),true,(21143/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[8, 240, 29, 23, 17, 242, 65],⟨areaIndex (3,7,8),true,(38039/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[9, 241, 30, 24, 55, 16, 224],⟨areaIndex (3,8,9),true,(77407/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[216, 3, 258, 64, 39, 60],⟨areaIndex (3,5,8),true,(31441/250000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(31441/250000)⟩, ⟨areaIndex (3,8,9),true,(77407/500000)⟩, ⟨areaIndex (3,7,8),true,(38039/250000)⟩,
   ⟨areaIndex (2,7,8),true,(21143/200000)⟩, ⟨areaIndex (2,3,8),true,(22603/62500)⟩, ⟨areaIndex (4,5,8),true,(66219/500000)⟩,
   ⟨areaIndex (2,3,4),false,(280727/500000)⟩, ⟨areaIndex (2,4,5),false,(626669/1000000)⟩, ⟨areaIndex (4,5,9),false,(11899/40000)⟩,
   ⟨areaIndex (2,4,9),false,(280727/500000)⟩, ⟨areaIndex (1,3,4),false,(15217/25000)⟩, ⟨areaIndex (0,1,4),false,(710367/1000000)⟩] ++ state15

theorem steps16_checked : replayFast facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[212, 37, 241, 245, 243, 67, 33],⟨areaIndex (4,7,8),true,(104239/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[211, 13, 242, 72, 211],⟨areaIndex (1,5,7),false,(54259/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[212, 14, 243, 73, 249, 62],⟨areaIndex (2,7,9),true,(24893/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,3,9, true⟩,[213, 15, 244, 74, 21, 38],⟨areaIndex (3,7,9),true,(110277/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 72, 238, 242, 66, 25],⟨areaIndex (0,2,7),true,(99593/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 73, 239, 243, 170, 233],⟨areaIndex (3,5,7),false,(295561/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[15, 30, 3, 240, 173, 23, 61],⟨areaIndex (1,5,7),true,(193953/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[16, 31, 4, 241, 71, 250, 22],⟨areaIndex (1,7,8),true,(80903/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[17, 32, 5, 242, 22, 68],⟨areaIndex (2,5,7),true,(194141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[213, 21, 6, 0, 61, 237, 235],⟨areaIndex (3,4,7),true,(200053/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[214, 231, 23, 48, 62, 238, 236],⟨areaIndex (3,4,8),true,(62481/500000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[5, 234, 13, 11, 73, 52, 6],⟨areaIndex (0,2,8),true,(125133/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(125133/500000)⟩, ⟨areaIndex (3,4,8),true,(62481/500000)⟩, ⟨areaIndex (3,4,7),true,(200053/1000000)⟩,
   ⟨areaIndex (2,5,7),true,(194141/1000000)⟩, ⟨areaIndex (1,7,8),true,(80903/500000)⟩, ⟨areaIndex (1,5,7),true,(193953/500000)⟩,
   ⟨areaIndex (3,5,7),false,(295561/500000)⟩, ⟨areaIndex (0,2,7),true,(99593/500000)⟩, ⟨areaIndex (3,7,9),true,(110277/1000000)⟩,
   ⟨areaIndex (2,7,9),true,(24893/250000)⟩, ⟨areaIndex (1,5,7),false,(54259/100000)⟩, ⟨areaIndex (4,7,8),true,(104239/1000000)⟩] ++ state16

theorem steps17_checked : replayFast facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[6, 235, 14, 12, 262, 179, 261],⟨areaIndex (1,2,8),true,(170139/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[67, 42, 234, 236, 6, 68],⟨areaIndex (1,5,8),true,(111437/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[68, 43, 235, 237, 5, 74],⟨areaIndex (2,5,8),true,(1739/10000)⟩⟩, .regular ⟨.polynomial 38,[40, 18],⟨areaIndex (0,2,3),true,(181207/250000)⟩⟩,
   .regular ⟨.polynomial 40,[19, 239],⟨areaIndex (2,3,5),true,(141113/200000)⟩⟩, .regular ⟨.polynomial 41,[20, 240],⟨areaIndex (2,5,9),true,(141113/200000)⟩⟩,
   .regular ⟨.polynomial 43,[6, 50, 45],⟨areaIndex (0,2,4),true,(494391/1000000)⟩⟩, .regular ⟨.polynomial 44,[278, 270, 20],⟨areaIndex (0,3,9),true,(170407/500000)⟩⟩,
   .regular ⟨.polynomial 45,[265, 261, 16],⟨areaIndex (1,3,9),true,(296277/1000000)⟩⟩, .regular ⟨.polynomial 80,[264, 7, 26],⟨areaIndex (1,4,5),true,(56039/125000)⟩⟩,
   .regular ⟨.polynomial 1,[15, 263, 34],⟨areaIndex (1,5,9),true,(79239/100000)⟩⟩, .regular ⟨.polynomial 1,[233, 16, 264],⟨areaIndex (5,7,9),false,(58271/125000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (5,7,9),false,(58271/125000)⟩, ⟨areaIndex (1,5,9),true,(79239/100000)⟩, ⟨areaIndex (1,4,5),true,(56039/125000)⟩,
   ⟨areaIndex (1,3,9),true,(296277/1000000)⟩, ⟨areaIndex (0,3,9),true,(170407/500000)⟩, ⟨areaIndex (0,2,4),true,(494391/1000000)⟩,
   ⟨areaIndex (2,5,9),true,(141113/200000)⟩, ⟨areaIndex (2,3,5),true,(141113/200000)⟩, ⟨areaIndex (0,2,3),true,(181207/250000)⟩,
   ⟨areaIndex (2,5,8),true,(1739/10000)⟩, ⟨areaIndex (1,5,8),true,(111437/500000)⟩, ⟨areaIndex (1,2,8),true,(170139/1000000)⟩] ++ state17

theorem steps18_checked : replayFast facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 76,[16, 265, 53],⟨areaIndex (1,8,9),true,(38029/100000)⟩⟩, .regular ⟨.polynomial 46,[263, 259, 15],⟨areaIndex (2,3,4),true,(386053/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[53, 11, 31],⟨areaIndex (2,4,5),true,(55453/125000)⟩⟩, .regular ⟨.polynomial 77,[261, 24, 51],⟨areaIndex (2,4,9),true,(93511/250000)⟩⟩,
   .regular ⟨.polynomial 48,[28, 30, 251],⟨areaIndex (3,5,7),true,(9273/25000)⟩⟩, .regular ⟨.polynomial 49,[34, 28, 252],⟨areaIndex (4,5,7),true,(329677/1000000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 264, 11, 268, 36],⟨areaIndex (0,2,7),true,(201953/1000000)⟩⟩, .regular ⟨.polynomial 50,[281, 4, 198, 5, 196],⟨areaIndex (1,2,4),true,(127607/500000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 29, 266, 14, 41],⟨areaIndex (2,5,7),true,(39109/200000)⟩⟩, .regular ⟨.polynomial 51,[73, 37, 292, 16, 250],⟨areaIndex (3,5,8),true,(63041/500000)⟩⟩,
   .regular ⟨.polynomial 81,[280, 260, 13, 262, 44],⟨areaIndex (3,5,9),true,(1777/12500)⟩⟩, .regular ⟨.polynomial 78,[293, 261, 54, 263, 43],⟨areaIndex (0,3,4),true,(137249/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (0,3,4),true,(137249/1000000)⟩, ⟨areaIndex (3,5,9),true,(1777/12500)⟩, ⟨areaIndex (3,5,8),true,(63041/500000)⟩,
   ⟨areaIndex (2,5,7),true,(39109/200000)⟩, ⟨areaIndex (1,2,4),true,(127607/500000)⟩, ⟨areaIndex (0,2,7),true,(201953/1000000)⟩,
   ⟨areaIndex (4,5,7),true,(329677/1000000)⟩, ⟨areaIndex (3,5,7),true,(9273/25000)⟩, ⟨areaIndex (2,4,9),true,(93511/250000)⟩,
   ⟨areaIndex (2,4,5),true,(55453/125000)⟩, ⟨areaIndex (2,3,4),true,(386053/1000000)⟩, ⟨areaIndex (1,8,9),true,(38029/100000)⟩] ++ state18

theorem steps19_checked : replayFast facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.polynomial 82,[4, 264, 14, 10, 43],⟨areaIndex (1,3,4),true,(78513/250000)⟩⟩, .regular ⟨.polynomial 9,[305, 19, 291, 204, 247],⟨areaIndex (0,2,5),true,(6059/40000)⟩⟩,
   .regular ⟨.polynomial 53,[306, 50, 292, 31, 248],⟨areaIndex (0,5,7),true,(7243/50000)⟩⟩, .regular ⟨.polynomial 54,[297, 4, 293, 267, 47],⟨areaIndex (0,3,5),true,(131667/1000000)⟩⟩,
   .regular ⟨.polynomial 10,[33, 261, 17, 263, 16],⟨areaIndex (1,5,8),true,(235467/1000000)⟩⟩, .regular ⟨.polynomial 11,[8, 262, 23, 264, 17],⟨areaIndex (2,5,8),true,(17977/100000)⟩⟩,
   .regular ⟨.polynomial 83,[36, 50, 270, 54, 12],⟨areaIndex (3,5,9),false,(89103/200000)⟩⟩, .regular ⟨.polynomial 55,[288, 55, 284, 14, 41],⟨areaIndex (3,7,9),true,(29241/250000)⟩⟩,
   .regular ⟨.polynomial 13,[291, 56, 285, 26, 254],⟨areaIndex (2,7,9),true,(99871/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 304, 288, 29, 32, 9, 264],⟨areaIndex (2,4,8),true,(13887/100000)⟩⟩,
   .regular ⟨.polynomial 79,[289, 26, 21, 10, 62, 305, 265],⟨areaIndex (4,8,9),true,(31561/200000)⟩⟩, .regular ⟨.polynomial 57,[21, 302, 275, 35, 20, 306, 212],⟨areaIndex (0,4,8),true,(27683/250000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (0,4,8),true,(27683/250000)⟩, ⟨areaIndex (4,8,9),true,(31561/200000)⟩, ⟨areaIndex (2,4,8),true,(13887/100000)⟩,
   ⟨areaIndex (2,7,9),true,(99871/1000000)⟩, ⟨areaIndex (3,7,9),true,(29241/250000)⟩, ⟨areaIndex (3,5,9),false,(89103/200000)⟩,
   ⟨areaIndex (2,5,8),true,(17977/100000)⟩, ⟨areaIndex (1,5,8),true,(235467/1000000)⟩, ⟨areaIndex (0,3,5),true,(131667/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(7243/50000)⟩, ⟨areaIndex (0,2,5),true,(6059/40000)⟩, ⟨areaIndex (1,3,4),true,(78513/250000)⟩] ++ state19

theorem steps20_checked : replayFast facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 17,[22, 7, 276, 35, 31, 291, 55],⟨areaIndex (1,3,8),true,(137507/500000)⟩⟩, .regular ⟨.polynomial 84,[10, 3, 272, 30, 304, 283, 56],⟨areaIndex (0,7,8),true,(14909/125000)⟩⟩,
   .regular ⟨.polynomial 58,[21, 4, 273, 24, 16, 284, 57],⟨areaIndex (3,7,8),true,(79099/500000)⟩⟩, .regular ⟨.polynomial 59,[274, 23, 272, 285, 63, 5, 58],⟨areaIndex (7,8,9),true,(27667/200000)⟩⟩,
   .regular ⟨.polynomial 60,[302, 22, 298, 286, 219, 42, 217],⟨areaIndex (1,4,7),true,(56993/250000)⟩⟩, .regular ⟨.polynomial 61,[303, 58, 36, 296, 220, 42, 266],⟨areaIndex (2,4,8),true,(69517/500000)⟩⟩,
   .regular ⟨.polynomial 63,[77, 277, 5, 15, 313, 47, 48],⟨areaIndex (0,1,8),true,(42581/200000)⟩⟩, .regular ⟨.polynomial 24,[29, 67, 283, 10, 28, 11, 220],⟨areaIndex (4,7,9),true,(200027/1000000)⟩⟩,
   .regular ⟨.polynomial 65,[1, 315, 7],⟨areaIndex (0,1,3),true,(580919/1000000)⟩⟩, .regular ⟨.polynomial 67,[45, 9, 3],⟨areaIndex (0,2,4),true,(7813/15625)⟩⟩,
   .regular ⟨.polynomial 68,[317, 8, 7],⟨areaIndex (0,3,7),true,(37047/100000)⟩⟩, .regular ⟨.polynomial 69,[11, 310, 12],⟨areaIndex (0,4,9),true,(361537/1000000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (0,4,9),true,(361537/1000000)⟩, ⟨areaIndex (0,3,7),true,(37047/100000)⟩, ⟨areaIndex (0,2,4),true,(7813/15625)⟩,
   ⟨areaIndex (0,1,3),true,(580919/1000000)⟩, ⟨areaIndex (4,7,9),true,(200027/1000000)⟩, ⟨areaIndex (0,1,8),true,(42581/200000)⟩,
   ⟨areaIndex (2,4,8),true,(69517/500000)⟩, ⟨areaIndex (1,4,7),true,(56993/250000)⟩, ⟨areaIndex (7,8,9),true,(27667/200000)⟩,
   ⟨areaIndex (3,7,8),true,(79099/500000)⟩, ⟨areaIndex (0,7,8),true,(14909/125000)⟩, ⟨areaIndex (1,3,8),true,(137507/500000)⟩] ++ state20

theorem steps21_checked : replayFast facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 28,[305, 301, 16],⟨areaIndex (1,3,9),true,(75741/250000)⟩⟩, .regular ⟨.polynomial 29,[304, 20, 66],⟨areaIndex (1,4,5),true,(92181/200000)⟩⟩,
   .regular ⟨.polynomial 71,[9, 303, 6],⟨areaIndex (1,4,9),true,(520999/1000000)⟩⟩, .regular ⟨.polynomial 30,[55, 304, 11],⟨areaIndex (1,8,9),true,(393141/1000000)⟩⟩,
   .regular ⟨.polynomial 72,[10, 22, 69],⟨areaIndex (2,4,5),true,(225621/500000)⟩⟩, .regular ⟨.polynomial 32,[299, 20, 9],⟨areaIndex (2,4,9),true,(196449/500000)⟩⟩,
   .regular ⟨.polynomial 33,[69, 21, 14],⟨areaIndex (2,8,9),true,(343921/1000000)⟩⟩, .regular ⟨.polynomial 73,[290, 288, 15],⟨areaIndex (5,7,9),true,(64867/200000)⟩⟩,
   .regular ⟨.polynomial 74,[31],⟨areaIndex (0,1,4),false,(171487/250000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(274379/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(303551/500000)⟩⟩, .regular ⟨.polynomial 35,[53],⟨areaIndex (4,5,9),false,(58887/200000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(58887/200000)⟩, ⟨areaIndex (2,4,5),false,(303551/500000)⟩, ⟨areaIndex (2,4,9),false,(274379/500000)⟩,
   ⟨areaIndex (0,1,4),false,(171487/250000)⟩, ⟨areaIndex (5,7,9),true,(64867/200000)⟩, ⟨areaIndex (2,8,9),true,(343921/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(196449/500000)⟩, ⟨areaIndex (2,4,5),true,(225621/500000)⟩, ⟨areaIndex (1,8,9),true,(393141/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(520999/1000000)⟩, ⟨areaIndex (1,4,5),true,(92181/200000)⟩, ⟨areaIndex (1,3,9),true,(75741/250000)⟩] ++ state21

theorem steps22_checked : replayFast facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.polynomial 75,[7],⟨areaIndex (2,3,4),false,(274379/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[292, 24, 332, 18, 331, 11, 301],⟨areaIndex (4,5,8),true,(134499/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[5, 317, 26, 19, 58, 324, 48],⟨areaIndex (2,3,8),true,(5823/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[6, 318, 27, 20, 44, 324, 309],⟨areaIndex (2,7,8),true,(107771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[7, 319, 28, 21, 17, 321, 66],⟨areaIndex (3,7,8),true,(81923/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[8, 320, 29, 22, 57, 16, 303],⟨areaIndex (3,8,9),true,(40123/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[295, 3, 337, 66, 38, 61],⟨areaIndex (3,5,8),true,(12877/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[291, 35, 320, 324, 322, 68, 32],⟨areaIndex (4,7,8),true,(106097/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[290, 12, 321, 73, 290],⟨areaIndex (1,5,7),false,(529739/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,9, true⟩,[291, 13, 322, 74, 291],⟨areaIndex (1,7,9),false,(234833/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[292, 14, 323, 75, 329, 64],⟨areaIndex (2,7,9),true,(101133/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 73, 317, 321, 67, 25],⟨areaIndex (0,2,7),true,(207581/1000000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(207581/1000000)⟩, ⟨areaIndex (2,7,9),true,(101133/1000000)⟩, ⟨areaIndex (1,7,9),false,(234833/1000000)⟩,
   ⟨areaIndex (1,5,7),false,(529739/1000000)⟩, ⟨areaIndex (4,7,8),true,(106097/1000000)⟩, ⟨areaIndex (3,5,8),true,(12877/100000)⟩,
   ⟨areaIndex (3,8,9),true,(40123/250000)⟩, ⟨areaIndex (3,7,8),true,(81923/500000)⟩, ⟨areaIndex (2,7,8),true,(107771/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(5823/15625)⟩, ⟨areaIndex (4,5,8),true,(134499/1000000)⟩, ⟨areaIndex (2,3,4),false,(274379/500000)⟩] ++ state22

theorem steps23_checked : replayFast facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,4, true⟩,[11, 74, 318, 322, 11],⟨areaIndex (3,4,7),false,(181379/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[12, 75, 319, 323, 250, 313],⟨areaIndex (3,5,7),false,(291907/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[13, 76, 320, 324, 16, 312],⟨areaIndex (4,7,9),false,(346997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[17, 31, 4, 321, 254, 25, 64],⟨areaIndex (1,5,7),true,(39953/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[18, 32, 5, 322, 75, 331, 24],⟨areaIndex (1,7,8),true,(171983/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[19, 33, 6, 323, 24, 71],⟨areaIndex (2,5,7),true,(12671/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[20, 34, 7, 324, 19, 18],⟨areaIndex (4,5,7),false,(110557/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[295, 23, 8, 1, 65, 319, 317],⟨areaIndex (3,4,7),true,(26191/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[296, 24, 9, 2, 299, 49],⟨areaIndex (3,7,9),false,(167493/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[297, 314, 26, 51, 67, 321, 319],⟨areaIndex (3,4,8),true,(126413/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 317, 17, 15, 78, 56, 10],⟨areaIndex (0,2,8),true,(255183/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 318, 18, 16, 345, 262, 344],⟨areaIndex (1,2,8),true,(174829/1000000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(174829/1000000)⟩, ⟨areaIndex (0,2,8),true,(255183/1000000)⟩, ⟨areaIndex (3,4,8),true,(126413/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(167493/500000)⟩, ⟨areaIndex (3,4,7),true,(26191/125000)⟩, ⟨areaIndex (4,5,7),false,(110557/250000)⟩,
   ⟨areaIndex (2,5,7),true,(12671/62500)⟩, ⟨areaIndex (1,7,8),true,(171983/1000000)⟩, ⟨areaIndex (1,5,7),true,(39953/100000)⟩,
   ⟨areaIndex (4,7,9),false,(346997/1000000)⟩, ⟨areaIndex (3,5,7),false,(291907/500000)⟩, ⟨areaIndex (3,4,7),false,(181379/500000)⟩] ++ state23

theorem steps24_checked : replayFast facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 319, 16, 22, 24, 9],⟨areaIndex (4,8,9),false,(130707/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[73, 45, 318, 320, 9, 74],⟨areaIndex (1,5,8),true,(118893/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[74, 46, 319, 321, 308, 16],⟨areaIndex (1,8,9),false,(308021/500000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[75, 47, 320, 322, 9, 81],⟨areaIndex (2,5,8),true,(36241/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[76, 48, 321, 323, 57, 7],⟨areaIndex (3,8,9),false,(66917/200000)⟩⟩, .regular ⟨.polynomial 38,[51, 25],⟨areaIndex (0,2,3),true,(733893/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 325],⟨areaIndex (2,3,5),true,(707621/1000000)⟩⟩, .regular ⟨.polynomial 41,[27, 326],⟨areaIndex (2,5,9),true,(707621/1000000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 56, 50],⟨areaIndex (0,2,4),true,(504949/1000000)⟩⟩, .regular ⟨.polynomial 44,[364, 356, 27],⟨areaIndex (0,3,9),true,(86623/250000)⟩⟩,
   .regular ⟨.polynomial 85,[57, 8, 27],⟨areaIndex (1,3,5),true,(64157/100000)⟩⟩, .regular ⟨.polynomial 80,[350, 9, 33],⟨areaIndex (1,4,5),true,(93057/200000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(93057/200000)⟩, ⟨areaIndex (1,3,5),true,(64157/100000)⟩, ⟨areaIndex (0,3,9),true,(86623/250000)⟩,
   ⟨areaIndex (0,2,4),true,(504949/1000000)⟩, ⟨areaIndex (2,5,9),true,(707621/1000000)⟩, ⟨areaIndex (2,3,5),true,(707621/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(733893/1000000)⟩, ⟨areaIndex (3,8,9),false,(66917/200000)⟩, ⟨areaIndex (2,5,8),true,(36241/200000)⟩,
   ⟨areaIndex (1,8,9),false,(308021/500000)⟩, ⟨areaIndex (1,5,8),true,(118893/500000)⟩, ⟨areaIndex (4,8,9),false,(130707/500000)⟩] ++ state24

theorem steps25_checked : replayFast facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.polynomial 1,[20, 349, 40],⟨areaIndex (1,5,9),true,(163373/200000)⟩⟩, .regular ⟨.polynomial 1,[319, 21, 350],⟨areaIndex (5,7,9),false,(28409/62500)⟩⟩,
   .regular ⟨.polynomial 76,[21, 351, 58],⟨areaIndex (1,8,9),true,(201659/500000)⟩⟩, .regular ⟨.polynomial 46,[349, 345, 19],⟨areaIndex (2,3,4),true,(49441/125000)⟩⟩,
   .regular ⟨.polynomial 47,[58, 12, 38],⟨areaIndex (2,4,5),true,(227369/500000)⟩⟩, .regular ⟨.polynomial 77,[347, 30, 57],⟨areaIndex (2,4,9),true,(4927/12500)⟩⟩,
   .regular ⟨.polynomial 48,[35, 37, 337],⟨areaIndex (3,5,7),true,(24101/62500)⟩⟩, .regular ⟨.polynomial 49,[41, 35, 338],⟨areaIndex (4,5,7),true,(83399/250000)⟩⟩,
   .regular ⟨.polynomial 7,[14, 350, 11, 354, 43],⟨areaIndex (0,2,7),true,(209951/1000000)⟩⟩, .regular ⟨.polynomial 50,[367, 4, 284, 5, 282],⟨areaIndex (1,2,4),true,(65387/250000)⟩⟩,
   .regular ⟨.polynomial 8,[5, 35, 352, 14, 48],⟨areaIndex (2,5,7),true,(12733/62500)⟩⟩, .regular ⟨.polynomial 51,[79, 44, 378, 16, 336],⟨areaIndex (3,5,8),true,(25797/200000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(25797/200000)⟩, ⟨areaIndex (2,5,7),true,(12733/62500)⟩, ⟨areaIndex (1,2,4),true,(65387/250000)⟩,
   ⟨areaIndex (0,2,7),true,(209951/1000000)⟩, ⟨areaIndex (4,5,7),true,(83399/250000)⟩, ⟨areaIndex (3,5,7),true,(24101/62500)⟩,
   ⟨areaIndex (2,4,9),true,(4927/12500)⟩, ⟨areaIndex (2,4,5),true,(227369/500000)⟩, ⟨areaIndex (2,3,4),true,(49441/125000)⟩,
   ⟨areaIndex (1,8,9),true,(201659/500000)⟩, ⟨areaIndex (5,7,9),false,(28409/62500)⟩, ⟨areaIndex (1,5,9),true,(163373/200000)⟩] ++ state25

theorem steps26_checked : replayFast facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 78,[378, 346, 60, 348, 48],⟨areaIndex (0,3,4),true,(143569/1000000)⟩⟩, .regular ⟨.polynomial 82,[3, 349, 13, 9, 50],⟨areaIndex (1,3,4),true,(343199/1000000)⟩⟩,
   .regular ⟨.polynomial 86,[37, 50, 350, 66, 6],⟨areaIndex (3,4,9),false,(264411/1000000)⟩⟩, .regular ⟨.polynomial 9,[391, 19, 377, 290, 333],⟨areaIndex (0,2,5),true,(151677/1000000)⟩⟩,
   .regular ⟨.polynomial 53,[392, 56, 378, 36, 334],⟨areaIndex (0,5,7),true,(149547/1000000)⟩⟩, .regular ⟨.polynomial 10,[37, 346, 16, 348, 15],⟨areaIndex (1,5,8),true,(1991/8000)⟩⟩,
   .regular ⟨.polynomial 11,[7, 347, 22, 349, 16],⟨areaIndex (2,5,8),true,(93231/500000)⟩⟩, .regular ⟨.polynomial 83,[41, 55, 355, 59, 11],⟨areaIndex (3,5,9),false,(212431/500000)⟩⟩,
   .regular ⟨.polynomial 87,[373, 9, 40, 366, 42],⟨areaIndex (1,2,7),true,(96097/1000000)⟩⟩, .regular ⟨.polynomial 55,[374, 61, 370, 14, 48],⟨areaIndex (3,7,9),true,(124637/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[377, 62, 371, 26, 340],⟨areaIndex (2,7,9),true,(20267/200000)⟩⟩, .regular ⟨.polynomial 56,[13, 390, 374, 29, 35, 10, 350],⟨areaIndex (2,4,8),true,(17841/125000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(17841/125000)⟩, ⟨areaIndex (2,7,9),true,(20267/200000)⟩, ⟨areaIndex (3,7,9),true,(124637/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(96097/1000000)⟩, ⟨areaIndex (3,5,9),false,(212431/500000)⟩, ⟨areaIndex (2,5,8),true,(93231/500000)⟩,
   ⟨areaIndex (1,5,8),true,(1991/8000)⟩, ⟨areaIndex (0,5,7),true,(149547/1000000)⟩, ⟨areaIndex (0,2,5),true,(151677/1000000)⟩,
   ⟨areaIndex (3,4,9),false,(264411/1000000)⟩, ⟨areaIndex (1,3,4),true,(343199/1000000)⟩, ⟨areaIndex (0,3,4),true,(143569/1000000)⟩] ++ state26

theorem steps27_checked : replayFast facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 79,[375, 26, 21, 11, 69, 391, 351],⟨areaIndex (4,8,9),true,(168083/1000000)⟩⟩, .regular ⟨.polynomial 57,[21, 388, 361, 38, 20, 392, 298],⟨areaIndex (0,4,8),true,(28337/250000)⟩⟩,
   .regular ⟨.polynomial 88,[393, 71, 385, 12, 28, 377, 65],⟨areaIndex (3,8,9),true,(164143/1000000)⟩⟩, .regular ⟨.polynomial 17,[23, 9, 363, 39, 32, 378, 64],⟨areaIndex (1,3,8),true,(148661/500000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 4, 359, 31, 391, 370, 65],⟨areaIndex (0,7,8),true,(25351/200000)⟩⟩, .regular ⟨.polynomial 89,[49, 5, 360, 19, 11, 371, 66],⟨areaIndex (1,7,8),true,(86059/500000)⟩⟩,
   .regular ⟨.polynomial 58,[23, 6, 361, 26, 18, 372, 67],⟨areaIndex (3,7,8),true,(34201/200000)⟩⟩, .regular ⟨.polynomial 59,[362, 25, 360, 373, 71, 7, 68],⟨areaIndex (7,8,9),true,(37719/250000)⟩⟩,
   .regular ⟨.polynomial 60,[390, 24, 33, 374, 307, 48, 305],⟨areaIndex (1,4,7),true,(58213/250000)⟩⟩, .regular ⟨.polynomial 63,[84, 364, 5, 16, 400, 53, 55],⟨areaIndex (0,1,8),true,(232343/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 74, 370, 11, 29, 12, 307],⟨areaIndex (4,7,9),true,(53579/250000)⟩⟩, .regular ⟨.polynomial 90,[22, 364, 371, 394, 401, 8, 46],⟨areaIndex (0,3,5),true,(35639/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(35639/250000)⟩, ⟨areaIndex (4,7,9),true,(53579/250000)⟩, ⟨areaIndex (0,1,8),true,(232343/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(58213/250000)⟩, ⟨areaIndex (7,8,9),true,(37719/250000)⟩, ⟨areaIndex (3,7,8),true,(34201/200000)⟩,
   ⟨areaIndex (1,7,8),true,(86059/500000)⟩, ⟨areaIndex (0,7,8),true,(25351/200000)⟩, ⟨areaIndex (1,3,8),true,(148661/500000)⟩,
   ⟨areaIndex (3,8,9),true,(164143/1000000)⟩, ⟨areaIndex (0,4,8),true,(28337/250000)⟩, ⟨areaIndex (4,8,9),true,(168083/1000000)⟩] ++ state27

theorem steps28_checked : replayFast facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.polynomial 65,[2, 403, 8],⟨areaIndex (0,1,3),true,(124533/200000)⟩⟩, .regular ⟨.polynomial 66,[3, 11, 388],⟨areaIndex (0,1,4),true,(438691/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[51, 12, 14],⟨areaIndex (0,2,4),true,(511259/1000000)⟩⟩, .regular ⟨.polynomial 68,[406, 10, 8],⟨areaIndex (0,3,7),true,(9769/25000)⟩⟩,
   .regular ⟨.polynomial 26,[407, 399, 13],⟨areaIndex (0,3,9),true,(350143/1000000)⟩⟩, .regular ⟨.polynomial 69,[15, 400, 16],⟨areaIndex (0,4,9),true,(374431/1000000)⟩⟩,
   .regular ⟨.polynomial 91,[21, 395, 388],⟨areaIndex (1,2,3),true,(282097/1000000)⟩⟩, .regular ⟨.polynomial 28,[396, 392, 21],⟨areaIndex (1,3,9),true,(310637/1000000)⟩⟩,
   .regular ⟨.polynomial 92,[16, 53, 51],⟨areaIndex (1,3,9),false,(130661/200000)⟩⟩, .regular ⟨.polynomial 29,[396, 27, 79],⟨areaIndex (1,4,5),true,(238187/500000)⟩⟩,
   .regular ⟨.polynomial 71,[13, 395, 11],⟨areaIndex (1,4,9),true,(67521/125000)⟩⟩, .regular ⟨.polynomial 30,[17, 396, 15],⟨areaIndex (1,8,9),true,(207997/500000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (1,8,9),true,(207997/500000)⟩, ⟨areaIndex (1,4,9),true,(67521/125000)⟩, ⟨areaIndex (1,4,5),true,(238187/500000)⟩,
   ⟨areaIndex (1,3,9),false,(130661/200000)⟩, ⟨areaIndex (1,3,9),true,(310637/1000000)⟩, ⟨areaIndex (1,2,3),true,(282097/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(374431/1000000)⟩, ⟨areaIndex (0,3,9),true,(350143/1000000)⟩, ⟨areaIndex (0,3,7),true,(9769/25000)⟩,
   ⟨areaIndex (0,2,4),true,(511259/1000000)⟩, ⟨areaIndex (0,1,4),true,(438691/1000000)⟩, ⟨areaIndex (0,1,3),true,(124533/200000)⟩] ++ state28

theorem steps29_checked : replayFast facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 93,[44, 86, 33],⟨areaIndex (2,3,9),false,(417641/1000000)⟩⟩, .regular ⟨.polynomial 72,[25, 30, 83],⟨areaIndex (2,4,5),true,(463689/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[392, 27, 15],⟨areaIndex (2,4,9),true,(408651/1000000)⟩⟩, .regular ⟨.polynomial 33,[83, 28, 19],⟨areaIndex (2,8,9),true,(179991/500000)⟩⟩,
   .regular ⟨.polynomial 73,[383, 381, 20],⟨areaIndex (5,7,9),true,(84219/250000)⟩⟩, .regular ⟨.polynomial 74,[39],⟨areaIndex (0,1,4),false,(656801/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[16],⟨areaIndex (1,3,4),false,(561309/1000000)⟩⟩, .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,9),false,(536311/1000000)⟩⟩,
   .regular ⟨.polynomial 34,[5],⟨areaIndex (2,4,5),false,(591349/1000000)⟩⟩, .regular ⟨.polynomial 35,[61],⟨areaIndex (4,5,9),false,(292379/1000000)⟩⟩,
   .support 94 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [50, 56] ⟨areaIndex (4,5,9),true,(185371/1000000)⟩, .regular ⟨.polynomial 36,[16],⟨areaIndex (1,2,5),true,(282097/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (1,2,5),true,(282097/1000000)⟩, ⟨areaIndex (4,5,9),true,(185371/1000000)⟩, ⟨areaIndex (4,5,9),false,(292379/1000000)⟩,
   ⟨areaIndex (2,4,5),false,(591349/1000000)⟩, ⟨areaIndex (2,4,9),false,(536311/1000000)⟩, ⟨areaIndex (1,3,4),false,(561309/1000000)⟩,
   ⟨areaIndex (0,1,4),false,(656801/1000000)⟩, ⟨areaIndex (5,7,9),true,(84219/250000)⟩, ⟨areaIndex (2,8,9),true,(179991/500000)⟩,
   ⟨areaIndex (2,4,9),true,(408651/1000000)⟩, ⟨areaIndex (2,4,5),true,(463689/1000000)⟩, ⟨areaIndex (2,3,9),false,(417641/1000000)⟩] ++ state29

theorem steps30_checked : replayFast facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 75,[10],⟨areaIndex (2,3,4),false,(536311/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[388, 33, 428, 27, 427, 15, 397],⟨areaIndex (4,5,8),true,(34061/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[8, 413, 36, 28, 68, 19, 58],⟨areaIndex (2,3,8),true,(77239/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[9, 414, 37, 29, 54, 42, 405],⟨areaIndex (2,7,8),true,(55047/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[10, 415, 38, 30, 24, 417, 80],⟨areaIndex (3,7,8),true,(176383/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,9, true⟩,[11, 416, 39, 31, 24, 21, 399],⟨areaIndex (3,8,9),true,(166969/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[391, 3, 433, 79, 30, 71],⟨areaIndex (3,5,8),true,(67853/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[22, 45, 416, 420, 418, 81, 42],⟨areaIndex (4,7,8),true,(27111/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[386, 15, 417, 88, 386],⟨areaIndex (1,5,7),false,(258599/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,9, true⟩,[387, 16, 418, 89, 387],⟨areaIndex (1,7,9),false,(52667/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[388, 17, 419, 90, 425, 74],⟨areaIndex (2,7,9),true,(51283/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[10, 87, 413, 417, 77, 32],⟨areaIndex (0,2,7),true,(215917/1000000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(215917/1000000)⟩, ⟨areaIndex (2,7,9),true,(51283/500000)⟩, ⟨areaIndex (1,7,9),false,(52667/250000)⟩,
   ⟨areaIndex (1,5,7),false,(258599/500000)⟩, ⟨areaIndex (4,7,8),true,(27111/250000)⟩, ⟨areaIndex (3,5,8),true,(67853/500000)⟩,
   ⟨areaIndex (3,8,9),true,(166969/1000000)⟩, ⟨areaIndex (3,7,8),true,(176383/1000000)⟩, ⟨areaIndex (2,7,8),true,(55047/500000)⟩,
   ⟨areaIndex (2,3,8),true,(77239/200000)⟩, ⟨areaIndex (4,5,8),true,(34061/250000)⟩, ⟨areaIndex (2,3,4),false,(536311/1000000)⟩] ++ state30

theorem steps31_checked : replayFast facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[11, 88, 414, 418, 345, 408],⟨areaIndex (3,5,7),false,(288157/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[12, 89, 415, 419, 17, 407],⟨areaIndex (4,7,9),false,(66837/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[347, 7, 55, 11, 31, 14],⟨areaIndex (1,2,8),true,(44527/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[19, 40, 4, 417, 15, 29, 74],⟨areaIndex (1,5,7),true,(411983/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[20, 41, 5, 418, 1, 427, 28],⟨areaIndex (1,7,8),true,(183019/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[21, 42, 6, 419, 27, 81],⟨areaIndex (2,5,7),true,(211383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[22, 43, 7, 420, 21, 20],⟨areaIndex (4,5,7),false,(213207/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[391, 26, 8, 1, 75, 415, 413],⟨areaIndex (3,4,7),true,(217947/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,5), 7,3,9, false⟩,[392, 27, 9, 2, 31, 60],⟨areaIndex (3,7,9),false,(155887/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 8,3,4, false⟩,[393, 410, 29, 62, 77, 417, 415],⟨areaIndex (3,4,8),true,(127493/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[9, 413, 17, 15, 88, 66, 10],⟨areaIndex (0,2,8),true,(65189/250000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[10, 414, 18, 16, 40, 23, 62],⟨areaIndex (1,2,8),true,(183037/1000000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(183037/1000000)⟩, ⟨areaIndex (0,2,8),true,(65189/250000)⟩, ⟨areaIndex (3,4,8),true,(127493/1000000)⟩,
   ⟨areaIndex (3,7,9),false,(155887/500000)⟩, ⟨areaIndex (3,4,7),true,(217947/1000000)⟩, ⟨areaIndex (4,5,7),false,(213207/500000)⟩,
   ⟨areaIndex (2,5,7),true,(211383/1000000)⟩, ⟨areaIndex (1,7,8),true,(183019/1000000)⟩, ⟨areaIndex (1,5,7),true,(411983/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(44527/250000)⟩, ⟨areaIndex (4,7,9),false,(66837/200000)⟩, ⟨areaIndex (3,5,7),false,(288157/500000)⟩] ++ state31

theorem steps32_checked : replayFast facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[5, 415, 16, 22, 26, 10],⟨areaIndex (4,8,9),false,(250669/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[83, 53, 414, 416, 9, 84],⟨areaIndex (1,5,8),true,(251423/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,1,9, true⟩,[84, 54, 415, 417, 404, 16],⟨areaIndex (1,8,9),false,(602633/1000000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[85, 55, 416, 418, 9, 91],⟨areaIndex (2,5,8),true,(47007/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,3,9, false⟩,[86, 56, 417, 419, 68, 7],⟨areaIndex (3,8,9),false,(157399/500000)⟩⟩, .regular ⟨.polynomial 38,[60, 25],⟨areaIndex (0,2,3),true,(743699/1000000)⟩⟩,
   .regular ⟨.polynomial 40,[26, 421],⟨areaIndex (2,3,5),true,(88743/125000)⟩⟩, .regular ⟨.polynomial 41,[27, 422],⟨areaIndex (2,5,9),true,(88743/125000)⟩⟩,
   .regular ⟨.polynomial 43,[9, 66, 68],⟨areaIndex (0,2,4),true,(16151/31250)⟩⟩, .regular ⟨.polynomial 44,[460, 452, 27],⟨areaIndex (0,3,9),true,(352969/1000000)⟩⟩,
   .regular ⟨.polynomial 85,[66, 8, 27],⟨areaIndex (1,3,5),true,(684451/1000000)⟩⟩, .regular ⟨.polynomial 80,[446, 9, 33],⟨areaIndex (1,4,5),true,(480667/1000000)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (1,4,5),true,(480667/1000000)⟩, ⟨areaIndex (1,3,5),true,(684451/1000000)⟩, ⟨areaIndex (0,3,9),true,(352969/1000000)⟩,
   ⟨areaIndex (0,2,4),true,(16151/31250)⟩, ⟨areaIndex (2,5,9),true,(88743/125000)⟩, ⟨areaIndex (2,3,5),true,(88743/125000)⟩,
   ⟨areaIndex (0,2,3),true,(743699/1000000)⟩, ⟨areaIndex (3,8,9),false,(157399/500000)⟩, ⟨areaIndex (2,5,8),true,(47007/250000)⟩,
   ⟨areaIndex (1,8,9),false,(602633/1000000)⟩, ⟨areaIndex (1,5,8),true,(251423/1000000)⟩, ⟨areaIndex (4,8,9),false,(250669/1000000)⟩] ++ state32

theorem steps33_checked : replayFast facts clauses state32 steps33 = some state33 := by decide +kernel

def steps34 : List Step :=
  [.regular ⟨.polynomial 1,[20, 445, 43],⟨areaIndex (1,5,9),true,(841859/1000000)⟩⟩, .regular ⟨.polynomial 1,[415, 21, 446],⟨areaIndex (5,7,9),false,(442091/1000000)⟩⟩,
   .regular ⟨.polynomial 76,[21, 447, 66],⟨areaIndex (1,8,9),true,(85379/200000)⟩⟩, .regular ⟨.polynomial 46,[445, 441, 19],⟨areaIndex (2,3,4),true,(403947/1000000)⟩⟩,
   .regular ⟨.polynomial 47,[76, 12, 38],⟨areaIndex (2,4,5),true,(467/1000)⟩⟩, .regular ⟨.polynomial 48,[34, 36, 432],⟨areaIndex (3,5,7),true,(405089/1000000)⟩⟩,
   .regular ⟨.polynomial 49,[40, 34, 433],⟨areaIndex (4,5,7),true,(42211/125000)⟩⟩, .regular ⟨.polynomial 7,[13, 445, 10, 449, 42],⟨areaIndex (0,2,7),true,(27323/125000)⟩⟩,
   .regular ⟨.polynomial 50,[61, 3, 44, 4, 377],⟨areaIndex (1,2,4),true,(270883/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 34, 447, 13, 49],⟨areaIndex (2,5,7),true,(212419/1000000)⟩⟩,
   .regular ⟨.polynomial 78,[472, 440, 64, 442, 48],⟨areaIndex (0,3,4),true,(3717/25000)⟩⟩, .regular ⟨.polynomial 82,[2, 443, 11, 7, 50],⟨areaIndex (1,3,4),true,(370941/1000000)⟩⟩]

def state34 : List Endpoint :=
  [⟨areaIndex (1,3,4),true,(370941/1000000)⟩, ⟨areaIndex (0,3,4),true,(3717/25000)⟩, ⟨areaIndex (2,5,7),true,(212419/1000000)⟩,
   ⟨areaIndex (1,2,4),true,(270883/1000000)⟩, ⟨areaIndex (0,2,7),true,(27323/125000)⟩, ⟨areaIndex (4,5,7),true,(42211/125000)⟩,
   ⟨areaIndex (3,5,7),true,(405089/1000000)⟩, ⟨areaIndex (2,4,5),true,(467/1000)⟩, ⟨areaIndex (2,3,4),true,(403947/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(85379/200000)⟩, ⟨areaIndex (5,7,9),false,(442091/1000000)⟩, ⟨areaIndex (1,5,9),true,(841859/1000000)⟩] ++ state33

theorem steps34_checked : replayFast facts clauses state33 steps34 = some state34 := by decide +kernel

def steps35 : List Step :=
  [.regular ⟨.polynomial 95,[53, 50, 12, 442, 61],⟨areaIndex (3,4,5),false,(221067/1000000)⟩⟩, .regular ⟨.polynomial 9,[485, 17, 471, 49, 427],⟨areaIndex (0,2,5),true,(76409/500000)⟩⟩,
   .regular ⟨.polynomial 53,[486, 57, 472, 34, 428],⟨areaIndex (0,5,7),true,(154447/1000000)⟩⟩, .regular ⟨.polynomial 10,[35, 440, 14, 442, 13],⟨areaIndex (1,5,8),true,(263763/1000000)⟩⟩,
   .regular ⟨.polynomial 11,[6, 441, 20, 443, 14],⟨areaIndex (2,5,8),true,(194031/1000000)⟩⟩, .regular ⟨.polynomial 87,[466, 7, 37, 459, 40],⟨areaIndex (1,2,7),true,(100759/1000000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 61, 463, 8, 45],⟨areaIndex (2,7,9),true,(4153/40000)⟩⟩, .regular ⟨.polynomial 55,[468, 62, 464, 13, 46],⟨areaIndex (3,7,9),true,(16677/125000)⟩⟩,
   .regular ⟨.polynomial 56,[11, 483, 467, 26, 32, 9, 443],⟨areaIndex (2,4,8),true,(147451/1000000)⟩⟩, .regular ⟨.polynomial 79,[468, 23, 18, 10, 70, 484, 444],⟨areaIndex (4,8,9),true,(2777/15625)⟩⟩,
   .regular ⟨.polynomial 57,[18, 481, 454, 35, 17, 485, 391],⟨areaIndex (0,4,8),true,(2901/25000)⟩⟩, .regular ⟨.polynomial 97,[83, 470, 482, 11, 486, 23, 65],⟨areaIndex (3,5,8),true,(140769/1000000)⟩⟩]

def state35 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(140769/1000000)⟩, ⟨areaIndex (0,4,8),true,(2901/25000)⟩, ⟨areaIndex (4,8,9),true,(2777/15625)⟩,
   ⟨areaIndex (2,4,8),true,(147451/1000000)⟩, ⟨areaIndex (3,7,9),true,(16677/125000)⟩, ⟨areaIndex (2,7,9),true,(4153/40000)⟩,
   ⟨areaIndex (1,2,7),true,(100759/1000000)⟩, ⟨areaIndex (2,5,8),true,(194031/1000000)⟩, ⟨areaIndex (1,5,8),true,(263763/1000000)⟩,
   ⟨areaIndex (0,5,7),true,(154447/1000000)⟩, ⟨areaIndex (0,2,5),true,(76409/500000)⟩, ⟨areaIndex (3,4,5),false,(221067/1000000)⟩] ++ state34

theorem steps35_checked : replayFast facts clauses state34 steps35 = some state35 := by decide +kernel

def steps36 : List Step :=
  [.regular ⟨.polynomial 88,[487, 73, 479, 12, 26, 471, 66],⟨areaIndex (3,8,9),true,(178987/1000000)⟩⟩, .regular ⟨.polynomial 17,[21, 9, 457, 37, 30, 472, 64],⟨areaIndex (1,3,8),true,(320611/1000000)⟩⟩,
   .regular ⟨.polynomial 84,[11, 5, 453, 29, 485, 464, 65],⟨areaIndex (0,7,8),true,(134417/1000000)⟩⟩, .regular ⟨.polynomial 89,[47, 6, 454, 18, 11, 465, 66],⟨areaIndex (1,7,8),true,(186809/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[71, 19, 473, 23, 27, 466, 55],⟨areaIndex (2,4,9),true,(411791/1000000)⟩⟩, .regular ⟨.polynomial 58,[23, 8, 456, 25, 5, 467, 68],⟨areaIndex (3,7,8),true,(186673/1000000)⟩⟩,
   .regular ⟨.polynomial 59,[457, 1, 455, 468, 73, 9, 69],⟨areaIndex (7,8,9),true,(81693/500000)⟩⟩, .regular ⟨.polynomial 60,[84, 24, 32, 469, 67, 47, 400],⟨areaIndex (1,4,7),true,(48599/200000)⟩⟩,
   .regular ⟨.polynomial 63,[91, 459, 6, 17, 495, 52, 55],⟨areaIndex (0,1,8),true,(126441/500000)⟩⟩, .regular ⟨.polynomial 98,[49, 458, 13, 67, 463, 460, 55],⟨areaIndex (3,5,8),true,(5637/40000)⟩⟩,
   .regular ⟨.polynomial 24,[30, 77, 466, 15, 29, 14, 403],⟨areaIndex (4,7,9),true,(57343/250000)⟩⟩, .regular ⟨.polynomial 90,[24, 460, 467, 490, 497, 10, 46],⟨areaIndex (0,3,5),true,(15607/100000)⟩⟩]

def state36 : List Endpoint :=
  [⟨areaIndex (0,3,5),true,(15607/100000)⟩, ⟨areaIndex (4,7,9),true,(57343/250000)⟩, ⟨areaIndex (3,5,8),true,(5637/40000)⟩,
   ⟨areaIndex (0,1,8),true,(126441/500000)⟩, ⟨areaIndex (1,4,7),true,(48599/200000)⟩, ⟨areaIndex (7,8,9),true,(81693/500000)⟩,
   ⟨areaIndex (3,7,8),true,(186673/1000000)⟩, ⟨areaIndex (2,4,9),true,(411791/1000000)⟩, ⟨areaIndex (1,7,8),true,(186809/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(134417/1000000)⟩, ⟨areaIndex (1,3,8),true,(320611/1000000)⟩, ⟨areaIndex (3,8,9),true,(178987/1000000)⟩] ++ state35

theorem steps36_checked : replayFast facts clauses state35 steps36 = some state36 := by decide +kernel

def steps37 : List Step :=
  [.regular ⟨.polynomial 65,[3, 499, 10],⟨areaIndex (0,1,3),true,(666493/1000000)⟩⟩, .regular ⟨.polynomial 66,[4, 14, 484],⟨areaIndex (0,1,4),true,(230961/500000)⟩⟩,
   .regular ⟨.polynomial 67,[51, 15, 17],⟨areaIndex (0,2,4),true,(524247/1000000)⟩⟩, .regular ⟨.polynomial 68,[502, 12, 9],⟨areaIndex (0,3,7),true,(41409/100000)⟩⟩,
   .regular ⟨.polynomial 26,[503, 495, 15],⟨areaIndex (0,3,9),true,(364987/1000000)⟩⟩, .regular ⟨.polynomial 69,[18, 496, 19],⟨areaIndex (0,4,9),true,(24173/62500)⟩⟩,
   .regular ⟨.polynomial 91,[24, 491, 484],⟨areaIndex (1,2,3),true,(286759/1000000)⟩⟩, .regular ⟨.polynomial 92,[17, 52, 50],⟨areaIndex (1,3,9),false,(29841/50000)⟩⟩,
   .regular ⟨.polynomial 29,[491, 28, 78],⟨areaIndex (1,4,5),true,(493007/1000000)⟩⟩, .regular ⟨.polynomial 71,[13, 490, 10],⟨areaIndex (1,4,9),true,(565367/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[18, 491, 15],⟨areaIndex (1,8,9),true,(88639/200000)⟩⟩, .regular ⟨.polynomial 99,[80, 30, 13],⟨areaIndex (2,3,5),true,(721151/1000000)⟩⟩]

def state37 : List Endpoint :=
  [⟨areaIndex (2,3,5),true,(721151/1000000)⟩, ⟨areaIndex (1,8,9),true,(88639/200000)⟩, ⟨areaIndex (1,4,9),true,(565367/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(493007/1000000)⟩, ⟨areaIndex (1,3,9),false,(29841/50000)⟩, ⟨areaIndex (1,2,3),true,(286759/1000000)⟩,
   ⟨areaIndex (0,4,9),true,(24173/62500)⟩, ⟨areaIndex (0,3,9),true,(364987/1000000)⟩, ⟨areaIndex (0,3,7),true,(41409/100000)⟩,
   ⟨areaIndex (0,2,4),true,(524247/1000000)⟩, ⟨areaIndex (0,1,4),true,(230961/500000)⟩, ⟨areaIndex (0,1,3),true,(666493/1000000)⟩] ++ state36

theorem steps37_checked : replayFast facts clauses state36 steps37 = some state37 := by decide +kernel

def steps38 : List Step :=
  [.regular ⟨.polynomial 72,[27, 31, 82],⟨areaIndex (2,4,5),true,(238863/500000)⟩⟩, .regular ⟨.polynomial 32,[487, 30, 14],⟨areaIndex (2,4,9),true,(426197/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[477, 475, 19],⟨areaIndex (5,7,9),true,(174693/500000)⟩⟩, .regular ⟨.polynomial 74,[39],⟨areaIndex (0,1,4),false,(629059/1000000)⟩⟩,
   .regular ⟨.polynomial 74,[14],⟨areaIndex (1,3,4),false,(269039/500000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(261137/500000)⟩⟩,
   .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(573803/1000000)⟩⟩, .regular ⟨.polynomial 35,[92],⟨areaIndex (2,5,9),false,(814629/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[60],⟨areaIndex (4,5,9),false,(36257/125000)⟩⟩, .support 94 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [50, 55] ⟨areaIndex (4,5,9),true,(38351/200000)⟩,
   .regular ⟨.polynomial 36,[15],⟨areaIndex (1,2,5),true,(286759/1000000)⟩⟩, .regular ⟨.polynomial 75,[10],⟨areaIndex (2,3,4),false,(261137/500000)⟩⟩]

def state38 : List Endpoint :=
  [⟨areaIndex (2,3,4),false,(261137/500000)⟩, ⟨areaIndex (1,2,5),true,(286759/1000000)⟩, ⟨areaIndex (4,5,9),true,(38351/200000)⟩,
   ⟨areaIndex (4,5,9),false,(36257/125000)⟩, ⟨areaIndex (2,5,9),false,(814629/1000000)⟩, ⟨areaIndex (2,4,5),false,(573803/1000000)⟩,
   ⟨areaIndex (2,4,9),false,(261137/500000)⟩, ⟨areaIndex (1,3,4),false,(269039/500000)⟩, ⟨areaIndex (0,1,4),false,(629059/1000000)⟩,
   ⟨areaIndex (5,7,9),true,(174693/500000)⟩, ⟨areaIndex (2,4,9),true,(426197/1000000)⟩, ⟨areaIndex (2,4,5),true,(238863/500000)⟩] ++ state37

theorem steps38_checked : replayFast facts clauses state37 steps38 = some state38 := by decide +kernel

def steps39 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[483, 34, 523, 27, 522, 15, 492],⟨areaIndex (4,5,8),true,(3453/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[9, 508, 38, 28, 67, 18, 57],⟨areaIndex (2,3,8),true,(200711/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,7, false⟩,[10, 509, 39, 29, 54, 44, 500],⟨areaIndex (2,7,8),true,(112997/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[11, 510, 40, 30, 23, 512, 79],⟨areaIndex (3,7,8),true,(95349/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,3,5, false⟩,[485, 2, 527, 77, 28, 16],⟨areaIndex (3,5,8),true,(145647/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,3), 7,4,8, false⟩,[21, 45, 510, 514, 512, 79, 43],⟨areaIndex (4,7,8),true,(111577/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[480, 15, 511, 86, 480],⟨areaIndex (1,5,7),false,(31543/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,2,9, false⟩,[481, 16, 512, 87, 518, 71],⟨areaIndex (2,7,9),true,(104023/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[8, 84, 506, 510, 74, 29],⟨areaIndex (0,2,7),true,(225779/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 85, 507, 511, 438, 501],⟨areaIndex (3,5,7),false,(283713/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,4,5, true⟩,[10, 86, 508, 512, 15, 57],⟨areaIndex (4,5,7),false,(408817/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,4,9, false⟩,[11, 87, 509, 513, 17, 501],⟨areaIndex (4,7,9),false,(159857/500000)⟩⟩]

def state39 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(159857/500000)⟩, ⟨areaIndex (4,5,7),false,(408817/1000000)⟩, ⟨areaIndex (3,5,7),false,(283713/500000)⟩,
   ⟨areaIndex (0,2,7),true,(225779/1000000)⟩, ⟨areaIndex (2,7,9),true,(104023/1000000)⟩, ⟨areaIndex (1,5,7),false,(31543/62500)⟩,
   ⟨areaIndex (4,7,8),true,(111577/1000000)⟩, ⟨areaIndex (3,5,8),true,(145647/1000000)⟩, ⟨areaIndex (3,7,8),true,(95349/500000)⟩,
   ⟨areaIndex (2,7,8),true,(112997/1000000)⟩, ⟨areaIndex (2,3,8),true,(200711/500000)⟩, ⟨areaIndex (4,5,8),true,(3453/25000)⟩] ++ state38

theorem steps39_checked : replayFast facts clauses state38 steps39 = some state39 := by decide +kernel

def steps40 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[441, 7, 55, 10, 29, 13],⟨areaIndex (1,2,8),true,(188259/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,2,5, false⟩,[18, 12, 56, 52, 18],⟨areaIndex (2,5,8),false,(36029/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[20, 39, 6, 512, 15, 29, 73],⟨areaIndex (1,5,7),true,(426683/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[21, 40, 7, 513, 2, 522, 28],⟨areaIndex (1,7,8),true,(98597/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[22, 41, 8, 514, 27, 80],⟨areaIndex (2,5,7),true,(3462/15625)⟩⟩, .regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 26, 9, 0, 73, 509, 507],⟨areaIndex (3,4,7),true,(226361/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(3,5,7), 8,0,2, false⟩,[8, 505, 14, 13, 84, 64, 9],⟨areaIndex (0,2,8),true,(268389/1000000)⟩⟩, .regular ⟨.barycentric ⟨(3,5,7), 8,1,2, false⟩,[9, 506, 15, 14, 36, 20, 61],⟨areaIndex (1,2,8),true,(96877/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[9, 507, 14, 19, 23, 8],⟨areaIndex (4,8,9),false,(23889/100000)⟩⟩, .regular ⟨.barycentric ⟨(5,7,9), 8,1,5, true⟩,[79, 50, 506, 508, 6, 80],⟨areaIndex (1,5,8),true,(53371/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(5,7,9), 8,2,5, true⟩,[80, 51, 507, 509, 5, 86],⟨areaIndex (2,5,8),true,(48989/250000)⟩⟩, .regular ⟨.polynomial 41,[20, 510],⟨areaIndex (2,5,9),true,(712847/1000000)⟩⟩]

def state40 : List Endpoint :=
  [⟨areaIndex (2,5,9),true,(712847/1000000)⟩, ⟨areaIndex (2,5,8),true,(48989/250000)⟩, ⟨areaIndex (1,5,8),true,(53371/200000)⟩,
   ⟨areaIndex (4,8,9),false,(23889/100000)⟩, ⟨areaIndex (1,2,8),true,(96877/500000)⟩, ⟨areaIndex (0,2,8),true,(268389/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(226361/1000000)⟩, ⟨areaIndex (2,5,7),true,(3462/15625)⟩, ⟨areaIndex (1,7,8),true,(98597/500000)⟩,
   ⟨areaIndex (1,5,7),true,(426683/1000000)⟩, ⟨areaIndex (2,5,8),false,(36029/125000)⟩, ⟨areaIndex (1,2,8),true,(188259/1000000)⟩] ++ state39

theorem steps40_checked : replayFast facts clauses state39 steps40 = some state40 := by decide +kernel

def steps41 : List Step :=
  [.regular ⟨.polynomial 0,[5, 547, 22],⟨areaIndex (0,2,3),true,(762811/1000000)⟩⟩, .regular ⟨.polynomial 100,[548, 58, 21],⟨areaIndex (0,3,7),true,(83623/200000)⟩⟩,
   .regular ⟨.polynomial 85,[60, 4, 21],⟨areaIndex (1,3,5),true,(733113/1000000)⟩⟩, .regular ⟨.polynomial 80,[534, 5, 26],⟨areaIndex (1,4,5),true,(19919/40000)⟩⟩,
   .regular ⟨.polynomial 1,[13, 533, 37],⟨areaIndex (1,5,9),true,(869069/1000000)⟩⟩, .regular ⟨.polynomial 1,[503, 14, 534],⟨areaIndex (5,7,9),false,(427391/1000000)⟩⟩,
   .regular ⟨.polynomial 46,[532, 528, 12],⟨areaIndex (2,3,4),true,(412361/1000000)⟩⟩, .regular ⟨.polynomial 101,[29, 8, 26],⟨areaIndex (2,3,5),true,(29721/40000)⟩⟩,
   .regular ⟨.polynomial 47,[71, 9, 31],⟨areaIndex (2,4,5),true,(481527/1000000)⟩⟩, .regular ⟨.polynomial 48,[28, 29, 520],⟨areaIndex (3,5,7),true,(85869/200000)⟩⟩,
   .regular ⟨.polynomial 49,[33, 28, 521],⟨areaIndex (4,5,7),true,(342697/1000000)⟩⟩, .regular ⟨.polynomial 50,[52, 2, 36, 4, 464],⟨areaIndex (1,2,4),true,(282613/1000000)⟩⟩]

def state41 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(282613/1000000)⟩, ⟨areaIndex (4,5,7),true,(342697/1000000)⟩, ⟨areaIndex (3,5,7),true,(85869/200000)⟩,
   ⟨areaIndex (2,4,5),true,(481527/1000000)⟩, ⟨areaIndex (2,3,5),true,(29721/40000)⟩, ⟨areaIndex (2,3,4),true,(412361/1000000)⟩,
   ⟨areaIndex (5,7,9),false,(427391/1000000)⟩, ⟨areaIndex (1,5,9),true,(869069/1000000)⟩, ⟨areaIndex (1,4,5),true,(19919/40000)⟩,
   ⟨areaIndex (1,3,5),true,(733113/1000000)⟩, ⟨areaIndex (0,3,7),true,(83623/200000)⟩, ⟨areaIndex (0,2,3),true,(762811/1000000)⟩] ++ state40

theorem steps41_checked : replayFast facts clauses state40 steps41 = some state41 := by decide +kernel

def steps42 : List Step :=
  [.regular ⟨.polynomial 8,[3, 28, 534, 12, 42],⟨areaIndex (2,5,7),true,(111421/500000)⟩⟩, .regular ⟨.polynomial 78,[559, 527, 55, 529, 40],⟨areaIndex (0,3,4),true,(76913/500000)⟩⟩,
   .regular ⟨.polynomial 82,[2, 530, 10, 7, 43],⟨areaIndex (1,3,4),true,(50459/125000)⟩⟩, .regular ⟨.polynomial 102,[3, 4, 11, 537, 44],⟨areaIndex (1,4,7),true,(249497/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[572, 16, 558, 41, 514],⟨areaIndex (0,2,5),true,(38619/250000)⟩⟩, .regular ⟨.polynomial 53,[573, 50, 559, 26, 515],⟨areaIndex (0,5,7),true,(80003/500000)⟩⟩,
   .regular ⟨.polynomial 10,[27, 527, 13, 529, 12],⟨areaIndex (1,5,8),true,(140977/500000)⟩⟩, .regular ⟨.polynomial 87,[552, 6, 28, 545, 33],⟨areaIndex (1,2,7),true,(21291/200000)⟩⟩,
   .regular ⟨.polynomial 96,[0, 53, 549, 7, 37],⟨areaIndex (2,7,9),true,(2869/25000)⟩⟩, .regular ⟨.polynomial 55,[554, 54, 550, 11, 38],⟨areaIndex (3,7,9),true,(71749/500000)⟩⟩,
   .regular ⟨.polynomial 103,[83, 531, 561, 45, 25],⟨areaIndex (0,5,8),true,(1546/15625)⟩⟩, .regular ⟨.polynomial 56,[11, 570, 554, 22, 27, 9, 530],⟨areaIndex (2,4,8),true,(19259/125000)⟩⟩]

def state42 : List Endpoint :=
  [⟨areaIndex (2,4,8),true,(19259/125000)⟩, ⟨areaIndex (0,5,8),true,(1546/15625)⟩, ⟨areaIndex (3,7,9),true,(71749/500000)⟩,
   ⟨areaIndex (2,7,9),true,(2869/25000)⟩, ⟨areaIndex (1,2,7),true,(21291/200000)⟩, ⟨areaIndex (1,5,8),true,(140977/500000)⟩,
   ⟨areaIndex (0,5,7),true,(80003/500000)⟩, ⟨areaIndex (0,2,5),true,(38619/250000)⟩, ⟨areaIndex (1,4,7),true,(249497/1000000)⟩,
   ⟨areaIndex (1,3,4),true,(50459/125000)⟩, ⟨areaIndex (0,3,4),true,(76913/500000)⟩, ⟨areaIndex (2,5,7),true,(111421/500000)⟩] ++ state41

theorem steps42_checked : replayFast facts clauses state41 steps42 = some state42 := by decide +kernel

def steps43 : List Step :=
  [.regular ⟨.polynomial 104,[8, 571, 32, 10, 555, 22, 531],⟨areaIndex (4,7,8),true,(112097/1000000)⟩⟩, .regular ⟨.polynomial 57,[18, 2, 541, 30, 16, 572, 478],⟨areaIndex (0,4,8),true,(121877/1000000)⟩⟩,
   .regular ⟨.polynomial 97,[74, 557, 3, 11, 573, 22, 58],⟨areaIndex (3,5,8),true,(160187/1000000)⟩⟩, .regular ⟨.polynomial 88,[574, 65, 566, 12, 70, 558, 59],⟨areaIndex (3,8,9),true,(98611/500000)⟩⟩,
   .regular ⟨.polynomial 17,[21, 9, 544, 32, 20, 559, 57],⟨areaIndex (1,3,8),true,(177227/500000)⟩⟩, .regular ⟨.polynomial 89,[38, 5, 540, 17, 10, 551, 58],⟨areaIndex (1,7,8),true,(206071/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[63, 18, 559, 21, 25, 552, 60],⟨areaIndex (1,5,7),true,(429557/1000000)⟩⟩, .regular ⟨.polynomial 19,[64, 19, 560, 22, 26, 553, 48],⟨areaIndex (2,4,9),true,(17781/40000)⟩⟩,
   .regular ⟨.polynomial 59,[543, 0, 541, 554, 65, 8, 61],⟨areaIndex (7,8,9),true,(180933/1000000)⟩⟩, .regular ⟨.polynomial 105,[549, 13, 29, 559, 30, 555, 64],⟨areaIndex (2,5,7),true,(231177/1000000)⟩⟩,
   .regular ⟨.polynomial 60,[75, 23, 31, 556, 59, 40, 487],⟨areaIndex (1,4,7),true,(63771/250000)⟩⟩, .regular ⟨.polynomial 63,[82, 546, 6, 17, 582, 4, 49],⟨areaIndex (0,1,8),true,(279591/1000000)⟩⟩]

def state43 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(279591/1000000)⟩, ⟨areaIndex (1,4,7),true,(63771/250000)⟩, ⟨areaIndex (2,5,7),true,(231177/1000000)⟩,
   ⟨areaIndex (7,8,9),true,(180933/1000000)⟩, ⟨areaIndex (2,4,9),true,(17781/40000)⟩, ⟨areaIndex (1,5,7),true,(429557/1000000)⟩,
   ⟨areaIndex (1,7,8),true,(206071/1000000)⟩, ⟨areaIndex (1,3,8),true,(177227/500000)⟩, ⟨areaIndex (3,8,9),true,(98611/500000)⟩,
   ⟨areaIndex (3,5,8),true,(160187/1000000)⟩, ⟨areaIndex (0,4,8),true,(121877/1000000)⟩, ⟨areaIndex (4,7,8),true,(112097/1000000)⟩] ++ state42

theorem steps43_checked : replayFast facts clauses state42 steps43 = some state43 := by decide +kernel

def steps44 : List Step :=
  [.regular ⟨.polynomial 21,[35, 547, 58, 18, 583, 2, 50],⟨areaIndex (0,2,8),true,(276107/1000000)⟩⟩, .regular ⟨.polynomial 106,[30, 548, 559, 10, 563, 60, 47],⟨areaIndex (3,4,7),true,(229301/1000000)⟩⟩,
   .regular ⟨.polynomial 107,[560, 547, 17, 61, 6, 549, 50],⟨areaIndex (2,5,8),true,(41187/200000)⟩⟩, .regular ⟨.polynomial 24,[32, 72, 555, 18, 30, 17, 492],⟨areaIndex (4,7,9),true,(61699/250000)⟩⟩,
   .regular ⟨.polynomial 90,[26, 549, 556, 579, 586, 12, 43],⟨areaIndex (0,3,5),true,(43217/250000)⟩⟩, .regular ⟨.polynomial 108,[4, 588, 63],⟨areaIndex (0,2,3),true,(770529/1000000)⟩⟩,
   .regular ⟨.polynomial 67,[5, 16, 18],⟨areaIndex (0,2,4),true,(69007/125000)⟩⟩, .regular ⟨.polynomial 26,[590, 582, 15],⟨areaIndex (0,3,9),true,(191611/500000)⟩⟩,
   .regular ⟨.polynomial 109,[21, 583, 553],⟨areaIndex (0,5,9),true,(17809/62500)⟩⟩, .regular ⟨.polynomial 91,[25, 578, 571],⟨areaIndex (1,2,3),true,(58491/200000)⟩⟩,
   .regular ⟨.polynomial 110,[17, 27, 19],⟨areaIndex (1,3,5),true,(159319/200000)⟩⟩, .regular ⟨.polynomial 28,[580, 576, 25],⟨areaIndex (1,3,9),true,(164749/500000)⟩⟩]

def state44 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(164749/500000)⟩, ⟨areaIndex (1,3,5),true,(159319/200000)⟩, ⟨areaIndex (1,2,3),true,(58491/200000)⟩,
   ⟨areaIndex (0,5,9),true,(17809/62500)⟩, ⟨areaIndex (0,3,9),true,(191611/500000)⟩, ⟨areaIndex (0,2,4),true,(69007/125000)⟩,
   ⟨areaIndex (0,2,3),true,(770529/1000000)⟩, ⟨areaIndex (0,3,5),true,(43217/250000)⟩, ⟨areaIndex (4,7,9),true,(61699/250000)⟩,
   ⟨areaIndex (2,5,8),true,(41187/200000)⟩, ⟨areaIndex (3,4,7),true,(229301/1000000)⟩, ⟨areaIndex (0,2,8),true,(276107/1000000)⟩] ++ state43

theorem steps44_checked : replayFast facts clauses state43 steps44 = some state44 := by decide +kernel

def steps45 : List Step :=
  [.regular ⟨.polynomial 29,[579, 29, 71],⟨areaIndex (1,4,5),true,(256537/500000)⟩⟩, .regular ⟨.polynomial 70,[0, 547, 76],⟨areaIndex (1,4,9),false,(90507/125000)⟩⟩,
   .regular ⟨.polynomial 71,[15, 579, 10],⟨areaIndex (1,4,9),true,(1859/3125)⟩⟩, .regular ⟨.polynomial 111,[20, 580, 84],⟨areaIndex (1,5,9),true,(871943/1000000)⟩⟩,
   .regular ⟨.polynomial 111,[21, 550, 581],⟨areaIndex (5,7,9),false,(424517/1000000)⟩⟩, .regular ⟨.polynomial 30,[23, 582, 20],⟨areaIndex (1,8,9),true,(120001/250000)⟩⟩,
   .regular ⟨.polynomial 31,[580, 576, 16],⟨areaIndex (2,3,4),true,(415301/1000000)⟩⟩, .regular ⟨.polynomial 72,[31, 16, 78],⟨areaIndex (2,4,5),true,(498127/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[578, 35, 16],⟨areaIndex (2,4,9),true,(113639/250000)⟩⟩, .regular ⟨.polynomial 112,[80, 32, 568],⟨areaIndex (4,5,7),true,(343217/1000000)⟩⟩,
   .regular ⟨.polynomial 73,[569, 567, 25],⟨areaIndex (5,7,9),true,(366933/1000000)⟩⟩, .regular ⟨.polynomial 74,[44],⟨areaIndex (0,1,4),false,(74541/125000)⟩⟩]

def state45 : List Endpoint :=
  [⟨areaIndex (0,1,4),false,(74541/125000)⟩, ⟨areaIndex (5,7,9),true,(366933/1000000)⟩, ⟨areaIndex (4,5,7),true,(343217/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(113639/250000)⟩, ⟨areaIndex (2,4,5),true,(498127/1000000)⟩, ⟨areaIndex (2,3,4),true,(415301/1000000)⟩,
   ⟨areaIndex (1,8,9),true,(120001/250000)⟩, ⟨areaIndex (5,7,9),false,(424517/1000000)⟩, ⟨areaIndex (1,5,9),true,(871943/1000000)⟩,
   ⟨areaIndex (1,4,9),true,(1859/3125)⟩, ⟨areaIndex (1,4,9),false,(90507/125000)⟩, ⟨areaIndex (1,4,5),true,(256537/500000)⟩] ++ state44

theorem steps45_checked : replayFast facts clauses state44 steps45 = some state45 := by decide +kernel

def steps46 : List Step :=
  [.regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,9),false,(501873/1000000)⟩⟩, .regular ⟨.polynomial 34,[4],⟨areaIndex (2,4,5),false,(136361/250000)⟩⟩,
   .regular ⟨.polynomial 35,[88],⟨areaIndex (2,5,9),false,(161649/200000)⟩⟩, .regular ⟨.polynomial 35,[63],⟨areaIndex (4,5,9),false,(287153/1000000)⟩⟩,
   .support 94 ⟨areaIndex (4,5,7), areaIndex (5,7,9), areaIndex (4,5,9), (1023/1000)⟩ [6, 11] ⟨areaIndex (4,5,9),true,(200791/1000000)⟩, .regular ⟨.polynomial 36,[19],⟨areaIndex (1,2,5),true,(58491/200000)⟩⟩,
   .regular ⟨.polynomial 75,[10],⟨areaIndex (2,3,4),false,(501873/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,3,5, false⟩,[574, 38, 614, 31, 26, 20],⟨areaIndex (3,5,8),true,(164173/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,3,9, true⟩,[575, 39, 615, 32, 24, 20],⟨areaIndex (3,8,9),true,(201919/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,4,5, false⟩,[576, 40, 616, 33, 615, 20, 585],⟨areaIndex (4,5,8),true,(140383/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[10, 601, 44, 34, 28, 24, 15],⟨areaIndex (2,3,8),true,(424609/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,1,4, false⟩,[569, 12, 600, 40, 22, 21],⟨areaIndex (1,4,7),false,(161023/500000)⟩⟩]

def state46 : List Endpoint :=
  [⟨areaIndex (1,4,7),false,(161023/500000)⟩, ⟨areaIndex (2,3,8),true,(424609/1000000)⟩, ⟨areaIndex (4,5,8),true,(140383/1000000)⟩,
   ⟨areaIndex (3,8,9),true,(201919/1000000)⟩, ⟨areaIndex (3,5,8),true,(164173/1000000)⟩, ⟨areaIndex (2,3,4),false,(501873/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(58491/200000)⟩, ⟨areaIndex (4,5,9),true,(200791/1000000)⟩, ⟨areaIndex (4,5,9),false,(287153/1000000)⟩,
   ⟨areaIndex (2,5,9),false,(161649/200000)⟩, ⟨areaIndex (2,4,5),false,(136361/250000)⟩, ⟨areaIndex (2,4,9),false,(501873/1000000)⟩] ++ state45

theorem steps46_checked : replayFast facts clauses state45 steps46 = some state46 := by decide +kernel

def steps47 : List Step :=
  [.regular ⟨.barycentric ⟨(1,9,5), 7,1,5, false⟩,[570, 13, 601, 41, 570],⟨areaIndex (1,5,7),false,(487141/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,9,5), 7,4,9, true⟩,[571, 14, 602, 42, 22, 8],⟨areaIndex (4,7,9),true,(62549/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,0,2, false⟩,[7, 36, 596, 600, 32, 31],⟨areaIndex (0,2,7),true,(122541/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,4), 7,1,2, false⟩,[8, 37, 597, 601, 29, 63],⟨areaIndex (1,2,7),true,(106563/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,4), 7,3,5, true⟩,[9, 38, 598, 602, 529, 592],⟨areaIndex (3,5,7),false,(276811/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,2, false⟩,[530, 9, 38, 6, 31, 11],⟨areaIndex (1,2,8),true,(203313/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,7, true⟩,[16, 8, 39, 54, 600, 20],⟨areaIndex (4,7,8),true,(30221/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,1,5, true⟩,[18, 5, 58, 601, 13, 30, 27],⟨areaIndex (1,5,7),true,(90057/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,1,8, true⟩,[19, 6, 59, 602, 2, 611, 26],⟨areaIndex (1,7,8),true,(219707/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,2,5, true⟩,[20, 7, 60, 603, 25, 81],⟨areaIndex (2,5,7),true,(122999/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,9,4), 7,4,5, true⟩,[21, 8, 61, 604, 20, 18],⟨areaIndex (4,5,7),false,(372859/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,9,4), 7,4,9, false⟩,[22, 9, 62, 605, 22],⟨areaIndex (4,7,9),false,(294113/1000000)⟩⟩]

def state47 : List Endpoint :=
  [⟨areaIndex (4,7,9),false,(294113/1000000)⟩, ⟨areaIndex (4,5,7),false,(372859/1000000)⟩, ⟨areaIndex (2,5,7),true,(122999/500000)⟩,
   ⟨areaIndex (1,7,8),true,(219707/1000000)⟩, ⟨areaIndex (1,5,7),true,(90057/200000)⟩, ⟨areaIndex (4,7,8),true,(30221/250000)⟩,
   ⟨areaIndex (1,2,8),true,(203313/1000000)⟩, ⟨areaIndex (3,5,7),false,(276811/500000)⟩, ⟨areaIndex (1,2,7),true,(106563/1000000)⟩,
   ⟨areaIndex (0,2,7),true,(122541/500000)⟩, ⟨areaIndex (4,7,9),true,(62549/250000)⟩, ⟨areaIndex (1,5,7),false,(487141/1000000)⟩] ++ state46

theorem steps47_checked : replayFast facts clauses state46 steps47 = some state47 := by decide +kernel

def steps48 : List Step :=
  [.regular ⟨.barycentric ⟨(2,9,5), 7,3,4, false⟩,[21, 25, 63, 2, 29, 600, 598],⟨areaIndex (3,4,7),true,(5983/25000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,0,2, false⟩,[2, 596, 6, 15, 42, 68, 10],⟨areaIndex (0,2,8),true,(57551/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,1,2, false⟩,[3, 597, 7, 16, 74, 20, 10],⟨areaIndex (1,2,8),true,(210741/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,1,5, true⟩,[4, 598, 8, 17, 38, 7],⟨areaIndex (1,5,8),true,(297507/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,2,4, true⟩,[5, 599, 9, 18, 26, 610],⟨areaIndex (2,4,8),false,(169021/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,2,5, true⟩,[6, 600, 10, 19, 33, 7],⟨areaIndex (2,5,8),true,(6777/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,3,5, true⟩,[7, 601, 11, 20, 606, 13],⟨areaIndex (3,5,8),false,(212851/1000000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,7), 8,4,9, false⟩,[8, 602, 12, 21, 27, 7],⟨areaIndex (4,8,9),false,(109249/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(4,5,7), 8,7,9, false⟩,[9, 603, 13, 22, 18, 33],⟨areaIndex (7,8,9),true,(181367/1000000)⟩⟩, .regular ⟨.polynomial 0,[7, 640, 22],⟨areaIndex (0,2,3),true,(201341/250000)⟩⟩,
   .regular ⟨.polynomial 43,[8, 68, 70],⟨areaIndex (0,2,4),true,(70463/125000)⟩⟩, .regular ⟨.polynomial 44,[642, 634, 26],⟨areaIndex (0,3,9),true,(387919/1000000)⟩⟩]

def state48 : List Endpoint :=
  [⟨areaIndex (0,3,9),true,(387919/1000000)⟩, ⟨areaIndex (0,2,4),true,(70463/125000)⟩, ⟨areaIndex (0,2,3),true,(201341/250000)⟩,
   ⟨areaIndex (7,8,9),true,(181367/1000000)⟩, ⟨areaIndex (4,8,9),false,(109249/500000)⟩, ⟨areaIndex (3,5,8),false,(212851/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(6777/31250)⟩, ⟨areaIndex (2,4,8),false,(169021/1000000)⟩, ⟨areaIndex (1,5,8),true,(297507/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(210741/1000000)⟩, ⟨areaIndex (0,2,8),true,(57551/200000)⟩, ⟨areaIndex (3,4,7),true,(5983/25000)⟩] ++ state47

theorem steps48_checked : replayFast facts clauses state47 steps48 = some state48 := by decide +kernel

def steps49 : List Step :=
  [.regular ⟨.polynomial 113,[20, 629, 622],⟨areaIndex (1,2,3),true,(292563/1000000)⟩⟩, .regular ⟨.polynomial 80,[628, 9, 27],⟨areaIndex (1,4,5),true,(53089/100000)⟩⟩,
   .regular ⟨.polynomial 76,[17, 627, 5],⟨areaIndex (1,8,9),true,(247037/500000)⟩⟩, .regular ⟨.polynomial 46,[625, 621, 14],⟨areaIndex (2,3,4),true,(10633/25000)⟩⟩,
   .regular ⟨.polynomial 101,[29, 10, 32],⟨areaIndex (2,3,5),true,(402823/500000)⟩⟩, .regular ⟨.polynomial 47,[77, 11, 31],⟨areaIndex (2,4,5),true,(511319/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[20, 81, 43],⟨areaIndex (2,5,9),true,(727691/1000000)⟩⟩, .regular ⟨.polynomial 49,[33, 24, 614],⟨areaIndex (4,5,7),true,(354267/1000000)⟩⟩,
   .regular ⟨.polynomial 114,[615, 613, 11],⟨areaIndex (5,7,9),true,(367367/1000000)⟩⟩, .regular ⟨.polynomial 50,[8, 3, 39, 5, 558],⟨areaIndex (1,2,4),true,(37759/125000)⟩⟩,
   .regular ⟨.polynomial 115,[559, 45, 6, 3, 4],⟨areaIndex (2,3,9),false,(17809/62500)⟩⟩, .regular ⟨.polynomial 8,[5, 86, 629, 4, 46],⟨areaIndex (2,5,7),true,(50353/200000)⟩⟩]

def state49 : List Endpoint :=
  [⟨areaIndex (2,5,7),true,(50353/200000)⟩, ⟨areaIndex (2,3,9),false,(17809/62500)⟩, ⟨areaIndex (1,2,4),true,(37759/125000)⟩,
   ⟨areaIndex (5,7,9),true,(367367/1000000)⟩, ⟨areaIndex (4,5,7),true,(354267/1000000)⟩, ⟨areaIndex (2,5,9),true,(727691/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(511319/1000000)⟩, ⟨areaIndex (2,3,5),true,(402823/500000)⟩, ⟨areaIndex (2,3,4),true,(10633/25000)⟩,
   ⟨areaIndex (1,8,9),true,(247037/500000)⟩, ⟨areaIndex (1,4,5),true,(53089/100000)⟩, ⟨areaIndex (1,2,3),true,(292563/1000000)⟩] ++ state48

theorem steps49_checked : replayFast facts clauses state48 steps49 = some state49 := by decide +kernel

def steps50 : List Step :=
  [.regular ⟨.polynomial 51,[613, 17, 655, 7, 37],⟨areaIndex (0,3,5),false,(135001/500000)⟩⟩, .regular ⟨.polynomial 116,[13, 8, 0, 2, 614],⟨areaIndex (3,5,9),true,(132261/500000)⟩⟩,
   .regular ⟨.polynomial 117,[15, 626, 656, 10, 48],⟨areaIndex (0,3,4),true,(168631/1000000)⟩⟩, .regular ⟨.polynomial 102,[5, 7, 13, 633, 49],⟨areaIndex (1,4,7),true,(143357/500000)⟩⟩,
   .regular ⟨.polynomial 54,[658, 2, 67, 628, 48],⟨areaIndex (0,3,5),true,(35591/200000)⟩⟩, .regular ⟨.polynomial 87,[646, 5, 33, 639, 36],⟨areaIndex (1,2,7),true,(117933/1000000)⟩⟩,
   .regular ⟨.polynomial 118,[0, 10, 34, 636, 42],⟨areaIndex (2,5,7),true,(64941/250000)⟩⟩, .regular ⟨.polynomial 96,[1, 10, 644, 0, 42],⟨areaIndex (2,7,9),true,(4329/31250)⟩⟩,
   .regular ⟨.polynomial 119,[4, 11, 645, 12, 43],⟨areaIndex (4,7,9),true,(70963/250000)⟩⟩, .regular ⟨.polynomial 119,[44, 33, 5, 12, 13],⟨areaIndex (1,7,9),false,(10711/100000)⟩⟩,
   .regular ⟨.polynomial 120,[640, 13, 2, 14, 34],⟨areaIndex (2,5,7),true,(283023/1000000)⟩⟩, .regular ⟨.polynomial 56,[13, 666, 650, 25, 32, 8, 30],⟨areaIndex (0,1,3),true,(204899/250000)⟩⟩]

def state50 : List Endpoint :=
  [⟨areaIndex (0,1,3),true,(204899/250000)⟩, ⟨areaIndex (2,5,7),true,(283023/1000000)⟩, ⟨areaIndex (1,7,9),false,(10711/100000)⟩,
   ⟨areaIndex (4,7,9),true,(70963/250000)⟩, ⟨areaIndex (2,7,9),true,(4329/31250)⟩, ⟨areaIndex (2,5,7),true,(64941/250000)⟩,
   ⟨areaIndex (1,2,7),true,(117933/1000000)⟩, ⟨areaIndex (0,3,5),true,(35591/200000)⟩, ⟨areaIndex (1,4,7),true,(143357/500000)⟩,
   ⟨areaIndex (0,3,4),true,(168631/1000000)⟩, ⟨areaIndex (3,5,9),true,(132261/500000)⟩, ⟨areaIndex (0,3,5),false,(135001/500000)⟩] ++ state49

theorem steps50_checked : replayFast facts clauses state49 steps50 = some state50 := by decide +kernel

def steps51 : List Step :=
  [.regular ⟨.polynomial 56,[31, 627, 14, 667, 33, 9, 651],⟨areaIndex (0,2,3),false,(81423/100000)⟩⟩, .regular ⟨.polynomial 56,[32, 628, 15, 668, 652, 27, 34],⟨areaIndex (0,3,4),false,(2696/15625)⟩⟩,
   .regular ⟨.polynomial 121,[49, 1, 3, 2, 8, 9, 56],⟨areaIndex (0,3,7),false,(61417/125000)⟩⟩, .regular ⟨.polynomial 122,[11, 27, 6, 3, 5, 1, 0],⟨areaIndex (1,4,9),true,(165561/250000)⟩⟩,
   .regular ⟨.polynomial 79,[32, 631, 25, 13, 0, 671, 28],⟨areaIndex (1,4,8),false,(90847/1000000)⟩⟩]

def state51 : List Endpoint :=
  [⟨areaIndex (1,4,8),false,(90847/1000000)⟩, ⟨areaIndex (1,4,9),true,(165561/250000)⟩, ⟨areaIndex (0,3,7),false,(61417/125000)⟩,
   ⟨areaIndex (0,3,4),false,(2696/15625)⟩, ⟨areaIndex (0,2,3),false,(81423/100000)⟩] ++ state50

theorem steps51_checked : replayFast facts clauses state50 steps51 = some state51 := by decide +kernel

theorem excluded (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) : False := by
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
  have hb41 := replayFast_sound hs hx hr hb40 steps40_checked
  have hb42 := replayFast_sound hs hx hr hb41 steps41_checked
  have hb43 := replayFast_sound hs hx hr hb42 steps42_checked
  have hb44 := replayFast_sound hs hx hr hb43 steps43_checked
  have hb45 := replayFast_sound hs hx hr hb44 steps44_checked
  have hb46 := replayFast_sound hs hx hr hb45 steps45_checked
  have hb47 := replayFast_sound hs hx hr hb46 steps46_checked
  have hb48 := replayFast_sound hs hx hr hb47 steps47_checked
  have hb49 := replayFast_sound hs hx hr hb48 steps48_checked
  have hb50 := replayFast_sound hs hx hr hb49 steps49_checked
  have hb51 := replayFast_sound hs hx hr hb50 steps50_checked
  have hb52 := replayFast_sound hs hx hr hb51 steps51_checked
  exact false_of_endpoints (l := 656) (u := 0)
    (index := areaIndex (1,4,8)) (low := (93/1000))
    (high := (90847/1000000)) hb52
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.CSFH.RmmmmpppmpStage0
