module

public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaReplay
public import Heilbronn.Ten.SixBoundary.LowerUpperPairSide.ContactCeilings

/-! The scalar stage BC_FH/rmmmpmpmm-2 from the BIIR ledger. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage2

open IntervalCertificate Cover SignTrace AreaReplay
open UpperPairSidePair.ScalarTrace (Clause false_of_endpoints)
open OneCorner.LowerCentralSidePair (Endpoint Relation SignedPoly areaIndex areaVars signed_areaVars_index
  BaryTest scalarBox scalarBox_sound)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def box : Box := [((16479/50000),(7689/10000)), ((138719/1000000),(201211/500000)), ((63221/100000),(220259/250000)), ((356051/500000),(907/1000)), ((63221/100000),(220259/250000)), ((356051/500000),(1)), ((669548013/6355931000),(814/907)), ((756038013/6452372000),(1)), ((402109/1000000),(28617/40000)), ((169393/1000000),(492003/1000000)), ((215299/500000),(338861/500000)), ((49303/100000),(384747/500000)), ((196387/250000),(1)), ((125283/1000000),(511407/1000000))]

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
   Bracket.fact (0,3,8) false, Bracket.fact (1,3,7) false, Bracket.fact (0,7,9) true,
   Bracket.fact (0,8,9) false, Bracket.fact (1,4,8) true, Bracket.fact (1,7,9) false,
   Bracket.fact (5,8,9) false, Bracket.fact (0,4,7) false, Bracket.fact (1,4,7) false,
   Bracket.fact (3,5,7) true, Bracket.fact (0,4,8) false, Bracket.fact (1,8,9) false,
   Bracket.fact (1,3,8) true, Bracket.fact (3,5,8) true, Bracket.fact (5,7,9) true]

def seeds : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(133292902439/250000000000)⟩, ⟨areaIndex (2,4,5),false,(220259/250000)⟩, ⟨areaIndex (2,3,5),false,(94120447/100000000)⟩,
   ⟨areaIndex (1,4,5),false,(220259/250000)⟩, ⟨areaIndex (1,2,8),false,(285604238799/500000000000)⟩, ⟨areaIndex (1,2,4),false,(742317/1000000)⟩,
   ⟨areaIndex (1,2,3),false,(673281519/1000000000)⟩, ⟨areaIndex (0,3,5),false,(33521/50000)⟩, ⟨areaIndex (0,2,5),false,(7383301939/12500000000)⟩,
   ⟨areaIndex (0,2,4),false,(220259/250000)⟩, ⟨areaIndex (0,2,3),false,(2226427679/2500000000)⟩, ⟨areaIndex (0,1,4),false,(3852141523/5000000000)⟩,
   ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩, ⟨areaIndex (5,8,9),true,(93/1000)⟩, ⟨areaIndex (4,7,8),true,(93/1000)⟩,
   ⟨areaIndex (3,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,4,8),true,(93/1000)⟩,
   ⟨areaIndex (3,4,7),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(279/1000)⟩, ⟨areaIndex (2,5,7),true,(93/1000)⟩,
   ⟨areaIndex (2,4,5),true,(347/500)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,3,8),true,(1400521197/10000000000)⟩,
   ⟨areaIndex (2,3,5),true,(356051/500000)⟩, ⟨areaIndex (2,3,4),true,(29741/250000)⟩, ⟨areaIndex (1,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,7,8),true,(93/1000)⟩, ⟨areaIndex (1,5,8),true,(54617576153/250000000000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (1,3,9),true,(279/1000)⟩, ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,5),true,(356051/500000)⟩,
   ⟨areaIndex (1,3,4),true,(81737551/500000000)⟩, ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,2,8),true,(279/1000)⟩,
   ⟨areaIndex (1,2,7),true,(93/1000)⟩, ⟨areaIndex (1,2,5),true,(20454061797/125000000000)⟩, ⟨areaIndex (1,2,4),true,(279/1000)⟩,
   ⟨areaIndex (0,7,9),true,(93/1000)⟩, ⟨areaIndex (0,5,9),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,3,9),true,(279/1000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,4),true,(273572321/2500000000)⟩, ⟨areaIndex (0,2,9),true,(279/1000)⟩,
   ⟨areaIndex (0,2,8),true,(279/1000)⟩, ⟨areaIndex (0,2,7),true,(93/1000)⟩, ⟨areaIndex (0,2,4),true,(347/500)⟩,
   ⟨areaIndex (0,2,3),true,(347/500)⟩, ⟨areaIndex (0,1,9),true,(279/1000)⟩, ⟨areaIndex (0,1,8),true,(16459010939/100000000000)⟩,
   ⟨areaIndex (0,1,5),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(191321534659/500000000000)⟩, ⟨areaIndex (0,1,2),true,(93/1000)⟩]

variable {a h b c e f : ℝ} {X : Fin 4 → Point}
local notation "W" => pointAt a h b c e f X
local notation "phys" => physical a h b c e f X

theorem seeds_hold (S : Setting a h b c e f X) (hbox : box.Holds phys)
    (hs : AllHold (SFact.Holds W) facts) :
    ∀ e ∈ seeds, e.Holds (areaVars W) := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨box_seed hbox hs (2,5,8) false false
      [((1),[2, 11]), ((1),[5, 10]), ((-1),[2, 5])] (133292902439/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,4,5) true false
      [((1),[4, 5]), ((-1),[2, 5]), ((1),[2])] (220259/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true false
      [((1),[5]), ((-1),[2, 5]), ((1),[2, 3])] (94120447/100000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,4,5) true false
      [((1),[4, 5]), ((-1),[1, 5]), ((1),[1])] (220259/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,8) true false
      [((1),[2, 11]), ((-1),[1, 11])] (285604238799/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,4) true false
      [((1),[2]), ((-1),[1])] (742317/1000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,2,3) true false
      [((1),[2, 3]), ((-1),[1, 3])] (673281519/1000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,3,5) true false
      [((1),[5]), ((-1),[0])] (33521/50000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,5) true false
      [((1),[2, 5]), ((-1),[0, 2])] (7383301939/12500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,4) true false
      [((1),[2]), ((-1),[0, 2]), ((1),[0, 4])] (220259/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,2,3) true false
      [((1),[2, 3]), ((-1),[0, 2]), ((1),[0])] (2226427679/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (0,1,4) true false
      [((1),[1]), ((-1),[0, 1]), ((1),[0, 4])] (3852141523/5000000000) (by decide) (by decide +kernel) (by decide +kernel)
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
   UpperPairSidePair.cost_seed S.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (4,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (3,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,4,5) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (2,3,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (2,3,8) true true
      [((-1),[11]), ((1),[2, 11]), ((1),[3, 10]), ((-1),[2, 3])] (1400521197/10000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,5) true true
      [((-1),[5]), ((1),[2, 5]), ((-1),[2, 3])] (356051/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (2,3,4) true true
      [((-1),[]), ((1),[2]), ((1),[3, 4]), ((-1),[2, 3])] (29741/250000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,5,8) false true
      [((-1),[1, 11]), ((-1),[5, 10]), ((1),[1, 5])] (54617576153/250000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,4,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,3,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,3,5) true true
      [((-1),[5]), ((1),[1, 5]), ((-1),[1, 3])] (356051/500000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   box_seed hbox hs (1,3,4) true true
      [((-1),[]), ((1),[1]), ((1),[3, 4]), ((-1),[1, 3])] (81737551/500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (1,2,5) true true
      [((-1),[2, 5]), ((1),[1, 5])] (20454061797/125000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (1,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,9) false [8] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,3,4) true true
      [((-1),[]), ((1),[0]), ((1),[3, 4]), ((-1),[0, 4])] (273572321/2500000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,4) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,2,3) true [7, 8] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,8) true true
      [((-1),[1, 11]), ((1),[0, 1]), ((-1),[0, 10])] (16459010939/100000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),
   box_seed hbox hs (0,1,3) true true
      [((-1),[1, 3]), ((1),[0, 1]), ((-1),[0])] (191321534659/500000000000) (by decide) (by decide +kernel) (by decide +kernel)
      (by
        norm_num [IntervalCertificate.Polynomial.eval,physical,pointAt,cloud,Bracket.eval,sgArea,sarea]
        all_goals ring)
      (by decide +kernel),
   UpperPairSidePair.cost_seed S.domain hs (0,1,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel),List.forall_mem_nil _⟩

def relation0 : Relation := .plucker ⟨0,1,2,4,5⟩

def clause0 : Clause := [(relation0.index facts false).getD []]

def relation1 : Relation := .plucker ⟨1,3,4,5,8⟩

def clause1 : Clause := [(relation1.index facts true).getD []]

def relation2 : Relation := .plucker ⟨2,0,3,4,9⟩

def clause2 : Clause := [(relation2.index facts true).getD []]

def relation3 : Relation := .plucker ⟨2,3,5,7,8⟩

def clause3 : Clause := [(relation3.index facts true).getD []]

def relation4 : Relation := .plucker ⟨3,0,1,5,8⟩

def clause4 : Clause := [(relation4.index facts true).getD []]

def relation5 : Relation := .plucker ⟨5,1,2,3,8⟩

def clause5 : Clause := [(relation5.index facts true).getD []]

def relation6 : Relation := .six 0 2 1 3 4 8

def clause6 : Clause := [(relation6.index facts false).getD []]

def relation7 : Relation := .six 0 3 1 2 4 8

def clause7 : Clause := [(relation7.index facts true).getD []]

def relation8 : Relation := .six 1 3 0 2 7 8

def clause8 : Clause := [(relation8.index facts false).getD []]

def relation9 : Relation := .six 1 3 2 5 7 8

def clause9 : Clause := [(relation9.index facts true).getD []]

def relation10 : Relation := .six 1 4 0 2 3 8

def clause10 : Clause := [(relation10.index facts false).getD []]

def relation11 : Relation := .six 2 4 0 5 8 9

def clause11 : Clause := [(relation11.index facts false).getD []]

def relation12 : Relation := .six 2 5 0 3 4 8

def clause12 : Clause := [(relation12.index facts true).getD []]

def relation13 : Relation := .six 2 5 1 3 4 7

def clause13 : Clause := [(relation13.index facts true).getD []]

def relation14 : Relation := .six 2 5 1 3 4 8

def clause14 : Clause := [(relation14.index facts true).getD []]

def relation15 : Relation := .six 3 8 0 2 4 5

def clause15 : Clause := [(relation15.index facts false).getD []]

def relation16 : Relation := .six 3 9 0 1 4 8

def clause16 : Clause := [(relation16.index facts false).getD []]

def relation17 : Relation := .six 4 8 0 1 3 9

def clause17 : Clause := [(relation17.index facts true).getD []]

def relation18 : Relation := .six 7 8 2 3 4 5

def clause18 : Clause := [(relation18.index facts false).getD []]

def relation19 : Relation := .six 7 9 0 1 3 5

def clause19 : Clause := [(relation19.index facts true).getD []]

def relation20 : Relation := .affine (0,1,3,8)

def clause20 : Clause := [(relation20.index facts true).getD []]

def relation21 : Relation := .affine (0,2,7,8)

def clause21 : Clause := [(relation21.index facts false).getD []]

def relation22 : Relation := .affine (0,4,7,8)

def clause22 : Clause := [(relation22.index facts false).getD []]

def relation23 : Relation := .affine (1,2,3,7)

def clause23 : Clause := [(relation23.index facts true).getD []]

def relation24 : Relation := .affine (2,5,7,8)

def clause24 : Clause := [(relation24.index facts true).getD []]

def relation25 : Relation := .affine (2,5,7,9)

def clause25 : Clause := [(relation25.index facts true).getD []]

def relation26 : Relation := .affine (3,5,7,8)

def clause26 : Clause := [(relation26.index facts true).getD []]

def relation27 : Relation := .affine (3,5,8,9)

def clause27 : Clause := [(relation27.index facts false).getD []]

def terms28 : SignedPoly := [((1),[]), ((1),[(2,5,9)]), ((-1),[(4,5,9)])]

def clause28 : Clause := [(terms28.index facts).getD []]

theorem clause28_holds (S : Setting a h b c e f X)
    (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : (clause28).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms28 ?_ (by decide +kernel)
  have hc := (S.contact_quad_caps hbox).2.1
  norm_num [terms28,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea,Box.lower,Box.upper,box,max_def] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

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

def terms31 : SignedPoly := [((-10137/20000),[]), ((1),[(0,2,3)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause31 : Clause := [(terms31.index facts).getD []]

theorem clause31_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause31).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms31 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 0 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms31,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms32 : SignedPoly := [((-10137/20000),[]), ((1),[(2,3,5)]), ((1),[(2,7,8)]), ((1),[(3,7,8)])]

def clause32 : Clause := [(terms32.index facts).getD []]

theorem clause32_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause32).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms32 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 3 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms32,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def terms33 : SignedPoly := [((-10137/20000),[]), ((1),[(2,4,5)]), ((1),[(2,7,8)]), ((1),[(4,7,8)])]

def clause33 : Clause := [(terms33.index facts).getD []]

theorem clause33_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause33).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms33 ?_ (by decide +kernel)
  have hc := triangle_spread_of_signs S.domain hs 5 2 4 8 7 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num [terms33,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation34 : Relation := .fan (0,1,3) 8

def clause34 : Clause := [(relation34.index facts true).getD []]

def relation35 : Relation := .fan (0,1,9) 7

def clause35 : Clause := [(relation35.index facts true).getD []]

def relation36 : Relation := .fan (0,2,8) 7

def clause36 : Clause := [(relation36.index facts true).getD []]

def relation37 : Relation := .fan (0,3,9) 8

def clause37 : Clause := [(relation37.index facts false).getD []]

def relation38 : Relation := .fan (1,2,4) 7

def clause38 : Clause := [(relation38.index facts true).getD []]

def relation39 : Relation := .fan (1,2,8) 7

def clause39 : Clause := [(relation39.index facts true).getD []]

def relation40 : Relation := .fan (1,3,9) 7

def clause40 : Clause := [(relation40.index facts false).getD []]

def relation41 : Relation := .plucker ⟨2,1,5,7,8⟩

def clause41 : Clause := [(relation41.index facts false).getD []]

def relation42 : Relation := .plucker ⟨5,0,1,2,4⟩

def clause42 : Clause := [(relation42.index facts false).getD []]

def relation43 : Relation := .six 1 8 2 3 4 5

def clause43 : Clause := [(relation43.index facts false).getD []]

def relation44 : Relation := .six 2 5 0 1 3 8

def clause44 : Clause := [(relation44.index facts true).getD []]

def relation45 : Relation := .six 2 5 1 3 7 8

def clause45 : Clause := [(relation45.index facts false).getD []]

def relation46 : Relation := .affine (1,2,7,8)

def clause46 : Clause := [(relation46.index facts false).getD []]

def relation47 : Relation := .plucker ⟨2,0,3,5,7⟩

def clause47 : Clause := [(relation47.index facts false).getD []]

def relation48 : Relation := .affine (0,3,7,8)

def clause48 : Clause := [(relation48.index facts false).getD []]

def terms49 : SignedPoly := [((1),[]), ((-1),[(2,4,5)]), ((-1),[(2,3,4)])]

def clause49 : Clause := [(terms49.index facts).getD []]

theorem clause49_holds (S : Setting a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) : (clause49).Holds (areaVars W) := by
  apply UpperPairSidePair.signed_clause hs terms49 ?_ (by decide +kernel)
  have hc := S.central_quad_ceilings.2
  norm_num [terms49,SignedPoly.evaluate,Bracket.eval,pointAt,cloud,sgArea] at hc ⊢
  unfold sarea at hc ⊢
  linarith only [hc]

def relation50 : Relation := .fan (1,4,5) 8

def clause50 : Clause := [(relation50.index facts true).getD []]

def relation51 : Relation := .plucker ⟨2,4,5,7,8⟩

def clause51 : Clause := [(relation51.index facts true).getD []]

def relation52 : Relation := .affine (0,1,4,8)

def clause52 : Clause := [(relation52.index facts true).getD []]

def relation53 : Relation := .affine (0,3,4,8)

def clause53 : Clause := [(relation53.index facts false).getD []]

def relation54 : Relation := .affine (1,2,4,7)

def clause54 : Clause := [(relation54.index facts true).getD []]

def clauses : List Clause :=
  [clause0, clause1, clause2, clause3, clause4, clause5, clause6, clause7, clause8, clause9, clause10, clause11, clause12, clause13, clause14, clause15, clause16, clause17, clause18, clause19, clause20, clause21, clause22, clause23, clause24, clause25, clause26, clause27, clause28, clause29, clause30, clause31, clause32, clause33, clause34, clause35, clause36, clause37, clause38, clause39, clause40, clause41, clause42, clause43, clause44, clause45, clause46, clause47, clause48, clause49, clause50, clause51, clause52, clause53, clause54]

theorem clauses_hold (S : Setting a h b c e f X) (hbox : box.Holds phys) (hs : AllHold (SFact.Holds W) facts) : ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨UpperPairSidePair.equation_clause hs relation0 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation1 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation2 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation3 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation4 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation5 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation6 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation7 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation8 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation9 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation10 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation11 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation12 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation13 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation14 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation15 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation16 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation17 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation18 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation19 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation20 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation21 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation22 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation23 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation24 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation25 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation26 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation27 false (by decide) (by decide +kernel),
   clause28_holds S hbox hs,
   clause29_holds S hs,
   clause30_holds S hs,
   clause31_holds S hs,
   clause32_holds S hs,
   clause33_holds S hs,
   UpperPairSidePair.equation_clause hs relation34 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation35 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation36 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation37 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation38 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation39 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation40 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation41 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation42 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation43 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation44 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation45 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation46 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation47 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation48 false (by decide) (by decide +kernel),
   clause49_holds S hs,
   UpperPairSidePair.equation_clause hs relation50 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation51 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation52 true (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation53 false (by decide) (by decide +kernel),
   UpperPairSidePair.equation_clause hs relation54 true (by decide) (by decide +kernel),List.forall_mem_nil _⟩

def steps0 : List Step :=
  [.regular ⟨.polynomial 0,[59, 45, 57, 53, 11],⟨areaIndex (0,2,5),true,(19/200)⟩⟩, .regular ⟨.polynomial 1,[37, 32, 36, 33, 4],⟨areaIndex (1,3,8),true,(14463/125000)⟩⟩,
   .regular ⟨.polynomial 2,[55, 27, 52, 30, 12],⟨areaIndex (2,4,9),true,(109741/1000000)⟩⟩, .regular ⟨.polynomial 3,[30, 24, 29, 26, 3],⟨areaIndex (2,3,7),true,(148639/1000000)⟩⟩,
   .regular ⟨.polynomial 4,[52, 2, 51, 39, 16],⟨areaIndex (3,5,8),true,(747/8000)⟩⟩, .regular ⟨.polynomial 5,[45, 0, 40, 27, 7],⟨areaIndex (1,5,8),true,(227321/1000000)⟩⟩,
   .regular ⟨.polynomial 6,[42, 57, 23, 65, 38, 60, 15],⟨areaIndex (1,3,8),true,(134841/1000000)⟩⟩, .regular ⟨.polynomial 7,[48, 54, 39, 61, 45, 56, 19],⟨areaIndex (2,4,8),true,(4587/31250)⟩⟩,
   .regular ⟨.polynomial 8,[60, 1, 29, 66, 59, 42, 14],⟨areaIndex (0,7,8),true,(110017/1000000)⟩⟩, .regular ⟨.polynomial 9,[32, 2, 30, 44, 31, 43, 15],⟨areaIndex (5,7,8),true,(6221/40000)⟩⟩,
   .regular ⟨.polynomial 10,[64, 42, 57, 51, 61, 46, 21],⟨areaIndex (2,3,8),true,(176653/1000000)⟩⟩, .regular ⟨.polynomial 11,[55, 8, 24, 64, 54, 3, 12],⟨areaIndex (0,8,9),true,(20067/200000)⟩⟩]

def state0 : List Endpoint :=
  [⟨areaIndex (0,8,9),true,(20067/200000)⟩, ⟨areaIndex (2,3,8),true,(176653/1000000)⟩, ⟨areaIndex (5,7,8),true,(6221/40000)⟩,
   ⟨areaIndex (0,7,8),true,(110017/1000000)⟩, ⟨areaIndex (2,4,8),true,(4587/31250)⟩, ⟨areaIndex (1,3,8),true,(134841/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(227321/1000000)⟩, ⟨areaIndex (3,5,8),true,(747/8000)⟩, ⟨areaIndex (2,3,7),true,(148639/1000000)⟩,
   ⟨areaIndex (2,4,9),true,(109741/1000000)⟩, ⟨areaIndex (1,3,8),true,(14463/125000)⟩, ⟨areaIndex (0,2,5),true,(19/200)⟩] ++ seeds

theorem steps0_checked : replay facts clauses seeds steps0 = some state0 := by decide +kernel

def steps1 : List Step :=
  [.regular ⟨.polynomial 12,[61, 34, 29, 11, 59, 36, 14],⟨areaIndex (0,4,8),true,(55199/500000)⟩⟩, .regular ⟨.polynomial 13,[49, 36, 31, 53, 47, 37, 15],⟨areaIndex (1,4,7),true,(20179/200000)⟩⟩,
   .regular ⟨.polynomial 14,[50, 36, 31, 54, 46, 41, 15],⟨areaIndex (1,3,8),true,(9013/62500)⟩⟩, .regular ⟨.polynomial 15,[39, 62, 60, 4, 14, 32, 24],⟨areaIndex (3,5,8),true,(101931/1000000)⟩⟩,
   .regular ⟨.polynomial 16,[48, 62, 3, 49, 72, 32, 27],⟨areaIndex (3,8,9),true,(3741/40000)⟩⟩, .regular ⟨.polynomial 17,[50, 4, 63, 49, 72, 34, 29],⟨areaIndex (4,8,9),true,(1003/10000)⟩⟩,
   .regular ⟨.polynomial 18,[46, 8, 37, 39, 45, 32, 19],⟨areaIndex (3,7,8),true,(1656/15625)⟩⟩, .regular ⟨.polynomial 19,[54, 61, 67, 48, 76, 34, 31],⟨areaIndex (5,7,9),true,(20261/200000)⟩⟩,
   .regular ⟨.polynomial 20,[76, 67, 5],⟨areaIndex (0,1,3),true,(200899/500000)⟩⟩, .regular ⟨.polynomial 21,[73, 12, 42],⟨areaIndex (0,2,8),true,(296017/1000000)⟩⟩,
   .regular ⟨.polynomial 22,[9, 13, 36],⟨areaIndex (0,4,7),true,(62683/200000)⟩⟩, .regular ⟨.polynomial 23,[62, 57, 19],⟨areaIndex (1,2,3),true,(334639/1000000)⟩⟩]

def state1 : List Endpoint :=
  [⟨areaIndex (1,2,3),true,(334639/1000000)⟩, ⟨areaIndex (0,4,7),true,(62683/200000)⟩, ⟨areaIndex (0,2,8),true,(296017/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(200899/500000)⟩, ⟨areaIndex (5,7,9),true,(20261/200000)⟩, ⟨areaIndex (3,7,8),true,(1656/15625)⟩,
   ⟨areaIndex (4,8,9),true,(1003/10000)⟩, ⟨areaIndex (3,8,9),true,(3741/40000)⟩, ⟨areaIndex (3,5,8),true,(101931/1000000)⟩,
   ⟨areaIndex (1,3,8),true,(9013/62500)⟩, ⟨areaIndex (1,4,7),true,(20179/200000)⟩, ⟨areaIndex (0,4,8),true,(55199/500000)⟩] ++ state0

theorem steps1_checked : replay facts clauses state0 steps1 = some state1 := by decide +kernel

def steps2 : List Step :=
  [.regular ⟨.polynomial 24,[47, 45, 14],⟨areaIndex (2,5,8),true,(13661/40000)⟩⟩, .regular ⟨.polynomial 25,[48, 45, 5],⟨areaIndex (2,5,9),true,(57461/200000)⟩⟩,
   .regular ⟨.polynomial 26,[10, 7, 16],⟨areaIndex (3,5,7),true,(4543/12500)⟩⟩, .regular ⟨.polynomial 27,[11, 10, 40],⟨areaIndex (3,5,9),true,(36057/125000)⟩⟩,
   .regular ⟨.polynomial 28,[2],⟨areaIndex (4,5,9),false,(142539/200000)⟩⟩, .regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(334639/1000000)⟩⟩,
   .regular ⟨.polynomial 30,[49],⟨areaIndex (2,3,5),false,(907/1000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[42, 63, 18, 87, 85, 7, 59],⟨areaIndex (2,3,8),true,(109641/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[42, 0, 79, 10, 77, 56, 51],⟨areaIndex (4,5,8),true,(1947/12500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[39, 29, 67, 72, 65, 25, 50],⟨areaIndex (4,7,8),true,(100429/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[38, 55, 64, 73, 91, 33, 78],⟨areaIndex (0,5,7),true,(3733/40000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[39, 56, 65, 74, 71, 63, 52],⟨areaIndex (3,4,7),true,(108701/1000000)⟩⟩]

def state2 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(108701/1000000)⟩, ⟨areaIndex (0,5,7),true,(3733/40000)⟩, ⟨areaIndex (4,7,8),true,(100429/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(1947/12500)⟩, ⟨areaIndex (2,3,8),true,(109641/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩,
   ⟨areaIndex (1,2,5),true,(334639/1000000)⟩, ⟨areaIndex (4,5,9),false,(142539/200000)⟩, ⟨areaIndex (3,5,9),true,(36057/125000)⟩,
   ⟨areaIndex (3,5,7),true,(4543/12500)⟩, ⟨areaIndex (2,5,9),true,(57461/200000)⟩, ⟨areaIndex (2,5,8),true,(13661/40000)⟩] ++ state1

theorem steps2_checked : replay facts clauses state1 steps2 = some state2 := by decide +kernel

def steps3 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,2,3, false⟩,[39, 3, 30, 68, 12, 64, 63],⟨areaIndex (2,3,8),true,(219703/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[40, 4, 31, 69, 71, 1, 10],⟨areaIndex (3,7,8),true,(62799/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,9, true⟩,[41, 5, 32, 70, 71, 54, 10],⟨areaIndex (3,8,9),true,(29303/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,1, false⟩,[8, 12, 62, 35, 98, 18, 96],⟨areaIndex (0,1,7),true,(62331/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[9, 24, 15, 3, 99, 19, 97],⟨areaIndex (0,1,8),true,(8371/40000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[10, 25, 16, 4, 11, 76],⟨areaIndex (1,5,8),true,(61149/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[43, 9, 17, 34, 43],⟨areaIndex (4,5,8),false,(392727/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[43, 33, 64, 66, 13, 81],⟨areaIndex (1,2,7),true,(21407/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[44, 34, 65, 67, 71, 7],⟨areaIndex (2,3,7),true,(40633/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[45, 35, 66, 68, 69, 37],⟨areaIndex (2,4,7),true,(4583/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,3,9, true⟩,[46, 36, 67, 69, 71, 18, 7],⟨areaIndex (3,7,9),true,(136427/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,4,5, true⟩,[47, 37, 68, 70, 48, 4],⟨areaIndex (4,5,7),false,(128437/200000)⟩⟩]

def state3 : List Endpoint :=
  [⟨areaIndex (4,5,7),false,(128437/200000)⟩, ⟨areaIndex (3,7,9),true,(136427/1000000)⟩, ⟨areaIndex (2,4,7),true,(4583/31250)⟩,
   ⟨areaIndex (2,3,7),true,(40633/250000)⟩, ⟨areaIndex (1,2,7),true,(21407/200000)⟩, ⟨areaIndex (4,5,8),false,(392727/1000000)⟩,
   ⟨areaIndex (1,5,8),true,(61149/200000)⟩, ⟨areaIndex (0,1,8),true,(8371/40000)⟩, ⟨areaIndex (0,1,7),true,(62331/500000)⟩,
   ⟨areaIndex (3,8,9),true,(29303/200000)⟩, ⟨areaIndex (3,7,8),true,(62799/500000)⟩, ⟨areaIndex (2,3,8),true,(219703/1000000)⟩] ++ state2

theorem steps3_checked : replay facts clauses state2 steps3 = some state3 := by decide +kernel

def steps4 : List Step :=
  [.regular ⟨.barycentric ⟨(4,5,7), 8,2,3, false⟩,[0, 38, 14, 15, 76, 75, 3],⟨areaIndex (2,3,8),true,(22229/100000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[20, 62, 31, 16, 26, 14, 91],⟨areaIndex (0,7,8),true,(121807/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[71, 12],⟨areaIndex (0,2,3),true,(90681/125000)⟩⟩, .regular ⟨.polynomial 32,[72, 13],⟨areaIndex (2,3,5),true,(90681/125000)⟩⟩,
   .regular ⟨.polynomial 33,[73, 18],⟨areaIndex (2,4,5),true,(700279/1000000)⟩⟩, .regular ⟨.polynomial 34,[12, 100, 38],⟨areaIndex (0,1,3),true,(446483/1000000)⟩⟩,
   .regular ⟨.polynomial 35,[14, 96, 83],⟨areaIndex (0,1,9),true,(155331/500000)⟩⟩, .regular ⟨.polynomial 36,[107, 5, 76],⟨areaIndex (0,2,8),true,(307807/1000000)⟩⟩,
   .regular ⟨.polynomial 37,[103, 44, 17],⟨areaIndex (0,3,9),true,(6797/20000)⟩⟩, .regular ⟨.polynomial 38,[13, 43, 11],⟨areaIndex (1,2,4),true,(177293/500000)⟩⟩,
   .regular ⟨.polynomial 39,[14, 88, 79],⟨areaIndex (1,2,8),true,(58607/200000)⟩⟩, .regular ⟨.polynomial 40,[93, 88, 12],⟨areaIndex (1,3,9),true,(322427/1000000)⟩⟩]

def state4 : List Endpoint :=
  [⟨areaIndex (1,3,9),true,(322427/1000000)⟩, ⟨areaIndex (1,2,8),true,(58607/200000)⟩, ⟨areaIndex (1,2,4),true,(177293/500000)⟩,
   ⟨areaIndex (0,3,9),true,(6797/20000)⟩, ⟨areaIndex (0,2,8),true,(307807/1000000)⟩, ⟨areaIndex (0,1,9),true,(155331/500000)⟩,
   ⟨areaIndex (0,1,3),true,(446483/1000000)⟩, ⟨areaIndex (2,4,5),true,(700279/1000000)⟩, ⟨areaIndex (2,3,5),true,(90681/125000)⟩,
   ⟨areaIndex (0,2,3),true,(90681/125000)⟩, ⟨areaIndex (0,7,8),true,(121807/1000000)⟩, ⟨areaIndex (2,3,8),true,(22229/100000)⟩] ++ state3

theorem steps4_checked : replay facts clauses state3 steps4 = some state4 := by decide +kernel

def steps5 : List Step :=
  [.regular ⟨.polynomial 41,[30, 81, 1, 83, 60],⟨areaIndex (1,2,7),true,(109483/1000000)⟩⟩, .regular ⟨.polynomial 3,[9, 82, 12, 84, 61],⟨areaIndex (2,3,7),true,(165311/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[119, 9, 107, 32, 65],⟨areaIndex (0,2,5),true,(109243/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 110, 95, 12, 4, 112, 75],⟨areaIndex (2,4,8),true,(2009/12500)⟩⟩,
   .regular ⟨.polynomial 8,[116, 49, 85, 10, 8, 98, 70],⟨areaIndex (0,7,8),true,(124109/1000000)⟩⟩, .regular ⟨.polynomial 9,[88, 50, 86, 100, 40, 99, 71],⟨areaIndex (5,7,8),true,(10341/62500)⟩⟩,
   .regular ⟨.polynomial 43,[94, 24, 85, 7, 14, 98, 67],⟨areaIndex (1,3,8),true,(18599/125000)⟩⟩, .regular ⟨.polynomial 44,[13, 42, 0, 4, 114, 37, 36],⟨areaIndex (0,1,8),true,(220353/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[117, 43, 85, 5, 115, 15, 37],⟨areaIndex (0,4,8),true,(124209/1000000)⟩⟩, .regular ⟨.polynomial 13,[105, 92, 33, 39, 103, 16, 38],⟨areaIndex (1,4,7),true,(128671/1000000)⟩⟩,
   .regular ⟨.polynomial 14,[106, 45, 87, 40, 102, 18, 71],⟨areaIndex (1,3,8),true,(175269/1000000)⟩⟩, .regular ⟨.polynomial 45,[105, 46, 33, 41, 0, 94, 40],⟨areaIndex (1,7,8),true,(99329/1000000)⟩⟩]

def state5 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(99329/1000000)⟩, ⟨areaIndex (1,3,8),true,(175269/1000000)⟩, ⟨areaIndex (1,4,7),true,(128671/1000000)⟩,
   ⟨areaIndex (0,4,8),true,(124209/1000000)⟩, ⟨areaIndex (0,1,8),true,(220353/1000000)⟩, ⟨areaIndex (1,3,8),true,(18599/125000)⟩,
   ⟨areaIndex (5,7,8),true,(10341/62500)⟩, ⟨areaIndex (0,7,8),true,(124109/1000000)⟩, ⟨areaIndex (2,4,8),true,(2009/12500)⟩,
   ⟨areaIndex (0,2,5),true,(109243/1000000)⟩, ⟨areaIndex (2,3,7),true,(165311/1000000)⟩, ⟨areaIndex (1,2,7),true,(109483/1000000)⟩] ++ state4

theorem steps5_checked : replay facts clauses state4 steps5 = some state5 := by decide +kernel

def steps6 : List Step :=
  [.regular ⟨.polynomial 15,[19, 119, 117, 23, 9, 89, 81],⟨areaIndex (3,5,8),true,(21783/200000)⟩⟩, .regular ⟨.polynomial 17,[13, 4, 16, 105, 18, 90, 85],⟨areaIndex (4,8,9),true,(121951/1000000)⟩⟩,
   .regular ⟨.polynomial 19,[109, 116, 122, 103, 131, 27, 86],⟨areaIndex (5,7,9),true,(106203/1000000)⟩⟩, .regular ⟨.polynomial 20,[7, 122, 4],⟨areaIndex (0,1,3),true,(244311/500000)⟩⟩,
   .regular ⟨.polynomial 21,[128, 11, 97],⟨areaIndex (0,2,8),true,(310109/1000000)⟩⟩, .regular ⟨.polynomial 22,[8, 12, 43],⟨areaIndex (0,4,7),true,(348747/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[17, 112, 16],⟨areaIndex (1,2,3),true,(183897/500000)⟩⟩, .regular ⟨.polynomial 46,[18, 7, 100],⟨areaIndex (1,2,8),true,(75453/250000)⟩⟩,
   .regular ⟨.polynomial 24,[103, 101, 14],⟨areaIndex (2,5,8),true,(10983/31250)⟩⟩, .regular ⟨.polynomial 25,[104, 101, 6],⟨areaIndex (2,5,9),true,(292203/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[9, 44, 16],⟨areaIndex (3,5,7),true,(399969/1000000)⟩⟩, .regular ⟨.polynomial 28,[1],⟨areaIndex (4,5,9),false,(707797/1000000)⟩⟩]

def state6 : List Endpoint :=
  [⟨areaIndex (4,5,9),false,(707797/1000000)⟩, ⟨areaIndex (3,5,7),true,(399969/1000000)⟩, ⟨areaIndex (2,5,9),true,(292203/1000000)⟩,
   ⟨areaIndex (2,5,8),true,(10983/31250)⟩, ⟨areaIndex (1,2,8),true,(75453/250000)⟩, ⟨areaIndex (1,2,3),true,(183897/500000)⟩,
   ⟨areaIndex (0,4,7),true,(348747/1000000)⟩, ⟨areaIndex (0,2,8),true,(310109/1000000)⟩, ⟨areaIndex (0,1,3),true,(244311/500000)⟩,
   ⟨areaIndex (5,7,9),true,(106203/1000000)⟩, ⟨areaIndex (4,8,9),true,(121951/1000000)⟩, ⟨areaIndex (3,5,8),true,(21783/200000)⟩] ++ state5

theorem steps6_checked : replay facts clauses state5 steps6 = some state6 := by decide +kernel

def steps7 : List Step :=
  [.regular ⟨.polynomial 29,[5],⟨areaIndex (1,2,5),true,(183897/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[96, 117, 16, 17, 34, 6, 113],⟨areaIndex (2,3,8),true,(23229/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[96, 0, 133, 9, 131, 33, 105],⟨areaIndex (4,5,8),true,(2444/15625)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[93, 25, 121, 26, 119, 23, 104],⟨areaIndex (4,7,8),true,(51177/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,0,5, true⟩,[92, 109, 16, 27, 145, 25, 132],⟨areaIndex (0,5,7),true,(5989/62500)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[93, 110, 17, 28, 125, 117, 106],⟨areaIndex (3,4,7),true,(108989/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[93, 3, 48, 122, 124, 0, 7],⟨areaIndex (3,7,8),true,(130951/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[60, 8, 114, 29, 40, 28],⟨areaIndex (0,2,7),true,(18859/200000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[61, 19, 11, 6, 151, 16, 149],⟨areaIndex (0,1,8),true,(2463/10000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[62, 20, 12, 7, 8, 128],⟨areaIndex (1,5,8),true,(3201/10000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[94, 28, 115, 117, 9, 14],⟨areaIndex (1,2,7),true,(116797/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[95, 29, 116, 118, 43, 9],⟨areaIndex (2,3,7),true,(10441/62500)⟩⟩]

def state7 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(10441/62500)⟩, ⟨areaIndex (1,2,7),true,(116797/1000000)⟩, ⟨areaIndex (1,5,8),true,(3201/10000)⟩,
   ⟨areaIndex (0,1,8),true,(2463/10000)⟩, ⟨areaIndex (0,2,7),true,(18859/200000)⟩, ⟨areaIndex (3,7,8),true,(130951/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(108989/1000000)⟩, ⟨areaIndex (0,5,7),true,(5989/62500)⟩, ⟨areaIndex (4,7,8),true,(51177/500000)⟩,
   ⟨areaIndex (4,5,8),true,(2444/15625)⟩, ⟨areaIndex (2,3,8),true,(23229/100000)⟩, ⟨areaIndex (1,2,5),true,(183897/500000)⟩] ++ state6

theorem steps7_checked : replay facts clauses state6 steps7 = some state7 := by decide +kernel

def steps8 : List Step :=
  [.regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[96, 30, 117, 119, 43, 32],⟨areaIndex (2,4,7),true,(75091/500000)⟩⟩, .regular ⟨.barycentric ⟨(4,5,9), 8,0,7, false⟩,[13, 110, 23, 10, 19, 8, 139],⟨areaIndex (0,7,8),true,(12709/100000)⟩⟩,
   .regular ⟨.polynomial 31,[119, 7],⟨areaIndex (0,2,3),true,(730801/1000000)⟩⟩, .regular ⟨.polynomial 32,[120, 8],⟨areaIndex (2,3,5),true,(730801/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[121, 12],⟨areaIndex (2,4,5),true,(175551/250000)⟩⟩, .regular ⟨.polynomial 34,[8, 148, 30],⟨areaIndex (0,1,3),true,(514569/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[10, 4, 123],⟨areaIndex (0,2,8),true,(62877/200000)⟩⟩, .regular ⟨.polynomial 38,[8, 33, 6],⟨areaIndex (1,2,4),true,(7913/20000)⟩⟩,
   .regular ⟨.polynomial 39,[9, 32, 125],⟨areaIndex (1,2,8),true,(154563/500000)⟩⟩, .regular ⟨.polynomial 47,[6, 128, 42, 9, 74],⟨areaIndex (0,2,7),true,(47527/500000)⟩⟩,
   .regular ⟨.polynomial 41,[21, 127, 1, 129, 106],⟨areaIndex (1,2,7),true,(118073/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 128, 21, 130, 107],⟨areaIndex (2,3,7),true,(167989/1000000)⟩⟩]

def state8 : List Endpoint :=
  [⟨areaIndex (2,3,7),true,(167989/1000000)⟩, ⟨areaIndex (1,2,7),true,(118073/1000000)⟩, ⟨areaIndex (0,2,7),true,(47527/500000)⟩,
   ⟨areaIndex (1,2,8),true,(154563/500000)⟩, ⟨areaIndex (1,2,4),true,(7913/20000)⟩, ⟨areaIndex (0,2,8),true,(62877/200000)⟩,
   ⟨areaIndex (0,1,3),true,(514569/1000000)⟩, ⟨areaIndex (2,4,5),true,(175551/250000)⟩, ⟨areaIndex (2,3,5),true,(730801/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(730801/1000000)⟩, ⟨areaIndex (0,7,8),true,(12709/100000)⟩, ⟨areaIndex (2,4,7),true,(75091/500000)⟩] ++ state7

theorem steps8_checked : replay facts clauses state7 steps8 = some state8 := by decide +kernel

def steps9 : List Step :=
  [.regular ⟨.polynomial 42,[165, 7, 153, 23, 111],⟨areaIndex (0,2,5),true,(56473/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 156, 141, 10, 4, 158, 121],⟨areaIndex (2,4,8),true,(168091/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 39, 131, 8, 7, 144, 116],⟨areaIndex (0,7,8),true,(139247/1000000)⟩⟩, .regular ⟨.polynomial 9,[134, 40, 132, 146, 30, 145, 117],⟨areaIndex (5,7,8),true,(85559/500000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 31, 41, 3, 159, 27, 81],⟨areaIndex (0,1,8),true,(258929/1000000)⟩⟩, .regular ⟨.polynomial 12,[162, 32, 130, 4, 160, 12, 82],⟨areaIndex (0,4,8),true,(25197/200000)⟩⟩,
   .regular ⟨.polynomial 13,[150, 137, 24, 29, 148, 13, 83],⟨areaIndex (1,4,7),true,(66479/500000)⟩⟩, .regular ⟨.polynomial 14,[151, 34, 132, 30, 147, 15, 116],⟨areaIndex (1,3,8),true,(181177/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[150, 35, 25, 31, 0, 139, 85],⟨areaIndex (1,7,8),true,(21543/200000)⟩⟩, .regular ⟨.polynomial 15,[16, 164, 162, 31, 8, 134, 126],⟨areaIndex (3,5,8),true,(22113/200000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 165, 2],⟨areaIndex (0,1,3),true,(266553/500000)⟩⟩, .regular ⟨.polynomial 21,[13, 8, 140],⟨areaIndex (0,2,8),true,(327301/1000000)⟩⟩]

def state9 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(327301/1000000)⟩, ⟨areaIndex (0,1,3),true,(266553/500000)⟩, ⟨areaIndex (3,5,8),true,(22113/200000)⟩,
   ⟨areaIndex (1,7,8),true,(21543/200000)⟩, ⟨areaIndex (1,3,8),true,(181177/1000000)⟩, ⟨areaIndex (1,4,7),true,(66479/500000)⟩,
   ⟨areaIndex (0,4,8),true,(25197/200000)⟩, ⟨areaIndex (0,1,8),true,(258929/1000000)⟩, ⟨areaIndex (5,7,8),true,(85559/500000)⟩,
   ⟨areaIndex (0,7,8),true,(139247/1000000)⟩, ⟨areaIndex (2,4,8),true,(168091/1000000)⟩, ⟨areaIndex (0,2,5),true,(56473/500000)⟩] ++ state8

theorem steps9_checked : replay facts clauses state8 steps9 = some state9 := by decide +kernel

def steps10 : List Step :=
  [.regular ⟨.polynomial 23,[13, 154, 12],⟨areaIndex (1,2,3),true,(189531/500000)⟩⟩, .regular ⟨.polynomial 46,[14, 4, 142],⟨areaIndex (1,2,8),true,(79697/250000)⟩⟩,
   .regular ⟨.polynomial 24,[145, 143, 10],⟨areaIndex (2,5,8),true,(178559/500000)⟩⟩, .regular ⟨.polynomial 26,[5, 32, 11],⟨areaIndex (3,5,7),true,(206317/500000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(189531/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[136, 157, 11, 12, 26, 4, 153],⟨areaIndex (2,3,8),true,(29419/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[136, 0, 173, 6, 171, 25, 145],⟨areaIndex (4,5,8),true,(156617/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[133, 19, 161, 20, 159, 17, 144],⟨areaIndex (4,7,8),true,(25843/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[132, 149, 11, 21, 164, 156, 145],⟨areaIndex (3,4,7),true,(10937/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[132, 2, 35, 161, 163, 0, 5],⟨areaIndex (3,7,8),true,(132687/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[99, 6, 153, 22, 31, 21],⟨areaIndex (0,2,7),true,(23963/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,0,1, false⟩,[100, 13, 8, 5, 190, 12, 188],⟨areaIndex (0,1,8),true,(53257/200000)⟩⟩]

def state10 : List Endpoint :=
  [⟨areaIndex (0,1,8),true,(53257/200000)⟩, ⟨areaIndex (0,2,7),true,(23963/250000)⟩, ⟨areaIndex (3,7,8),true,(132687/1000000)⟩,
   ⟨areaIndex (3,4,7),true,(10937/100000)⟩, ⟨areaIndex (4,7,8),true,(25843/250000)⟩, ⟨areaIndex (4,5,8),true,(156617/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(29419/125000)⟩, ⟨areaIndex (1,2,5),true,(189531/500000)⟩, ⟨areaIndex (3,5,7),true,(206317/500000)⟩,
   ⟨areaIndex (2,5,8),true,(178559/500000)⟩, ⟨areaIndex (1,2,8),true,(79697/250000)⟩, ⟨areaIndex (1,2,3),true,(189531/500000)⟩] ++ state9

theorem steps10_checked : replay facts clauses state9 steps10 = some state10 := by decide +kernel

def steps11 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[101, 14, 9, 6, 7, 167],⟨areaIndex (1,5,8),true,(81647/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[133, 21, 154, 156, 8, 11],⟨areaIndex (1,2,7),true,(30431/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[134, 22, 155, 157, 34, 8],⟨areaIndex (2,3,7),true,(42131/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[135, 23, 156, 158, 34, 25],⟨areaIndex (2,4,7),true,(151803/1000000)⟩⟩,
   .regular ⟨.polynomial 31,[157, 6],⟨areaIndex (0,2,3),true,(732537/1000000)⟩⟩, .regular ⟨.polynomial 32,[158, 7],⟨areaIndex (2,3,5),true,(732537/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[159, 10],⟨areaIndex (2,4,5),true,(351611/500000)⟩⟩, .regular ⟨.polynomial 34,[7, 186, 23],⟨areaIndex (0,1,3),true,(270231/500000)⟩⟩,
   .regular ⟨.polynomial 36,[9, 29, 161],⟨areaIndex (0,2,8),true,(328099/1000000)⟩⟩, .regular ⟨.polynomial 38,[7, 26, 5],⟨areaIndex (1,2,4),true,(81297/200000)⟩⟩,
   .regular ⟨.polynomial 39,[8, 25, 163],⟨areaIndex (1,2,8),true,(322439/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 166, 34, 8, 112],⟨areaIndex (0,2,7),true,(96097/1000000)⟩⟩]

def state11 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(96097/1000000)⟩, ⟨areaIndex (1,2,8),true,(322439/1000000)⟩, ⟨areaIndex (1,2,4),true,(81297/200000)⟩,
   ⟨areaIndex (0,2,8),true,(328099/1000000)⟩, ⟨areaIndex (0,1,3),true,(270231/500000)⟩, ⟨areaIndex (2,4,5),true,(351611/500000)⟩,
   ⟨areaIndex (2,3,5),true,(732537/1000000)⟩, ⟨areaIndex (0,2,3),true,(732537/1000000)⟩, ⟨areaIndex (2,4,7),true,(151803/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(42131/250000)⟩, ⟨areaIndex (1,2,7),true,(30431/250000)⟩, ⟨areaIndex (1,5,8),true,(81647/250000)⟩] ++ state10

theorem steps11_checked : replay facts clauses state10 steps11 = some state11 := by decide +kernel

def steps12 : List Step :=
  [.regular ⟨.polynomial 41,[19, 165, 1, 167, 144],⟨areaIndex (1,2,7),true,(122361/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 166, 19, 168, 145],⟨areaIndex (2,3,7),true,(84413/500000)⟩⟩,
   .regular ⟨.polynomial 42,[203, 7, 191, 21, 149],⟨areaIndex (0,2,5),true,(114243/1000000)⟩⟩, .regular ⟨.polynomial 7,[5, 194, 179, 10, 4, 196, 159],⟨areaIndex (2,4,8),true,(42819/250000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 32, 169, 8, 7, 182, 154],⟨areaIndex (0,7,8),true,(145833/1000000)⟩⟩, .regular ⟨.polynomial 9,[172, 33, 170, 184, 26, 183, 155],⟨areaIndex (5,7,8),true,(43179/250000)⟩⟩,
   .regular ⟨.polynomial 44,[10, 27, 34, 3, 197, 25, 119],⟨areaIndex (0,1,8),true,(137243/500000)⟩⟩, .regular ⟨.polynomial 12,[200, 28, 168, 4, 198, 12, 120],⟨areaIndex (0,4,8),true,(25381/200000)⟩⟩,
   .regular ⟨.polynomial 13,[188, 175, 23, 27, 186, 13, 121],⟨areaIndex (1,4,7),true,(8411/62500)⟩⟩, .regular ⟨.polynomial 14,[189, 30, 170, 28, 185, 15, 154],⟨areaIndex (1,3,8),true,(459/2500)⟩⟩,
   .regular ⟨.polynomial 45,[188, 31, 24, 29, 0, 177, 123],⟨areaIndex (1,7,8),true,(6931/62500)⟩⟩, .regular ⟨.polynomial 15,[16, 202, 200, 29, 8, 172, 164],⟨areaIndex (3,5,8),true,(27783/250000)⟩⟩]

def state12 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(27783/250000)⟩, ⟨areaIndex (1,7,8),true,(6931/62500)⟩, ⟨areaIndex (1,3,8),true,(459/2500)⟩,
   ⟨areaIndex (1,4,7),true,(8411/62500)⟩, ⟨areaIndex (0,4,8),true,(25381/200000)⟩, ⟨areaIndex (0,1,8),true,(137243/500000)⟩,
   ⟨areaIndex (5,7,8),true,(43179/250000)⟩, ⟨areaIndex (0,7,8),true,(145833/1000000)⟩, ⟨areaIndex (2,4,8),true,(42819/250000)⟩,
   ⟨areaIndex (0,2,5),true,(114243/1000000)⟩, ⟨areaIndex (2,3,7),true,(84413/500000)⟩, ⟨areaIndex (1,2,7),true,(122361/1000000)⟩] ++ state11

theorem steps12_checked : replay facts clauses state11 steps12 = some state12 := by decide +kernel

def steps13 : List Step :=
  [.regular ⟨.polynomial 20,[5, 203, 2],⟨areaIndex (0,1,3),true,(275543/500000)⟩⟩, .regular ⟨.polynomial 21,[13, 8, 178],⟨areaIndex (0,2,8),true,(33493/100000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 192, 12],⟨areaIndex (1,2,3),true,(384187/1000000)⟩⟩, .regular ⟨.polynomial 46,[14, 4, 180],⟨areaIndex (1,2,8),true,(326257/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[183, 181, 10],⟨areaIndex (2,5,8),true,(89679/250000)⟩⟩, .regular ⟨.polynomial 26,[5, 31, 11],⟨areaIndex (3,5,7),true,(83307/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(384187/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[174, 195, 11, 12, 26, 4, 191],⟨areaIndex (2,3,8),true,(236717/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[174, 0, 211, 6, 209, 25, 183],⟨areaIndex (4,5,8),true,(156723/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[171, 19, 199, 20, 197, 17, 182],⟨areaIndex (4,7,8),true,(25953/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[170, 187, 11, 21, 202, 194, 183],⟨areaIndex (3,4,7),true,(54757/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[170, 2, 34, 199, 201, 0, 5],⟨areaIndex (3,7,8),true,(133273/1000000)⟩⟩]

def state13 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(133273/1000000)⟩, ⟨areaIndex (3,4,7),true,(54757/500000)⟩, ⟨areaIndex (4,7,8),true,(25953/250000)⟩,
   ⟨areaIndex (4,5,8),true,(156723/1000000)⟩, ⟨areaIndex (2,3,8),true,(236717/1000000)⟩, ⟨areaIndex (1,2,5),true,(384187/1000000)⟩,
   ⟨areaIndex (3,5,7),true,(83307/200000)⟩, ⟨areaIndex (2,5,8),true,(89679/250000)⟩, ⟨areaIndex (1,2,8),true,(326257/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(384187/1000000)⟩, ⟨areaIndex (0,2,8),true,(33493/100000)⟩, ⟨areaIndex (0,1,3),true,(275543/500000)⟩] ++ state12

theorem steps13_checked : replay facts clauses state12 steps13 = some state13 := by decide +kernel

def steps14 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[137, 6, 191, 22, 31, 21],⟨areaIndex (0,2,7),true,(12047/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[138, 13, 8, 5, 6, 204],⟨areaIndex (1,5,8),true,(328707/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[170, 20, 191, 193, 7, 10],⟨areaIndex (1,2,7),true,(123921/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[171, 21, 192, 194, 33, 7],⟨areaIndex (2,3,7),true,(21133/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[172, 22, 193, 195, 33, 24],⟨areaIndex (2,4,7),true,(19067/125000)⟩⟩, .regular ⟨.polynomial 31,[194, 5],⟨areaIndex (0,2,3),true,(733123/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[195, 6],⟨areaIndex (2,3,5),true,(733123/1000000)⟩⟩, .regular ⟨.polynomial 33,[196, 9],⟨areaIndex (2,4,5),true,(351831/500000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 27, 197],⟨areaIndex (0,2,8),true,(335209/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 24, 4],⟨areaIndex (1,2,4),true,(411033/1000000)⟩⟩,
   .regular ⟨.polynomial 39,[7, 23, 199],⟨areaIndex (1,2,8),true,(327817/1000000)⟩⟩, .regular ⟨.polynomial 47,[5, 202, 32, 7, 148],⟨areaIndex (0,2,7),true,(48233/500000)⟩⟩]

def state14 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(48233/500000)⟩, ⟨areaIndex (1,2,8),true,(327817/1000000)⟩, ⟨areaIndex (1,2,4),true,(411033/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(335209/1000000)⟩, ⟨areaIndex (2,4,5),true,(351831/500000)⟩, ⟨areaIndex (2,3,5),true,(733123/1000000)⟩,
   ⟨areaIndex (0,2,3),true,(733123/1000000)⟩, ⟨areaIndex (2,4,7),true,(19067/125000)⟩, ⟨areaIndex (2,3,7),true,(21133/125000)⟩,
   ⟨areaIndex (1,2,7),true,(123921/1000000)⟩, ⟨areaIndex (1,5,8),true,(328707/1000000)⟩, ⟨areaIndex (0,2,7),true,(12047/125000)⟩] ++ state13

theorem steps14_checked : replay facts clauses state13 steps14 = some state14 := by decide +kernel

def steps15 : List Step :=
  [.regular ⟨.polynomial 41,[17, 201, 1, 203, 180],⟨areaIndex (1,2,7),true,(124193/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 202, 17, 204, 181],⟨areaIndex (2,3,7),true,(169167/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[239, 6, 227, 19, 185],⟨areaIndex (0,2,5),true,(11483/100000)⟩⟩, .regular ⟨.polynomial 7,[5, 230, 215, 9, 4, 232, 195],⟨areaIndex (2,4,8),true,(172569/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 30, 205, 27, 7, 218, 190],⟨areaIndex (0,7,8),true,(148729/1000000)⟩⟩, .regular ⟨.polynomial 9,[208, 31, 206, 220, 24, 219, 191],⟨areaIndex (5,7,8),true,(21659/125000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 25, 32, 3, 233, 23, 155],⟨areaIndex (0,1,8),true,(28059/100000)⟩⟩, .regular ⟨.polynomial 12,[236, 26, 204, 4, 234, 11, 156],⟨areaIndex (0,4,8),true,(127203/1000000)⟩⟩,
   .regular ⟨.polynomial 13,[224, 211, 21, 25, 222, 12, 157],⟨areaIndex (1,4,7),true,(1353/10000)⟩⟩, .regular ⟨.polynomial 14,[225, 28, 206, 26, 221, 14, 190],⟨areaIndex (1,3,8),true,(184499/1000000)⟩⟩,
   .regular ⟨.polynomial 45,[224, 29, 22, 27, 0, 213, 159],⟨areaIndex (1,7,8),true,(2243/20000)⟩⟩, .regular ⟨.polynomial 15,[15, 238, 236, 27, 8, 208, 200],⟨areaIndex (3,5,8),true,(22277/200000)⟩⟩]

def state15 : List Endpoint :=
  [⟨areaIndex (3,5,8),true,(22277/200000)⟩, ⟨areaIndex (1,7,8),true,(2243/20000)⟩, ⟨areaIndex (1,3,8),true,(184499/1000000)⟩,
   ⟨areaIndex (1,4,7),true,(1353/10000)⟩, ⟨areaIndex (0,4,8),true,(127203/1000000)⟩, ⟨areaIndex (0,1,8),true,(28059/100000)⟩,
   ⟨areaIndex (5,7,8),true,(21659/125000)⟩, ⟨areaIndex (0,7,8),true,(148729/1000000)⟩, ⟨areaIndex (2,4,8),true,(172569/1000000)⟩,
   ⟨areaIndex (0,2,5),true,(11483/100000)⟩, ⟨areaIndex (2,3,7),true,(169167/1000000)⟩, ⟨areaIndex (1,2,7),true,(124193/1000000)⟩] ++ state14

theorem steps15_checked : replay facts clauses state14 steps15 = some state15 := by decide +kernel

def steps16 : List Step :=
  [.regular ⟨.polynomial 20,[5, 239, 2],⟨areaIndex (0,1,3),true,(558089/1000000)⟩⟩, .regular ⟨.polynomial 21,[13, 8, 214],⟨areaIndex (0,2,8),true,(67639/200000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 228, 12],⟨areaIndex (1,2,3),true,(9659/25000)⟩⟩, .regular ⟨.polynomial 46,[14, 4, 216],⟨areaIndex (1,2,8),true,(329343/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[219, 217, 10],⟨areaIndex (2,5,8),true,(44909/125000)⟩⟩, .regular ⟨.polynomial 26,[5, 29, 11],⟨areaIndex (3,5,7),true,(41793/100000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(9659/25000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[211, 9, 246, 12, 16, 0, 168],⟨areaIndex (2,5,8),false,(16639/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[211, 232, 12, 13, 26, 5, 228],⟨areaIndex (2,3,8),true,(237249/1000000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[211, 0, 248, 7, 246, 25, 220],⟨areaIndex (4,5,8),true,(156769/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[208, 20, 236, 21, 234, 18, 219],⟨areaIndex (4,7,8),true,(10399/100000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[207, 224, 12, 22, 239, 231, 220],⟨areaIndex (3,4,7),true,(109571/1000000)⟩⟩]

def state16 : List Endpoint :=
  [⟨areaIndex (3,4,7),true,(109571/1000000)⟩, ⟨areaIndex (4,7,8),true,(10399/100000)⟩, ⟨areaIndex (4,5,8),true,(156769/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(237249/1000000)⟩, ⟨areaIndex (2,5,8),false,(16639/31250)⟩, ⟨areaIndex (1,2,5),true,(9659/25000)⟩,
   ⟨areaIndex (3,5,7),true,(41793/100000)⟩, ⟨areaIndex (2,5,8),true,(44909/125000)⟩, ⟨areaIndex (1,2,8),true,(329343/1000000)⟩,
   ⟨areaIndex (1,2,3),true,(9659/25000)⟩, ⟨areaIndex (0,2,8),true,(67639/200000)⟩, ⟨areaIndex (0,1,3),true,(558089/1000000)⟩] ++ state15

theorem steps16_checked : replay facts clauses state15 steps16 = some state16 := by decide +kernel

def steps17 : List Step :=
  [.regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[207, 2, 34, 236, 238, 0, 6],⟨areaIndex (3,7,8),true,(133481/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[174, 7, 228, 23, 31, 22],⟨areaIndex (0,2,7),true,(24147/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[175, 14, 9, 5, 7, 241],⟨areaIndex (1,5,8),true,(164759/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 21, 228, 230, 8, 11],⟨areaIndex (1,2,7),true,(7813/62500)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 22, 229, 231, 33, 7],⟨areaIndex (2,3,7),true,(169489/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 23, 230, 232, 33, 25],⟨areaIndex (2,4,7),true,(76523/500000)⟩⟩,
   .regular ⟨.polynomial 31,[231, 5],⟨areaIndex (0,2,3),true,(733331/1000000)⟩⟩, .regular ⟨.polynomial 32,[232, 6],⟨areaIndex (2,3,5),true,(733331/1000000)⟩⟩,
   .regular ⟨.polynomial 33,[233, 9],⟨areaIndex (2,4,5),true,(4399/6250)⟩⟩, .regular ⟨.polynomial 36,[7, 28, 234],⟨areaIndex (0,2,8),true,(338317/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 25, 4],⟨areaIndex (1,2,4),true,(206677/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 24, 236],⟨areaIndex (1,2,8),true,(165079/500000)⟩⟩]

def state17 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(165079/500000)⟩, ⟨areaIndex (1,2,4),true,(206677/500000)⟩, ⟨areaIndex (0,2,8),true,(338317/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(4399/6250)⟩, ⟨areaIndex (2,3,5),true,(733331/1000000)⟩, ⟨areaIndex (0,2,3),true,(733331/1000000)⟩,
   ⟨areaIndex (2,4,7),true,(76523/500000)⟩, ⟨areaIndex (2,3,7),true,(169489/1000000)⟩, ⟨areaIndex (1,2,7),true,(7813/62500)⟩,
   ⟨areaIndex (1,5,8),true,(164759/500000)⟩, ⟨areaIndex (0,2,7),true,(24147/250000)⟩, ⟨areaIndex (3,7,8),true,(133481/1000000)⟩] ++ state16

theorem steps17_checked : replay facts clauses state16 steps17 = some state17 := by decide +kernel

def steps18 : List Step :=
  [.regular ⟨.polynomial 47,[5, 239, 33, 7, 185],⟨areaIndex (0,2,7),true,(1933/20000)⟩⟩, .regular ⟨.polynomial 41,[18, 238, 1, 240, 17],⟨areaIndex (1,2,7),true,(2503/20000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 239, 17, 241, 18],⟨areaIndex (2,3,7),true,(84763/500000)⟩⟩, .regular ⟨.polynomial 42,[276, 6, 264, 20, 222],⟨areaIndex (0,2,5),true,(57539/500000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 267, 252, 9, 4, 269, 232],⟨areaIndex (2,4,8),true,(34633/200000)⟩⟩, .regular ⟨.polynomial 8,[4, 31, 242, 28, 7, 255, 227],⟨areaIndex (0,7,8),true,(30061/200000)⟩⟩,
   .regular ⟨.polynomial 9,[245, 32, 243, 257, 25, 256, 228],⟨areaIndex (5,7,8),true,(173473/1000000)⟩⟩, .regular ⟨.polynomial 44,[30, 26, 33, 3, 270, 24, 192],⟨areaIndex (0,1,8),true,(284089/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[273, 27, 241, 4, 271, 11, 193],⟨areaIndex (0,4,8),true,(63657/500000)⟩⟩, .regular ⟨.polynomial 13,[261, 248, 21, 26, 259, 12, 194],⟨areaIndex (1,4,7),true,(27121/200000)⟩⟩,
   .regular ⟨.polynomial 14,[262, 29, 243, 27, 258, 14, 227],⟨areaIndex (1,3,8),true,(92427/500000)⟩⟩, .regular ⟨.polynomial 45,[261, 30, 22, 28, 0, 250, 196],⟨areaIndex (1,7,8),true,(28163/250000)⟩⟩]

def state18 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(28163/250000)⟩, ⟨areaIndex (1,3,8),true,(92427/500000)⟩, ⟨areaIndex (1,4,7),true,(27121/200000)⟩,
   ⟨areaIndex (0,4,8),true,(63657/500000)⟩, ⟨areaIndex (0,1,8),true,(284089/1000000)⟩, ⟨areaIndex (5,7,8),true,(173473/1000000)⟩,
   ⟨areaIndex (0,7,8),true,(30061/200000)⟩, ⟨areaIndex (2,4,8),true,(34633/200000)⟩, ⟨areaIndex (0,2,5),true,(57539/500000)⟩,
   ⟨areaIndex (2,3,7),true,(84763/500000)⟩, ⟨areaIndex (1,2,7),true,(2503/20000)⟩, ⟨areaIndex (0,2,7),true,(1933/20000)⟩] ++ state17

theorem steps18_checked : replay facts clauses state17 steps18 = some state18 := by decide +kernel

def steps19 : List Step :=
  [.regular ⟨.polynomial 15,[15, 275, 273, 27, 8, 245, 237],⟨areaIndex (3,5,8),true,(55743/500000)⟩⟩, .regular ⟨.polynomial 20,[5, 276, 2],⟨areaIndex (0,1,3),true,(561943/1000000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 8, 251],⟨areaIndex (0,2,8),true,(67991/200000)⟩⟩, .regular ⟨.polynomial 23,[13, 265, 12],⟨areaIndex (1,2,3),true,(96919/250000)⟩⟩,
   .regular ⟨.polynomial 46,[14, 4, 253],⟨areaIndex (1,2,8),true,(165401/500000)⟩⟩, .regular ⟨.polynomial 24,[256, 254, 10],⟨areaIndex (2,5,8),true,(359473/1000000)⟩⟩,
   .regular ⟨.polynomial 26,[5, 29, 11],⟨areaIndex (3,5,7),true,(10461/25000)⟩⟩, .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(96919/250000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[248, 9, 283, 12, 16, 0, 205],⟨areaIndex (2,5,8),false,(132951/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[248, 269, 12, 13, 26, 5, 265],⟨areaIndex (2,3,8),true,(23753/100000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[248, 0, 285, 7, 283, 25, 257],⟨areaIndex (4,5,8),true,(39197/250000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[245, 20, 273, 21, 271, 18, 256],⟨areaIndex (4,7,8),true,(104073/1000000)⟩⟩]

def state19 : List Endpoint :=
  [⟨areaIndex (4,7,8),true,(104073/1000000)⟩, ⟨areaIndex (4,5,8),true,(39197/250000)⟩, ⟨areaIndex (2,3,8),true,(23753/100000)⟩,
   ⟨areaIndex (2,5,8),false,(132951/250000)⟩, ⟨areaIndex (1,2,5),true,(96919/250000)⟩, ⟨areaIndex (3,5,7),true,(10461/25000)⟩,
   ⟨areaIndex (2,5,8),true,(359473/1000000)⟩, ⟨areaIndex (1,2,8),true,(165401/500000)⟩, ⟨areaIndex (1,2,3),true,(96919/250000)⟩,
   ⟨areaIndex (0,2,8),true,(67991/200000)⟩, ⟨areaIndex (0,1,3),true,(561943/1000000)⟩, ⟨areaIndex (3,5,8),true,(55743/500000)⟩] ++ state18

theorem steps19_checked : replay facts clauses state18 steps19 = some state19 := by decide +kernel

def steps20 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[244, 261, 12, 22, 276, 268, 257],⟨areaIndex (3,4,7),true,(54797/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[244, 2, 34, 273, 275, 0, 6],⟨areaIndex (3,7,8),true,(133559/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[211, 7, 265, 23, 31, 22],⟨areaIndex (0,2,7),true,(96701/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[212, 14, 9, 5, 7, 278],⟨areaIndex (1,5,8),true,(8247/25000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[7, 21, 265, 267, 8, 11],⟨areaIndex (1,2,7),true,(31411/250000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[8, 22, 266, 268, 33, 7],⟨areaIndex (2,3,7),true,(8489/50000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[9, 23, 267, 269, 33, 25],⟨areaIndex (2,4,7),true,(153367/1000000)⟩⟩, .regular ⟨.polynomial 31,[268, 5],⟨areaIndex (0,2,3),true,(733409/1000000)⟩⟩,
   .regular ⟨.polynomial 32,[269, 6],⟨areaIndex (2,3,5),true,(733409/1000000)⟩⟩, .regular ⟨.polynomial 33,[270, 9],⟨areaIndex (2,4,5),true,(703923/1000000)⟩⟩,
   .regular ⟨.polynomial 36,[7, 28, 271],⟨areaIndex (0,2,8),true,(170003/500000)⟩⟩, .regular ⟨.polynomial 38,[6, 25, 4],⟨areaIndex (1,2,4),true,(51827/125000)⟩⟩]

def state20 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(51827/125000)⟩, ⟨areaIndex (0,2,8),true,(170003/500000)⟩, ⟨areaIndex (2,4,5),true,(703923/1000000)⟩,
   ⟨areaIndex (2,3,5),true,(733409/1000000)⟩, ⟨areaIndex (0,2,3),true,(733409/1000000)⟩, ⟨areaIndex (2,4,7),true,(153367/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(8489/50000)⟩, ⟨areaIndex (1,2,7),true,(31411/250000)⟩, ⟨areaIndex (1,5,8),true,(8247/25000)⟩,
   ⟨areaIndex (0,2,7),true,(96701/1000000)⟩, ⟨areaIndex (3,7,8),true,(133559/1000000)⟩, ⟨areaIndex (3,4,7),true,(54797/500000)⟩] ++ state19

theorem steps20_checked : replay facts clauses state19 steps20 = some state20 := by decide +kernel

def steps21 : List Step :=
  [.regular ⟨.polynomial 39,[7, 24, 273],⟨areaIndex (1,2,8),true,(10353/31250)⟩⟩, .regular ⟨.polynomial 47,[5, 276, 33, 7, 222],⟨areaIndex (0,2,7),true,(96741/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[18, 275, 1, 277, 17],⟨areaIndex (1,2,7),true,(125731/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 276, 17, 278, 18],⟨areaIndex (2,3,7),true,(84897/500000)⟩⟩,
   .regular ⟨.polynomial 42,[313, 6, 301, 20, 259],⟨areaIndex (0,2,5),true,(57613/500000)⟩⟩, .regular ⟨.polynomial 7,[5, 304, 289, 9, 4, 306, 269],⟨areaIndex (2,4,8),true,(173467/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 31, 279, 28, 7, 292, 264],⟨areaIndex (0,7,8),true,(75573/500000)⟩⟩, .regular ⟨.polynomial 9,[282, 32, 280, 294, 25, 293, 265],⟨areaIndex (5,7,8),true,(173549/1000000)⟩⟩,
   .regular ⟨.polynomial 44,[30, 26, 33, 3, 307, 24, 229],⟨areaIndex (0,1,8),true,(5719/20000)⟩⟩, .regular ⟨.polynomial 12,[310, 27, 278, 4, 308, 11, 230],⟨areaIndex (0,4,8),true,(63681/500000)⟩⟩,
   .regular ⟨.polynomial 13,[298, 285, 21, 26, 296, 12, 231],⟨areaIndex (1,4,7),true,(67891/500000)⟩⟩, .regular ⟨.polynomial 14,[299, 29, 280, 27, 295, 14, 264],⟨areaIndex (1,3,8),true,(92519/500000)⟩⟩]

def state21 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(92519/500000)⟩, ⟨areaIndex (1,4,7),true,(67891/500000)⟩, ⟨areaIndex (0,4,8),true,(63681/500000)⟩,
   ⟨areaIndex (0,1,8),true,(5719/20000)⟩, ⟨areaIndex (5,7,8),true,(173549/1000000)⟩, ⟨areaIndex (0,7,8),true,(75573/500000)⟩,
   ⟨areaIndex (2,4,8),true,(173467/1000000)⟩, ⟨areaIndex (0,2,5),true,(57613/500000)⟩, ⟨areaIndex (2,3,7),true,(84897/500000)⟩,
   ⟨areaIndex (1,2,7),true,(125731/1000000)⟩, ⟨areaIndex (0,2,7),true,(96741/1000000)⟩, ⟨areaIndex (1,2,8),true,(10353/31250)⟩] ++ state20

theorem steps21_checked : replay facts clauses state20 steps21 = some state21 := by decide +kernel

def steps22 : List Step :=
  [.regular ⟨.polynomial 45,[298, 30, 22, 28, 0, 287, 233],⟨areaIndex (1,7,8),true,(56459/500000)⟩⟩, .regular ⟨.polynomial 15,[15, 312, 310, 27, 8, 282, 274],⟨areaIndex (3,5,8),true,(5577/50000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 313, 2],⟨areaIndex (0,1,3),true,(140997/250000)⟩⟩, .regular ⟨.polynomial 21,[13, 8, 288],⟨areaIndex (0,2,8),true,(340887/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 302, 12],⟨areaIndex (1,2,3),true,(15541/40000)⟩⟩, .regular ⟨.polynomial 46,[14, 4, 290],⟨areaIndex (1,2,8),true,(331649/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[293, 291, 10],⟨areaIndex (2,5,8),true,(359549/1000000)⟩⟩, .regular ⟨.polynomial 26,[5, 29, 11],⟨areaIndex (3,5,7),true,(52331/125000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(15541/40000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[285, 9, 320, 12, 16, 0, 242],⟨areaIndex (2,5,8),false,(531447/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[285, 306, 12, 13, 26, 5, 302],⟨areaIndex (2,3,8),true,(3714/15625)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[285, 0, 322, 7, 320, 25, 294],⟨areaIndex (4,5,8),true,(156797/1000000)⟩⟩]

def state22 : List Endpoint :=
  [⟨areaIndex (4,5,8),true,(156797/1000000)⟩, ⟨areaIndex (2,3,8),true,(3714/15625)⟩, ⟨areaIndex (2,5,8),false,(531447/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(15541/40000)⟩, ⟨areaIndex (3,5,7),true,(52331/125000)⟩, ⟨areaIndex (2,5,8),true,(359549/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(331649/1000000)⟩, ⟨areaIndex (1,2,3),true,(15541/40000)⟩, ⟨areaIndex (0,2,8),true,(340887/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(140997/250000)⟩, ⟨areaIndex (3,5,8),true,(5577/50000)⟩, ⟨areaIndex (1,7,8),true,(56459/500000)⟩] ++ state21

theorem steps22_checked : replay facts clauses state21 steps22 = some state22 := by decide +kernel

def steps23 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[282, 20, 310, 21, 308, 18, 293],⟨areaIndex (4,7,8),true,(52057/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[281, 298, 12, 22, 313, 305, 294],⟨areaIndex (3,4,7),true,(54803/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,4,5), 8,3,7, true⟩,[281, 2, 34, 310, 312, 0, 6],⟨areaIndex (3,7,8),true,(16699/125000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[248, 7, 302, 23, 31, 22],⟨areaIndex (0,2,7),true,(96771/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 20, 301, 303, 7, 10],⟨areaIndex (1,2,7),true,(63013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[7, 21, 302, 304, 32, 6],⟨areaIndex (2,3,7),true,(169937/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[8, 22, 303, 305, 32, 24],⟨areaIndex (2,4,7),true,(153537/1000000)⟩⟩, .regular ⟨.polynomial 31,[304, 4],⟨areaIndex (0,2,3),true,(366721/500000)⟩⟩,
   .regular ⟨.polynomial 32,[305, 5],⟨areaIndex (2,3,5),true,(366721/500000)⟩⟩, .regular ⟨.polynomial 33,[306, 8],⟨areaIndex (2,4,5),true,(175991/250000)⟩⟩,
   .regular ⟨.polynomial 36,[6, 27, 307],⟨areaIndex (0,2,8),true,(340917/1000000)⟩⟩, .regular ⟨.polynomial 38,[6, 24, 4],⟨areaIndex (1,2,4),true,(83069/200000)⟩⟩]

def state23 : List Endpoint :=
  [⟨areaIndex (1,2,4),true,(83069/200000)⟩, ⟨areaIndex (0,2,8),true,(340917/1000000)⟩, ⟨areaIndex (2,4,5),true,(175991/250000)⟩,
   ⟨areaIndex (2,3,5),true,(366721/500000)⟩, ⟨areaIndex (0,2,3),true,(366721/500000)⟩, ⟨areaIndex (2,4,7),true,(153537/1000000)⟩,
   ⟨areaIndex (2,3,7),true,(169937/1000000)⟩, ⟨areaIndex (1,2,7),true,(63013/500000)⟩, ⟨areaIndex (0,2,7),true,(96771/1000000)⟩,
   ⟨areaIndex (3,7,8),true,(16699/125000)⟩, ⟨areaIndex (3,4,7),true,(54803/500000)⟩, ⟨areaIndex (4,7,8),true,(52057/500000)⟩] ++ state22

theorem steps23_checked : replay facts clauses state22 steps23 = some state23 := by decide +kernel

def steps24 : List Step :=
  [.regular ⟨.polynomial 39,[7, 23, 309],⟨areaIndex (1,2,8),true,(41493/125000)⟩⟩, .regular ⟨.polynomial 47,[5, 312, 32, 7, 258],⟨areaIndex (0,2,7),true,(96793/1000000)⟩⟩,
   .regular ⟨.polynomial 41,[17, 311, 1, 313, 16],⟨areaIndex (1,2,7),true,(126077/1000000)⟩⟩, .regular ⟨.polynomial 3,[6, 312, 16, 314, 17],⟨areaIndex (2,3,7),true,(169943/1000000)⟩⟩,
   .regular ⟨.polynomial 42,[349, 6, 337, 19, 295],⟨areaIndex (0,2,5),true,(2883/25000)⟩⟩, .regular ⟨.polynomial 7,[5, 340, 325, 9, 4, 342, 305],⟨areaIndex (2,4,8),true,(173639/1000000)⟩⟩,
   .regular ⟨.polynomial 8,[4, 30, 315, 27, 7, 328, 300],⟨areaIndex (0,7,8),true,(30319/200000)⟩⟩, .regular ⟨.polynomial 9,[318, 31, 316, 330, 24, 329, 301],⟨areaIndex (5,7,8),true,(34717/200000)⟩⟩,
   .regular ⟨.polynomial 44,[29, 25, 32, 3, 343, 23, 265],⟨areaIndex (0,1,8),true,(286937/1000000)⟩⟩, .regular ⟨.polynomial 12,[346, 26, 314, 4, 344, 11, 266],⟨areaIndex (0,4,8),true,(25477/200000)⟩⟩,
   .regular ⟨.polynomial 13,[334, 321, 20, 25, 332, 12, 267],⟨areaIndex (1,4,7),true,(67947/500000)⟩⟩, .regular ⟨.polynomial 14,[335, 28, 316, 26, 331, 14, 300],⟨areaIndex (1,3,8),true,(37029/200000)⟩⟩]

def state24 : List Endpoint :=
  [⟨areaIndex (1,3,8),true,(37029/200000)⟩, ⟨areaIndex (1,4,7),true,(67947/500000)⟩, ⟨areaIndex (0,4,8),true,(25477/200000)⟩,
   ⟨areaIndex (0,1,8),true,(286937/1000000)⟩, ⟨areaIndex (5,7,8),true,(34717/200000)⟩, ⟨areaIndex (0,7,8),true,(30319/200000)⟩,
   ⟨areaIndex (2,4,8),true,(173639/1000000)⟩, ⟨areaIndex (0,2,5),true,(2883/25000)⟩, ⟨areaIndex (2,3,7),true,(169943/1000000)⟩,
   ⟨areaIndex (1,2,7),true,(126077/1000000)⟩, ⟨areaIndex (0,2,7),true,(96793/1000000)⟩, ⟨areaIndex (1,2,8),true,(41493/125000)⟩] ++ state23

theorem steps24_checked : replay facts clauses state23 steps24 = some state24 := by decide +kernel

def steps25 : List Step :=
  [.regular ⟨.polynomial 45,[334, 29, 21, 27, 0, 323, 269],⟨areaIndex (1,7,8),true,(28269/250000)⟩⟩, .regular ⟨.polynomial 15,[15, 348, 346, 26, 8, 318, 310],⟨areaIndex (3,5,8),true,(27893/250000)⟩⟩,
   .regular ⟨.polynomial 20,[5, 349, 2],⟨areaIndex (0,1,3),true,(282541/500000)⟩⟩, .regular ⟨.polynomial 48,[350, 8, 24],⟨areaIndex (0,3,7),true,(378187/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[13, 338, 12],⟨areaIndex (1,2,3),true,(19451/50000)⟩⟩, .regular ⟨.polynomial 46,[14, 4, 326],⟨areaIndex (1,2,8),true,(332153/1000000)⟩⟩,
   .regular ⟨.polynomial 24,[329, 327, 10],⟨areaIndex (2,5,8),true,(71917/200000)⟩⟩, .regular ⟨.polynomial 26,[5, 28, 11],⟨areaIndex (3,5,7),true,(418749/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(19451/50000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[321, 9, 356, 12, 16, 0, 278],⟨areaIndex (2,5,8),false,(531237/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[321, 342, 12, 13, 26, 5, 338],⟨areaIndex (2,3,8),true,(23779/100000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[322, 343, 13, 14, 7, 345, 33],⟨areaIndex (3,7,8),true,(13361/100000)⟩⟩]

def state25 : List Endpoint :=
  [⟨areaIndex (3,7,8),true,(13361/100000)⟩, ⟨areaIndex (2,3,8),true,(23779/100000)⟩, ⟨areaIndex (2,5,8),false,(531237/1000000)⟩,
   ⟨areaIndex (1,2,5),true,(19451/50000)⟩, ⟨areaIndex (3,5,7),true,(418749/1000000)⟩, ⟨areaIndex (2,5,8),true,(71917/200000)⟩,
   ⟨areaIndex (1,2,8),true,(332153/1000000)⟩, ⟨areaIndex (1,2,3),true,(19451/50000)⟩, ⟨areaIndex (0,3,7),true,(378187/1000000)⟩,
   ⟨areaIndex (0,1,3),true,(282541/500000)⟩, ⟨areaIndex (3,5,8),true,(27893/250000)⟩, ⟨areaIndex (1,7,8),true,(28269/250000)⟩] ++ state24

theorem steps25_checked : replay facts clauses state24 steps25 = some state25 := by decide +kernel

def steps26 : List Step :=
  [.regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[318, 20, 346, 21, 344, 18, 329],⟨areaIndex (4,7,8),true,(52069/500000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[317, 334, 12, 22, 349, 341, 330],⟨areaIndex (3,4,7),true,(54807/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[283, 6, 337, 22, 30, 21],⟨areaIndex (0,2,7),true,(96811/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[5, 19, 336, 338, 6, 9],⟨areaIndex (1,2,7),true,(101/800)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[6, 20, 337, 339, 31, 5],⟨areaIndex (2,3,7),true,(85013/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 21, 338, 340, 31, 23],⟨areaIndex (2,4,7),true,(30727/200000)⟩⟩,
   .regular ⟨.polynomial 31,[339, 6],⟨areaIndex (0,2,3),true,(36673/50000)⟩⟩, .regular ⟨.polynomial 32,[340, 7],⟨areaIndex (2,3,5),true,(36673/50000)⟩⟩,
   .regular ⟨.polynomial 33,[341, 7],⟨areaIndex (2,4,5),true,(175997/250000)⟩⟩, .regular ⟨.polynomial 36,[6, 26, 342],⟨areaIndex (0,2,8),true,(170703/500000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 23, 4],⟨areaIndex (1,2,4),true,(415779/1000000)⟩⟩, .regular ⟨.polynomial 39,[7, 22, 344],⟨areaIndex (1,2,8),true,(166163/500000)⟩⟩]

def state26 : List Endpoint :=
  [⟨areaIndex (1,2,8),true,(166163/500000)⟩, ⟨areaIndex (1,2,4),true,(415779/1000000)⟩, ⟨areaIndex (0,2,8),true,(170703/500000)⟩,
   ⟨areaIndex (2,4,5),true,(175997/250000)⟩, ⟨areaIndex (2,3,5),true,(36673/50000)⟩, ⟨areaIndex (0,2,3),true,(36673/50000)⟩,
   ⟨areaIndex (2,4,7),true,(30727/200000)⟩, ⟨areaIndex (2,3,7),true,(85013/500000)⟩, ⟨areaIndex (1,2,7),true,(101/800)⟩,
   ⟨areaIndex (0,2,7),true,(96811/1000000)⟩, ⟨areaIndex (3,4,7),true,(54807/500000)⟩, ⟨areaIndex (4,7,8),true,(52069/500000)⟩] ++ state25

theorem steps26_checked : replay facts clauses state25 steps26 = some state26 := by decide +kernel

def steps27 : List Step :=
  [.regular ⟨.polynomial 47,[5, 347, 31, 7, 293],⟨areaIndex (0,2,7),true,(96823/1000000)⟩⟩, .regular ⟨.polynomial 41,[16, 346, 1, 348, 15],⟨areaIndex (1,2,7),true,(126281/1000000)⟩⟩,
   .regular ⟨.polynomial 3,[6, 347, 15, 349, 16],⟨areaIndex (2,3,7),true,(17003/100000)⟩⟩, .regular ⟨.polynomial 42,[384, 6, 372, 18, 330],⟨areaIndex (0,2,5),true,(923/8000)⟩⟩,
   .regular ⟨.polynomial 7,[5, 375, 360, 9, 4, 377, 340],⟨areaIndex (2,4,8),true,(173741/1000000)⟩⟩, .regular ⟨.polynomial 8,[4, 29, 350, 26, 7, 363, 335],⟨areaIndex (0,7,8),true,(151837/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[353, 30, 351, 365, 23, 364, 336],⟨areaIndex (5,7,8),true,(34721/200000)⟩⟩, .regular ⟨.polynomial 44,[28, 24, 31, 3, 378, 22, 300],⟨areaIndex (0,1,8),true,(287469/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[381, 25, 349, 4, 379, 11, 301],⟨areaIndex (0,4,8),true,(127397/1000000)⟩⟩, .regular ⟨.polynomial 13,[369, 356, 19, 24, 367, 12, 302],⟨areaIndex (1,4,7),true,(3399/25000)⟩⟩,
   .regular ⟨.polynomial 14,[370, 27, 351, 25, 366, 14, 335],⟨areaIndex (1,3,8),true,(92603/500000)⟩⟩, .regular ⟨.polynomial 45,[369, 28, 23, 26, 0, 358, 304],⟨areaIndex (1,7,8),true,(113167/1000000)⟩⟩]

def state27 : List Endpoint :=
  [⟨areaIndex (1,7,8),true,(113167/1000000)⟩, ⟨areaIndex (1,3,8),true,(92603/500000)⟩, ⟨areaIndex (1,4,7),true,(3399/25000)⟩,
   ⟨areaIndex (0,4,8),true,(127397/1000000)⟩, ⟨areaIndex (0,1,8),true,(287469/1000000)⟩, ⟨areaIndex (5,7,8),true,(34721/200000)⟩,
   ⟨areaIndex (0,7,8),true,(151837/1000000)⟩, ⟨areaIndex (2,4,8),true,(173741/1000000)⟩, ⟨areaIndex (0,2,5),true,(923/8000)⟩,
   ⟨areaIndex (2,3,7),true,(17003/100000)⟩, ⟨areaIndex (1,2,7),true,(126281/1000000)⟩, ⟨areaIndex (0,2,7),true,(96823/1000000)⟩] ++ state26

theorem steps27_checked : replay facts clauses state26 steps27 = some state27 := by decide +kernel

def steps28 : List Step :=
  [.regular ⟨.polynomial 15,[15, 383, 381, 25, 8, 353, 345],⟨areaIndex (3,5,8),true,(11159/100000)⟩⟩, .regular ⟨.polynomial 20,[5, 384, 2],⟨areaIndex (0,1,3),true,(22627/40000)⟩⟩,
   .regular ⟨.polynomial 21,[13, 8, 359],⟨areaIndex (0,2,8),true,(17083/50000)⟩⟩, .regular ⟨.polynomial 48,[386, 9, 27],⟨areaIndex (0,3,7),true,(378447/1000000)⟩⟩,
   .regular ⟨.polynomial 23,[14, 374, 13],⟨areaIndex (1,2,3),true,(389311/1000000)⟩⟩, .regular ⟨.polynomial 46,[15, 5, 362],⟨areaIndex (1,2,8),true,(10389/31250)⟩⟩,
   .regular ⟨.polynomial 24,[365, 363, 11],⟨areaIndex (2,5,8),true,(71921/200000)⟩⟩, .regular ⟨.polynomial 26,[6, 31, 12],⟨areaIndex (3,5,7),true,(83761/200000)⟩⟩,
   .regular ⟨.polynomial 29,[3],⟨areaIndex (1,2,5),true,(389311/1000000)⟩⟩, .regular ⟨.polynomial 30,[25],⟨areaIndex (3,4,5),false,(13327/50000)⟩⟩,
   .regular ⟨.polynomial 49,[25],⟨areaIndex (2,3,4),false,(74003/250000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[359, 12, 394, 15, 19, 2, 316],⟨areaIndex (2,5,8),false,(132779/250000)⟩⟩]

def state28 : List Endpoint :=
  [⟨areaIndex (2,5,8),false,(132779/250000)⟩, ⟨areaIndex (2,3,4),false,(74003/250000)⟩, ⟨areaIndex (3,4,5),false,(13327/50000)⟩,
   ⟨areaIndex (1,2,5),true,(389311/1000000)⟩, ⟨areaIndex (3,5,7),true,(83761/200000)⟩, ⟨areaIndex (2,5,8),true,(71921/200000)⟩,
   ⟨areaIndex (1,2,8),true,(10389/31250)⟩, ⟨areaIndex (1,2,3),true,(389311/1000000)⟩, ⟨areaIndex (0,3,7),true,(378447/1000000)⟩,
   ⟨areaIndex (0,2,8),true,(17083/50000)⟩, ⟨areaIndex (0,1,3),true,(22627/40000)⟩, ⟨areaIndex (3,5,8),true,(11159/100000)⟩] ++ state27

theorem steps28_checked : replay facts clauses state27 steps28 = some state28 := by decide +kernel

def steps29 : List Step :=
  [.regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[359, 380, 15, 16, 29, 7, 376],⟨areaIndex (2,3,8),true,(47569/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,4), 8,3,7, true⟩,[360, 381, 16, 17, 9, 383, 35],⟨areaIndex (3,7,8),true,(16707/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[360, 1, 397, 11, 395, 29, 369],⟨areaIndex (4,5,8),true,(156803/1000000)⟩⟩, .regular ⟨.barycentric ⟨(1,2,3), 7,4,8, false⟩,[357, 24, 385, 25, 383, 22, 368],⟨areaIndex (4,7,8),true,(13019/125000)⟩⟩,
   .regular ⟨.barycentric ⟨(1,2,8), 7,3,4, false⟩,[356, 373, 16, 26, 388, 380, 369],⟨areaIndex (3,4,7),true,(54809/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[322, 9, 376, 26, 34, 25],⟨areaIndex (0,2,7),true,(48417/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,3,5), 8,1,5, true⟩,[323, 17, 11, 5, 9, 389],⟨areaIndex (1,5,8),true,(33023/100000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,0,4, false⟩,[356, 4, 12, 26, 364, 400],⟨areaIndex (0,4,8),false,(329351/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,4,5), 8,3,4, true⟩,[357, 5, 13, 27, 9, 10],⟨areaIndex (3,4,8),false,(8469/50000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[9, 26, 378, 380, 12, 15],⟨areaIndex (1,2,7),true,(63191/500000)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,2,3, false⟩,[10, 27, 379, 381, 38, 9],⟨areaIndex (2,3,7),true,(85039/500000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[11, 28, 380, 382, 38, 30],⟨areaIndex (2,4,7),true,(38423/250000)⟩⟩]

def state29 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(38423/250000)⟩, ⟨areaIndex (2,3,7),true,(85039/500000)⟩, ⟨areaIndex (1,2,7),true,(63191/500000)⟩,
   ⟨areaIndex (3,4,8),false,(8469/50000)⟩, ⟨areaIndex (0,4,8),false,(329351/1000000)⟩, ⟨areaIndex (1,5,8),true,(33023/100000)⟩,
   ⟨areaIndex (0,2,7),true,(48417/500000)⟩, ⟨areaIndex (3,4,7),true,(54809/500000)⟩, ⟨areaIndex (4,7,8),true,(13019/125000)⟩,
   ⟨areaIndex (4,5,8),true,(156803/1000000)⟩, ⟨areaIndex (3,7,8),true,(16707/125000)⟩, ⟨areaIndex (2,3,8),true,(47569/200000)⟩] ++ state28

theorem steps29_checked : replay facts clauses state28 steps29 = some state29 := by decide +kernel

def steps30 : List Step :=
  [.regular ⟨.polynomial 31,[381, 10],⟨areaIndex (0,2,3),true,(366753/500000)⟩⟩, .regular ⟨.polynomial 32,[382, 11],⟨areaIndex (2,3,5),true,(366753/500000)⟩⟩,
   .regular ⟨.polynomial 33,[383, 10],⟨areaIndex (2,4,5),true,(352001/500000)⟩⟩, .regular ⟨.polynomial 36,[9, 33, 384],⟨areaIndex (0,2,8),true,(341671/1000000)⟩⟩,
   .regular ⟨.polynomial 38,[6, 30, 4],⟨areaIndex (1,2,4),true,(208017/500000)⟩⟩, .regular ⟨.polynomial 39,[7, 29, 386],⟨areaIndex (1,2,8),true,(332549/1000000)⟩⟩,
   .regular ⟨.polynomial 50,[398, 11, 15],⟨areaIndex (1,4,5),true,(580033/1000000)⟩⟩, .regular ⟨.polynomial 47,[6, 390, 39, 8, 336],⟨areaIndex (0,2,7),true,(19369/200000)⟩⟩,
   .regular ⟨.polynomial 41,[23, 389, 2, 391, 20],⟨areaIndex (1,2,7),true,(126399/1000000)⟩⟩, .regular ⟨.polynomial 3,[7, 390, 20, 392, 21],⟨areaIndex (2,3,7),true,(85043/500000)⟩⟩,
   .regular ⟨.polynomial 51,[7, 391, 41, 393, 22],⟨areaIndex (2,4,7),true,(30739/200000)⟩⟩, .regular ⟨.polynomial 42,[428, 8, 416, 26, 374],⟨areaIndex (0,2,5),true,(115407/1000000)⟩⟩]

def state30 : List Endpoint :=
  [⟨areaIndex (0,2,5),true,(115407/1000000)⟩, ⟨areaIndex (2,4,7),true,(30739/200000)⟩, ⟨areaIndex (2,3,7),true,(85043/500000)⟩,
   ⟨areaIndex (1,2,7),true,(126399/1000000)⟩, ⟨areaIndex (0,2,7),true,(19369/200000)⟩, ⟨areaIndex (1,4,5),true,(580033/1000000)⟩,
   ⟨areaIndex (1,2,8),true,(332549/1000000)⟩, ⟨areaIndex (1,2,4),true,(208017/500000)⟩, ⟨areaIndex (0,2,8),true,(341671/1000000)⟩,
   ⟨areaIndex (2,4,5),true,(352001/500000)⟩, ⟨areaIndex (2,3,5),true,(366753/500000)⟩, ⟨areaIndex (0,2,3),true,(366753/500000)⟩] ++ state29

theorem steps30_checked : replay facts clauses state29 steps30 = some state30 := by decide +kernel

def steps31 : List Step :=
  [.regular ⟨.polynomial 7,[7, 419, 404, 11, 6, 421, 384],⟨areaIndex (2,4,8),true,(43451/250000)⟩⟩, .regular ⟨.polynomial 8,[5, 38, 394, 35, 9, 407, 379],⟨areaIndex (0,7,8),true,(151971/1000000)⟩⟩,
   .regular ⟨.polynomial 9,[397, 39, 395, 409, 31, 408, 380],⟨areaIndex (5,7,8),true,(10851/62500)⟩⟩, .regular ⟨.polynomial 44,[37, 32, 40, 3, 422, 30, 344],⟨areaIndex (0,1,8),true,(287761/1000000)⟩⟩,
   .regular ⟨.polynomial 12,[425, 33, 393, 4, 423, 13, 345],⟨areaIndex (0,4,8),true,(31851/250000)⟩⟩, .regular ⟨.polynomial 13,[413, 400, 24, 32, 411, 14, 346],⟨areaIndex (1,4,7),true,(67999/500000)⟩⟩,
   .regular ⟨.polynomial 14,[414, 35, 395, 33, 410, 16, 379],⟨areaIndex (1,3,8),true,(92623/500000)⟩⟩, .regular ⟨.polynomial 45,[413, 36, 29, 34, 0, 402, 348],⟨areaIndex (1,7,8),true,(22647/200000)⟩⟩,
   .regular ⟨.polynomial 15,[17, 427, 425, 31, 8, 397, 389],⟨areaIndex (3,5,8),true,(111601/1000000)⟩⟩, .regular ⟨.polynomial 20,[5, 428, 2],⟨areaIndex (0,1,3),true,(566007/1000000)⟩⟩,
   .regular ⟨.polynomial 52,[6, 5, 414],⟨areaIndex (0,1,4),true,(101633/200000)⟩⟩, .regular ⟨.polynomial 21,[15, 9, 404],⟨areaIndex (0,2,8),true,(42727/125000)⟩⟩]

def state31 : List Endpoint :=
  [⟨areaIndex (0,2,8),true,(42727/125000)⟩, ⟨areaIndex (0,1,4),true,(101633/200000)⟩, ⟨areaIndex (0,1,3),true,(566007/1000000)⟩,
   ⟨areaIndex (3,5,8),true,(111601/1000000)⟩, ⟨areaIndex (1,7,8),true,(22647/200000)⟩, ⟨areaIndex (1,3,8),true,(92623/500000)⟩,
   ⟨areaIndex (1,4,7),true,(67999/500000)⟩, ⟨areaIndex (0,4,8),true,(31851/250000)⟩, ⟨areaIndex (0,1,8),true,(287761/1000000)⟩,
   ⟨areaIndex (5,7,8),true,(10851/62500)⟩, ⟨areaIndex (0,7,8),true,(151971/1000000)⟩, ⟨areaIndex (2,4,8),true,(43451/250000)⟩] ++ state30

theorem steps31_checked : replay facts clauses state30 steps31 = some state31 := by decide +kernel

def steps32 : List Step :=
  [.regular ⟨.polynomial 53,[431, 28, 27],⟨areaIndex (0,3,4),false,(405731/1000000)⟩⟩, .regular ⟨.polynomial 23,[16, 419, 15],⟨areaIndex (1,2,3),true,(77897/200000)⟩⟩,
   .regular ⟨.polynomial 54,[17, 8, 15],⟨areaIndex (1,2,4),true,(104023/250000)⟩⟩, .regular ⟨.polynomial 46,[18, 7, 408],⟨areaIndex (1,2,8),true,(166317/500000)⟩⟩,
   .regular ⟨.polynomial 24,[411, 409, 13],⟨areaIndex (2,5,8),true,(5619/15625)⟩⟩, .regular ⟨.polynomial 26,[8, 39, 14],⟨areaIndex (3,5,7),true,(418873/1000000)⟩⟩,
   .regular ⟨.polynomial 29,[4],⟨areaIndex (1,2,5),true,(77897/200000)⟩⟩, .regular ⟨.barycentric ⟨(0,1,3), 8,2,5, false⟩,[403, 12, 438, 15, 19, 0, 360],⟨areaIndex (2,5,8),false,(3319/6250)⟩⟩,
   .regular ⟨.barycentric ⟨(0,1,4), 8,2,3, false⟩,[403, 424, 15, 16, 31, 6, 420],⟨areaIndex (2,3,8),true,(118941/500000)⟩⟩, .regular ⟨.barycentric ⟨(0,2,3), 8,1,3, true⟩,[403, 0, 440, 9, 405, 7],⟨areaIndex (1,3,8),false,(381257/1000000)⟩⟩,
   .regular ⟨.barycentric ⟨(0,2,3), 8,4,5, false⟩,[404, 1, 441, 10, 439, 31, 413],⟨areaIndex (4,5,8),true,(31361/200000)⟩⟩, .regular ⟨.barycentric ⟨(2,3,5), 7,0,2, false⟩,[364, 5, 418, 25, 34, 23],⟨areaIndex (0,2,7),true,(24213/250000)⟩⟩]

def state32 : List Endpoint :=
  [⟨areaIndex (0,2,7),true,(24213/250000)⟩, ⟨areaIndex (4,5,8),true,(31361/200000)⟩, ⟨areaIndex (1,3,8),false,(381257/1000000)⟩,
   ⟨areaIndex (2,3,8),true,(118941/500000)⟩, ⟨areaIndex (2,5,8),false,(3319/6250)⟩, ⟨areaIndex (1,2,5),true,(77897/200000)⟩,
   ⟨areaIndex (3,5,7),true,(418873/1000000)⟩, ⟨areaIndex (2,5,8),true,(5619/15625)⟩, ⟨areaIndex (1,2,8),true,(166317/500000)⟩,
   ⟨areaIndex (1,2,4),true,(104023/250000)⟩, ⟨areaIndex (1,2,3),true,(77897/200000)⟩, ⟨areaIndex (0,3,4),false,(405731/1000000)⟩] ++ state31

theorem steps32_checked : replay facts clauses state31 steps32 = some state32 := by decide +kernel

def steps33 : List Step :=
  [.regular ⟨.barycentric ⟨(2,3,5), 8,2,3, true⟩,[365, 15, 7, 3, 365],⟨areaIndex (2,3,8),false,(435783/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,4,5), 8,4,5, true⟩,[398, 2, 8, 24, 398],⟨areaIndex (4,5,8),false,(10863/31250)⟩⟩,
   .regular ⟨.barycentric ⟨(2,8,5), 7,1,2, false⟩,[6, 23, 419, 421, 7, 10],⟨areaIndex (1,2,7),true,(126463/1000000)⟩⟩, .regular ⟨.barycentric ⟨(2,8,5), 7,2,4, false⟩,[7, 24, 420, 422, 36, 26],⟨areaIndex (2,4,7),true,(2402/15625)⟩⟩]

def state33 : List Endpoint :=
  [⟨areaIndex (2,4,7),true,(2402/15625)⟩, ⟨areaIndex (1,2,7),true,(126463/1000000)⟩, ⟨areaIndex (4,5,8),false,(10863/31250)⟩,
   ⟨areaIndex (2,3,8),false,(435783/1000000)⟩] ++ state32

theorem steps33_checked : replay facts clauses state32 steps33 = some state33 := by decide +kernel

def exported : List Endpoint :=
  [⟨areaIndex (0,1,2),true,(93/1000)⟩, ⟨areaIndex (0,1,3),true,(566007/1000000)⟩, ⟨areaIndex (0,1,3),false,(4122372391/5000000000)⟩,
   ⟨areaIndex (0,1,4),true,(101633/200000)⟩, ⟨areaIndex (0,1,4),false,(3852141523/5000000000)⟩, ⟨areaIndex (0,1,5),true,(93/1000)⟩,
   ⟨areaIndex (0,2,3),true,(366753/500000)⟩, ⟨areaIndex (0,2,3),false,(2226427679/2500000000)⟩, ⟨areaIndex (0,2,4),false,(220259/250000)⟩,
   ⟨areaIndex (0,2,5),true,(115407/1000000)⟩, ⟨areaIndex (0,2,5),false,(7383301939/12500000000)⟩, ⟨areaIndex (0,2,7),true,(24213/250000)⟩,
   ⟨areaIndex (0,2,8),true,(42727/125000)⟩, ⟨areaIndex (0,3,4),true,(273572321/2500000000)⟩, ⟨areaIndex (0,3,4),false,(405731/1000000)⟩,
   ⟨areaIndex (0,3,5),true,(93/1000)⟩, ⟨areaIndex (0,3,5),false,(33521/50000)⟩, ⟨areaIndex (0,3,8),true,(93/1000)⟩,
   ⟨areaIndex (0,4,5),true,(93/1000)⟩, ⟨areaIndex (0,5,8),true,(93/1000)⟩, ⟨areaIndex (0,7,9),true,(93/1000)⟩,
   ⟨areaIndex (1,2,3),true,(77897/200000)⟩, ⟨areaIndex (1,2,3),false,(673281519/1000000000)⟩, ⟨areaIndex (1,2,4),true,(104023/250000)⟩,
   ⟨areaIndex (1,2,4),false,(742317/1000000)⟩, ⟨areaIndex (1,2,5),true,(77897/200000)⟩, ⟨areaIndex (1,2,7),true,(126463/1000000)⟩,
   ⟨areaIndex (1,2,9),true,(93/1000)⟩, ⟨areaIndex (1,3,4),true,(81737551/500000000)⟩, ⟨areaIndex (1,3,5),true,(356051/500000)⟩,
   ⟨areaIndex (1,3,7),true,(93/1000)⟩, ⟨areaIndex (1,3,8),true,(92623/500000)⟩, ⟨areaIndex (1,3,8),false,(381257/1000000)⟩,
   ⟨areaIndex (1,4,5),true,(580033/1000000)⟩, ⟨areaIndex (1,4,5),false,(220259/250000)⟩, ⟨areaIndex (1,4,8),true,(93/1000)⟩,
   ⟨areaIndex (2,3,5),true,(366753/500000)⟩, ⟨areaIndex (2,3,5),false,(907/1000)⟩, ⟨areaIndex (2,3,8),true,(118941/500000)⟩,
   ⟨areaIndex (2,3,8),false,(435783/1000000)⟩, ⟨areaIndex (2,3,9),true,(93/1000)⟩, ⟨areaIndex (2,4,5),true,(352001/500000)⟩,
   ⟨areaIndex (2,4,5),false,(220259/250000)⟩, ⟨areaIndex (2,4,7),true,(2402/15625)⟩, ⟨areaIndex (2,4,8),true,(43451/250000)⟩,
   ⟨areaIndex (2,5,7),true,(93/1000)⟩, ⟨areaIndex (2,5,8),true,(5619/15625)⟩, ⟨areaIndex (2,5,8),false,(3319/6250)⟩,
   ⟨areaIndex (2,7,8),true,(93/1000)⟩, ⟨areaIndex (2,7,9),true,(93/1000)⟩, ⟨areaIndex (3,4,5),true,(93/1000)⟩,
   ⟨areaIndex (3,4,8),true,(93/1000)⟩, ⟨areaIndex (3,4,9),true,(93/1000)⟩, ⟨areaIndex (3,5,8),true,(111601/1000000)⟩,
   ⟨areaIndex (4,5,8),true,(31361/200000)⟩, ⟨areaIndex (4,5,8),false,(10863/31250)⟩, ⟨areaIndex (5,7,8),true,(10851/62500)⟩]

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
  have hsub : exported.all (state33.contains) = true := by decide +kernel
  intro e he
  exact hb34 e (List.contains_iff_mem.mp (List.all_eq_true.mp hsub e he))


end Heilbronn.Ten.SixBoundary.LowerUpperPairSide.AreaTables.BCFH.RmmmpmpmmStage2
